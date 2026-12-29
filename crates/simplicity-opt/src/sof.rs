//! Simplicity Object Format (`SOF`) codec, compiler, optimizer, and `const` linker.
//!
//! Targets the draft JSON v0 schema in `BlockstreamResearch/SimplicityHL#468`
//! (`sof-object.schema.json`) and `BlockstreamResearch/rust-simplicity#422`
//! (`simplicity-object`), while also accepting `sof_version: 0` objects
//! (`BlockstreamResearch/SimplicityHL#486`) on input.

use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::fs;
use std::path::Path;
use std::sync::Arc;

use base64::engine::general_purpose::STANDARD as B64;
use base64::Engine as _;
use serde::{Deserialize, Serialize};
use simplicity::dag::{DagLike, NoSharing};
use simplicity::elements::hashes::{sha256, HashEngine};
use simplicity::jet::{Bitcoin, Elements, Jet};
use simplicity::node::{CommitNode, ConstructNode, Inner, RedeemNode};
use simplicity::types::{self, Final as FinalType};
use simplicity::{BitIter, BitWriter, Cmr, Value};
use simplicityhl::ast::ElementsJetHinter;
use simplicityhl::{CompiledProgram, TemplateAst, UnresolvedValues, WitnessValues};

use crate::cost::cost_to_mwu;
use crate::ir::{lift_params_to_input, right_nested_product, DagIr, SOF_PARAM_PREFIX};
use crate::passes::{optimize_ir, OptConfig};

const SOF_JSON_VERSION: u64 = 0;
const MAX_TYPE_DEPTH: usize = 64;

// ---------------------------------------------------------------------------
// Canonical Simplicity `type_text` (`1`, `2`, `2^N`, `A+B`, `A*B`, `A?`)
// ---------------------------------------------------------------------------

pub fn format_type_text(ty: &FinalType) -> String {
    let mut s = String::new();
    write_type_text(ty, &mut s);
    s
}

fn write_type_text(ty: &FinalType, s: &mut String) {
    if ty.is_unit() {
        s.push('1');
    } else if let Some(n) = ty.as_word() {
        if n == 0 {
            s.push('2');
        } else {
            s.push_str(&format!("2^{}", 1u64 << n));
        }
    } else if let Some((left, right)) = ty.as_sum() {
        if left.is_unit() {
            write_type_operand(right, s);
            s.push('?');
        } else {
            write_type_operand(left, s);
            s.push('+');
            write_type_operand(right, s);
        }
    } else if let Some((left, right)) = ty.as_product() {
        write_type_operand(left, s);
        s.push('*');
        write_type_operand(right, s);
    } else {
        unreachable!("a finalized Simplicity type is unit, sum, or product");
    }
}

fn is_option_type(ty: &FinalType) -> bool {
    ty.as_sum().is_some_and(|(l, _)| l.is_unit())
}

fn write_type_operand(ty: &FinalType, s: &mut String) {
    if ty.is_unit() || ty.as_word().is_some() || is_option_type(ty) {
        write_type_text(ty, s);
    } else {
        s.push('(');
        write_type_text(ty, s);
        s.push(')');
    }
}

pub fn parse_type_text(text: &str) -> Result<Arc<FinalType>, String> {
    let mut p = TypeParser {
        bytes: text.as_bytes(),
        pos: 0,
    };
    let ty = p.parse_ty(0)?;
    if p.pos != text.len() {
        return Err(format!(
            "unexpected trailing token in type `{text}` at byte {}",
            p.pos
        ));
    }
    let canonical = format_type_text(&ty);
    if canonical != text {
        return Err(format!(
            "non-canonical type `{text}`; expected `{canonical}`"
        ));
    }
    Ok(ty)
}

struct TypeParser<'a> {
    bytes: &'a [u8],
    pos: usize,
}

impl TypeParser<'_> {
    fn peek(&self) -> Option<u8> {
        self.bytes.get(self.pos).copied()
    }

    fn eat(&mut self, b: u8) -> bool {
        if self.peek() == Some(b) {
            self.pos += 1;
            true
        } else {
            false
        }
    }

    fn parse_ty(&mut self, depth: usize) -> Result<Arc<FinalType>, String> {
        let left = self.parse_operand(depth)?;
        if self.eat(b'+') {
            Ok(FinalType::sum(left, self.parse_operand(depth)?))
        } else if self.eat(b'*') {
            Ok(FinalType::product(left, self.parse_operand(depth)?))
        } else {
            Ok(left)
        }
    }

    fn parse_operand(&mut self, depth: usize) -> Result<Arc<FinalType>, String> {
        let mut ty = self.parse_atom(depth)?;
        while self.eat(b'?') {
            ty = FinalType::sum(FinalType::unit(), ty);
        }
        Ok(ty)
    }

    fn parse_atom(&mut self, depth: usize) -> Result<Arc<FinalType>, String> {
        if self.eat(b'(') {
            if depth >= MAX_TYPE_DEPTH {
                return Err("type nesting exceeds limit".into());
            }
            let ty = self.parse_ty(depth + 1)?;
            if !self.eat(b')') {
                return Err(format!("missing ')' at byte {}", self.pos));
            }
            Ok(ty)
        } else if self.eat(b'1') {
            Ok(FinalType::unit())
        } else if self.eat(b'2') {
            if self.eat(b'^') {
                let start = self.pos;
                while matches!(self.peek(), Some(b'0'..=b'9')) {
                    self.pos += 1;
                }
                let digits = std::str::from_utf8(&self.bytes[start..self.pos])
                    .map_err(|_| "invalid word size".to_string())?;
                if digits.is_empty() {
                    return Err(format!("missing exponent at byte {}", self.pos));
                }
                let bits = digits
                    .parse::<u64>()
                    .map_err(|_| "word size overflow".to_string())?;
                if bits < 2 || !bits.is_power_of_two() {
                    return Err(format!("word size {bits} is not a power of two >= 2"));
                }
                let n = bits.trailing_zeros() as usize;
                FinalType::two_two_n(n).map_err(|e| format!("word type too large: {e}"))
            } else {
                FinalType::two_two_n(0).map_err(|e| format!("bit type error: {e}"))
            }
        } else {
            Err(format!("invalid type syntax at byte {}", self.pos))
        }
    }
}

// ---------------------------------------------------------------------------
// Canonical `jet_set.hash` (`SHA256(SHA256("Simplicity\x1fJetSet") || rows)`)
// ---------------------------------------------------------------------------

fn write_compact_size(out: &mut Vec<u8>, n: u64) {
    match n {
        0..=252 => out.push(n as u8),
        253..=0xffff => {
            out.push(0xfd);
            out.extend_from_slice(&(n as u16).to_le_bytes());
        }
        0x1_0000..=0xffff_ffff => {
            out.push(0xfe);
            out.extend_from_slice(&(n as u32).to_le_bytes());
        }
        _ => {
            out.push(0xff);
            out.extend_from_slice(&n.to_le_bytes());
        }
    }
}

fn jet_encoding_bits<J: Jet>(jet: &J) -> (Vec<bool>, usize, Vec<u8>) {
    let mut bytes = Vec::new();
    let n_bits = {
        let mut bw = BitWriter::from(&mut bytes as &mut dyn std::io::Write);
        let written = jet.encode(&mut bw).expect("jet encode");
        bw.flush_all().expect("flush jet encode");
        written
    };
    let mut bits = Vec::with_capacity(n_bits);
    for i in 0..n_bits {
        let byte = bytes[i / 8];
        let bit = (byte >> (7 - (i % 8))) & 1 == 1;
        bits.push(bit);
    }
    (bits, n_bits, bytes)
}

fn compute_jet_set_hash<J: Jet>(jets: &[J]) -> String {
    struct Row {
        sort_bits: Vec<bool>,
        encoded: Vec<u8>,
    }
    let mut rows: Vec<Row> = Vec::with_capacity(jets.len());
    for jet in jets {
        let (sort_bits, n_bits, enc_bytes) = jet_encoding_bits(jet);
        let src_text = format_type_text(&jet.source_ty().to_final());
        let tgt_text = format_type_text(&jet.target_ty().to_final());
        let cost = cost_to_mwu(jet.cost()) as u64;

        let mut encoded = Vec::new();
        write_compact_size(&mut encoded, n_bits as u64);
        encoded.extend_from_slice(&enc_bytes);
        encoded.extend_from_slice(&jet.cmr().to_byte_array());
        write_compact_size(&mut encoded, src_text.len() as u64);
        encoded.extend_from_slice(src_text.as_bytes());
        write_compact_size(&mut encoded, tgt_text.len() as u64);
        encoded.extend_from_slice(tgt_text.as_bytes());
        write_compact_size(&mut encoded, cost);

        rows.push(Row { sort_bits, encoded });
    }
    rows.sort_by(|a, b| a.sort_bits.cmp(&b.sort_bits));

    let tag = sha256::Hash::hash(b"Simplicity\x1fJetSet");
    let mut engine = sha256::Hash::engine();
    engine.input(tag.as_byte_array());
    for row in rows {
        engine.input(&row.encoded);
    }
    sha256::Hash::from_engine(engine).to_string()
}

pub fn jet_set_hash(name: &str) -> Result<String, String> {
    match name {
        "elements" => Ok(compute_jet_set_hash(&Elements::ALL)),
        "bitcoin" => Ok(compute_jet_set_hash(&Bitcoin::ALL)),
        other => Err(format!("unsupported jet set `{other}`")),
    }
}

// ---------------------------------------------------------------------------
// SOF JSON schema (`SimplicityHL#468` output; accepts `#468` and `#486` input)
// ---------------------------------------------------------------------------

#[derive(Clone, Debug, Serialize, Deserialize, PartialEq, Eq)]
pub struct SofObject {
    pub sof_json: u64,
    pub jet_set: SofJetSet,
    pub body: String,
    pub body_cmr: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub source_language: Option<String>,
    pub params: Vec<SofDecl>,
    pub witnesses: Vec<SofDecl>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub signatures: Option<BTreeMap<String, SofSignature>>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub provenance: Option<SofProvenance>,
}

#[derive(Clone, Debug, Serialize, Deserialize, PartialEq, Eq)]
pub struct SofJetSet {
    pub name: String,
    pub hash: String,
}

#[derive(Clone, Debug, Serialize, Deserialize, PartialEq, Eq)]
pub struct SofDecl {
    pub name: String,
    #[serde(rename = "type")]
    pub ty: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub source_type: Option<String>,
}

#[derive(Clone, Debug, Serialize, Deserialize, PartialEq, Eq)]
pub struct SofSignature {
    pub scheme: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub key: Option<SofSigKey>,
    pub message_builder: SofMessageBuilder,
}

#[derive(Clone, Debug, Serialize, Deserialize, PartialEq, Eq)]
pub struct SofSigKey {
    pub param: String,
}

#[derive(Clone, Debug, Serialize, Deserialize, PartialEq, Eq)]
pub struct SofMessageBuilder {
    pub jet: String,
}

#[derive(Clone, Debug, Serialize, Deserialize, PartialEq, Eq)]
pub struct SofProvenance {
    pub compiler: String,
    pub compiler_version: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub entry_point: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub options: Option<Vec<String>>,
    pub sources: Vec<SofSource>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub repository: Option<SofRepository>,
}

#[derive(Clone, Debug, Serialize, Deserialize, PartialEq, Eq)]
pub struct SofSource {
    pub path: String,
    pub sha256: String,
}

#[derive(Clone, Debug, Serialize, Deserialize, PartialEq, Eq)]
pub struct SofRepository {
    pub url: String,
    pub commit: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub modified: Option<bool>,
}

/// Permissive input representation accepting both `#468` (`sof_json`) and `#486` (`sof_version`).
#[derive(Deserialize)]
struct SofObjectInput {
    #[serde(default)]
    sof_json: Option<u64>,
    #[serde(default)]
    sof_version: Option<u64>,
    jet_set: SofJetSetInput,
    body: String,
    body_cmr: String,
    #[serde(default)]
    source_language: Option<String>,
    params: Vec<SofDecl>,
    witnesses: Vec<SofDecl>,
    #[serde(default)]
    signatures: Option<BTreeMap<String, SofSignature>>,
    #[serde(default)]
    provenance: Option<SofProvenance>,
}

#[derive(Deserialize)]
struct SofJetSetInput {
    name: String,
    #[serde(default)]
    hash: Option<String>,
}

fn is_valid_name(s: &str) -> bool {
    let mut bytes = s.bytes();
    matches!(bytes.next(), Some(b) if b.is_ascii_alphabetic() || b == b'_')
        && bytes.all(|b| b.is_ascii_alphanumeric() || b == b'_')
}

impl SofObject {
    /// Parse and validate an SOF JSON object (accepting `#468` and `#486` version keys).
    pub fn from_json(s: &str) -> Result<Self, String> {
        let raw: SofObjectInput =
            serde_json::from_str(s).map_err(|e| format!("parse SOF JSON: {e}"))?;
        let ver = match (raw.sof_json, raw.sof_version) {
            (Some(v), _) => v,
            (None, Some(v)) => v,
            (None, None) => return Err("SOF JSON missing `sof_json` or `sof_version`".into()),
        };
        if ver != SOF_JSON_VERSION {
            return Err(format!("unsupported SOF version {ver} (expected {SOF_JSON_VERSION})"));
        }
        let expected_hash = jet_set_hash(&raw.jet_set.name)?;
        if let Some(ref h) = raw.jet_set.hash {
            if h != &expected_hash {
                return Err(format!(
                    "jet_set hash mismatch for `{}`: got {h}, expected {expected_hash}",
                    raw.jet_set.name
                ));
            }
        }
        let mut seen_params = BTreeSet::new();
        for p in &raw.params {
            if !is_valid_name(&p.name) {
                return Err(format!("invalid parameter name `{}`", p.name));
            }
            if !seen_params.insert(&p.name) {
                return Err(format!("duplicate parameter name `{}`", p.name));
            }
            parse_type_text(&p.ty)?;
        }
        let mut wit_names = BTreeSet::new();
        for w in &raw.witnesses {
            if !is_valid_name(&w.name) {
                return Err(format!("invalid witness name `{}`", w.name));
            }
            wit_names.insert(&w.name);
            parse_type_text(&w.ty)?;
        }
        if let Some(ref sigs) = raw.signatures {
            for (wname, sig) in sigs {
                if !wit_names.contains(wname) {
                    return Err(format!("signature entry `{wname}` does not match any witness"));
                }
                if let Some(ref key) = sig.key {
                    if !seen_params.contains(&key.param) {
                        return Err(format!(
                            "signature `{wname}` references unknown parameter `{}`",
                            key.param
                        ));
                    }
                }
            }
        }
        let obj = SofObject {
            sof_json: SOF_JSON_VERSION,
            jet_set: SofJetSet {
                name: raw.jet_set.name,
                hash: expected_hash,
            },
            body: raw.body,
            body_cmr: raw.body_cmr,
            source_language: raw.source_language,
            params: raw.params,
            witnesses: raw.witnesses,
            signatures: raw.signatures,
            provenance: raw.provenance,
        };
        let _ = obj.decode_body_commit()?;
        Ok(obj)
    }

    pub fn to_json_pretty(&self) -> Result<String, String> {
        serde_json::to_string_pretty(self)
            .map(|s| s + "\n")
            .map_err(|e| format!("serialize SOF JSON: {e}"))
    }

    pub fn param_types(&self) -> Result<Vec<Arc<FinalType>>, String> {
        self.params.iter().map(|p| parse_type_text(&p.ty)).collect()
    }

    pub fn param_product_type(&self) -> Result<Arc<FinalType>, String> {
        Ok(right_nested_product(&self.param_types()?))
    }

    pub fn body_bytes(&self) -> Result<Vec<u8>, String> {
        B64.decode(&self.body)
            .map_err(|e| format!("decode SOF body base64: {e}"))
    }

    /// Decode `body` into a finalized `CommitNode` of type `P -> 1`, verifying `body_cmr`
    /// and the `NoSharing` post-order witness schema.
    pub fn decode_body_commit(&self) -> Result<Arc<CommitNode>, String> {
        let bytes = self.body_bytes()?;
        let p_ty = self.param_product_type()?;
        let expected_cmr: Cmr = self
            .body_cmr
            .parse()
            .map_err(|e| format!("invalid body_cmr `{}`: {e}", self.body_cmr))?;

        let commit = match self.jet_set.name.as_str() {
            "elements" => decode_body_with_jet::<Elements>(&bytes, &p_ty)?,
            "bitcoin" => decode_body_with_jet::<Bitcoin>(&bytes, &p_ty)?,
            other => return Err(format!("unsupported jet set `{other}`")),
        };

        if commit.cmr() != expected_cmr {
            return Err(format!(
                "body_cmr mismatch: decoded {}, declared {}",
                commit.cmr(),
                expected_cmr
            ));
        }

        check_commit_witnesses(&self.witnesses, &commit)?;
        Ok(commit)
    }
}

fn decode_body_with_jet<J: Jet>(bytes: &[u8], p_ty: &Arc<FinalType>) -> Result<Arc<CommitNode>, String> {
    types::Context::with_context(|ctx| {
        let bits = BitIter::from(bytes.iter().copied());
        let node = ConstructNode::decode::<_, J>(&ctx, bits)
            .map_err(|e| format!("decode SOF body: {e}"))?;
        let src_ty = types::Type::complete(&ctx, p_ty.clone());
        let tgt_ty = types::Type::unit(&ctx);
        ctx.unify(
            &node.arrow().source,
            &src_ty,
            "SOF body source must match parameter product P",
        )
        .map_err(|e| format!("SOF body source type mismatch: {e}"))?;
        ctx.unify(
            &node.arrow().target,
            &tgt_ty,
            "SOF body target must be unit",
        )
        .map_err(|e| format!("SOF body target type mismatch: {e}"))?;
        node.finalize_types_non_program()
            .map_err(|e| format!("finalize SOF body types: {e}"))
    })
}

fn check_commit_witnesses(declared: &[SofDecl], commit: &CommitNode) -> Result<(), String> {
    let nodes: Vec<_> = commit
        .post_order_iter::<NoSharing>()
        .filter(|item| matches!(item.node.inner(), Inner::Witness(_)))
        .collect();
    if nodes.len() != declared.len() {
        return Err(format!(
            "witness count mismatch: declared {}, decoded {}",
            declared.len(),
            nodes.len()
        ));
    }
    for (decl, item) in declared.iter().zip(nodes) {
        let decl_ty = parse_type_text(&decl.ty)?;
        let actual_ty = &item.node.arrow().target;
        if &decl_ty != actual_ty {
            return Err(format!(
                "witness `{}` type mismatch: declared {}, decoded {}",
                decl.name,
                decl.ty,
                format_type_text(actual_ty)
            ));
        }
    }
    Ok(())
}

fn encode_commit_base64(commit: &CommitNode) -> String {
    let mut bytes = Vec::new();
    commit
        .encode_without_witness(&mut bytes)
        .expect("encode commit body");
    B64.encode(bytes)
}

struct SofBuildMeta<'a> {
    jet_set_name: &'a str,
    source_language: Option<String>,
    params: Vec<SofDecl>,
    source_type_by_wit: &'a HashMap<String, Option<String>>,
    signatures: Option<BTreeMap<String, SofSignature>>,
    provenance: Option<SofProvenance>,
}

fn build_sof_from_ir(ir: &DagIr, root: NodeId, meta: SofBuildMeta<'_>) -> Result<SofObject, String> {
    let SofBuildMeta {
        jet_set_name,
        source_language,
        params,
        source_type_by_wit,
        signatures,
        provenance,
    } = meta;
    let commit = ir.to_commit(root)?;
    let raw_wits = ir.witnesses_no_sharing(root);
    let mut witnesses = Vec::with_capacity(raw_wits.len());
    for (i, (opt_name, ty)) in raw_wits.into_iter().enumerate() {
        let name = opt_name.unwrap_or_else(|| format!("WIT_{i}"));
        let source_type = source_type_by_wit.get(&name).cloned().flatten();
        witnesses.push(SofDecl {
            name,
            ty: format_type_text(&ty),
            source_type,
        });
    }
    check_commit_witnesses(&witnesses, &commit)?;

    let any_src_ty = params.iter().any(|p| p.source_type.is_some())
        || witnesses.iter().any(|w| w.source_type.is_some());
    let src_lang = if any_src_ty { source_language } else { None };

    let live_wits: BTreeSet<&str> = witnesses.iter().map(|w| w.name.as_str()).collect();
    let kept_sigs = signatures.and_then(|sigs| {
        let filtered: BTreeMap<String, SofSignature> = sigs
            .into_iter()
            .filter(|(k, _)| live_wits.contains(k.as_str()))
            .collect();
        if filtered.is_empty() {
            None
        } else {
            Some(filtered)
        }
    });

    Ok(SofObject {
        sof_json: SOF_JSON_VERSION,
        jet_set: SofJetSet {
            name: jet_set_name.to_string(),
            hash: jet_set_hash(jet_set_name)?,
        },
        body: encode_commit_base64(&commit),
        body_cmr: commit.cmr().to_string(),
        source_language: src_lang,
        params,
        witnesses,
        signatures: kept_sigs,
        provenance,
    })
}

use crate::ir::NodeId;

// ---------------------------------------------------------------------------
// Object-to-object optimization (`OPT-1`)
// ---------------------------------------------------------------------------

pub fn optimize_sof(sof: &SofObject, cfg: &OptConfig) -> Result<(SofObject, usize), String> {
    if sof.jet_set.name != "elements" {
        return Err(format!(
            "optimize_sof currently supports jet_set `elements` only (got `{}`)",
            sof.jet_set.name
        ));
    }
    let commit = sof.decode_body_commit()?;
    let expected_src = commit.arrow().source.clone();
    let wit_names: Vec<String> = sof.witnesses.iter().map(|w| w.name.clone()).collect();
    let (mut ir, root) = DagIr::from_commit_named(&commit, &wit_names)?;
    let (opt_root, changes) = optimize_ir(&mut ir, root, cfg);

    if ir.get(opt_root).src != expected_src || !ir.get(opt_root).tgt.is_unit() {
        return Err(format!(
            "optimizer changed root arrow from {} -> 1 to {} -> {}",
            format_type_text(&expected_src),
            format_type_text(&ir.get(opt_root).src),
            format_type_text(&ir.get(opt_root).tgt),
        ));
    }

    let mut source_type_by_wit: HashMap<String, Option<String>> = HashMap::new();
    for w in &sof.witnesses {
        source_type_by_wit.entry(w.name.clone()).or_insert_with(|| w.source_type.clone());
    }

    let mut provenance = sof.provenance.clone();
    if let Some(ref mut prov) = provenance {
        let mut opts = prov.options.take().unwrap_or_default();
        opts.push(format!("simplicity-opt:{}", env!("CARGO_PKG_VERSION")));
        prov.options = Some(opts);
    }

    let opt_sof = build_sof_from_ir(
        &ir,
        opt_root,
        SofBuildMeta {
            jet_set_name: &sof.jet_set.name,
            source_language: sof.source_language.clone(),
            params: sof.params.clone(),
            source_type_by_wit: &source_type_by_wit,
            signatures: sof.signatures.clone(),
            provenance,
        },
    )?;
    Ok((opt_sof, changes))
}

// ---------------------------------------------------------------------------
// SimplicityHL `.simf` -> SOF compiler (with `param::` rewriting + lifting)
// ---------------------------------------------------------------------------

/// Scan `.simf` source skipping comments and string literals, replacing each
/// occurrence of `param::<NAME>` with a unique `witness::__SOF_PARAM_<idx>_<NAME>`.
/// Using a unique placeholder per occurrence allows programs that reference the
/// same parameter multiple times to compile cleanly under SimplicityHL's unique-witness rule.
fn rewrite_params_to_witnesses(src: &str) -> (String, BTreeMap<String, Vec<String>>) {
    let bytes = src.as_bytes();
    let mut out = String::with_capacity(src.len() + 64);
    let mut found: BTreeMap<String, Vec<String>> = BTreeMap::new();
    let mut occ_idx = 0usize;
    let mut i = 0usize;
    let mut block_depth = 0usize;

    while i < bytes.len() {
        // Line comment
        if block_depth == 0 && i + 1 < bytes.len() && bytes[i] == b'/' && bytes[i + 1] == b'/' {
            let start = i;
            i += 2;
            while i < bytes.len() && bytes[i] != b'\n' {
                i += 1;
            }
            out.push_str(&src[start..i]);
            continue;
        }
        // Block comment (supports nesting)
        if i + 1 < bytes.len() && bytes[i] == b'/' && bytes[i + 1] == b'*' {
            block_depth += 1;
            out.push_str("/*");
            i += 2;
            continue;
        }
        if block_depth > 0 {
            if i + 1 < bytes.len() && bytes[i] == b'*' && bytes[i + 1] == b'/' {
                block_depth -= 1;
                out.push_str("*/");
                i += 2;
            } else {
                let ch = src[i..].chars().next().unwrap();
                out.push(ch);
                i += ch.len_utf8();
            }
            continue;
        }
        // String literal
        if bytes[i] == b'"' {
            let start = i;
            i += 1;
            while i < bytes.len() {
                if bytes[i] == b'\\' && i + 1 < bytes.len() {
                    i += 2;
                } else if bytes[i] == b'"' {
                    i += 1;
                    break;
                } else {
                    i += 1;
                }
            }
            out.push_str(&src[start..i]);
            continue;
        }
        // Check for `param::IDENT` at identifier boundary
        if src[i..].starts_with("param::") {
            let prev_ok = i == 0
                || !matches!(
                    bytes[i - 1],
                    b'A'..=b'Z' | b'a'..=b'z' | b'0'..=b'9' | b'_' | b':'
                );
            if prev_ok {
                let name_start = i + "param::".len();
                let mut name_end = name_start;
                while name_end < bytes.len()
                    && matches!(
                        bytes[name_end],
                        b'A'..=b'Z' | b'a'..=b'z' | b'0'..=b'9' | b'_'
                    )
                {
                    name_end += 1;
                }
                if name_end > name_start {
                    let pname = &src[name_start..name_end];
                    let placeholder = format!("{SOF_PARAM_PREFIX}{occ_idx}_{pname}");
                    occ_idx += 1;
                    found
                        .entry(pname.to_string())
                        .or_default()
                        .push(placeholder.clone());
                    out.push_str("witness::");
                    out.push_str(&placeholder);
                    i = name_end;
                    continue;
                }
            }
        }
        let ch = src[i..].chars().next().unwrap();
        out.push(ch);
        i += ch.len_utf8();
    }
    (out, found)
}

fn is_builtin_source_type(s: &str) -> bool {
    const BUILTINS: &[&str] = &[
        "bool",
        "u1",
        "u2",
        "u4",
        "u8",
        "u16",
        "u32",
        "u64",
        "u128",
        "u256",
        "Pubkey",
        "Signature",
        "Message",
        "Message64",
        "Ctx8",
        "Scalar",
        "Fe",
        "Ge",
        "Gej",
        "Point",
        "Height",
        "Time",
        "Distance",
        "Duration",
        "Lock",
        "Amount1",
        "Asset1",
        "ExplicitAmount",
        "ExplicitAsset",
        "ExplicitNonce",
        "Option",
        "Either",
        "List",
    ];
    let bytes = s.as_bytes();
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i].is_ascii_alphabetic() || bytes[i] == b'_' {
            let start = i;
            i += 1;
            while i < bytes.len()
                && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_')
            {
                i += 1;
            }
            let ident = &s[start..i];
            if !BUILTINS.contains(&ident) {
                return false;
            }
        } else {
            i += 1;
        }
    }
    true
}

/// Produce a pair of distinct SimplicityHL literal strings `(zero_lit, one_lit)` for
/// binary-probing witness names through `CompiledProgram::satisfy`.
fn probe_literals(ty_str: &str) -> Option<(String, String)> {
    let t = ty_str.trim();
    match t {
        "bool" => return Some(("false".into(), "true".into())),
        "u1" => return Some(("0".into(), "1".into())),
        "u2" | "u4" | "u8" | "u16" | "u32" | "u64" | "u128" | "u256" | "Pubkey" | "Height"
        | "Time" | "Distance" | "Duration" | "Lock" | "Message" | "Message64" | "Scalar"
        | "Fe" | "ExplicitAmount" | "ExplicitAsset" | "ExplicitNonce" => {
            return Some(("0".into(), "1".into()));
        }
        "Signature" => {
            let z = format!("0x{}", "00".repeat(64));
            let o = format!("0x{}01", "00".repeat(63));
            return Some((z, o));
        }
        "()" => return Some(("()".into(), "()".into())),
        _ => {}
    }
    if let Some(inner) = strip_generic(t, "Option") {
        let (z, _) = probe_literals(inner)?;
        return Some(("None".into(), format!("Some({z})")));
    }
    if let Some(inner) = strip_generic(t, "Either") {
        let parts = split_top_level(inner, ',');
        if parts.len() == 2 {
            let (zl, _) = probe_literals(parts[0])?;
            let (zr, _) = probe_literals(parts[1])?;
            return Some((format!("Left({zl})"), format!("Right({zr})")));
        }
    }
    if let Some(inner) = strip_generic(t, "List") {
        let parts = split_top_level(inner, ',');
        if parts.len() == 2 {
            let (z, _) = probe_literals(parts[0])?;
            return Some(("list![]".into(), format!("list![{z}]")));
        }
    }
    if t.starts_with('[') && t.ends_with(']') {
        let inner = &t[1..t.len() - 1];
        let parts = split_top_level(inner, ';');
        if parts.len() == 2 {
            let elem = parts[0].trim();
            let count: usize = parts[1].trim().parse().ok()?;
            let (z, o) = probe_literals(elem)?;
            let zeros = vec![z.clone(); count].join(", ");
            let mut ones_vec = vec![z; count];
            if count > 0 {
                ones_vec[0] = o;
            }
            return Some((format!("[{zeros}]"), format!("[{}]", ones_vec.join(", "))));
        }
    }
    if t.starts_with('(') && t.ends_with(')') {
        let inner = &t[1..t.len() - 1];
        let parts = split_top_level(inner, ',');
        if parts.len() >= 2 {
            let mut zs = Vec::with_capacity(parts.len());
            let mut os = Vec::with_capacity(parts.len());
            let mut flipped = false;
            for part in &parts {
                let (z, o) = probe_literals(part)?;
                if !flipped && z != o {
                    os.push(o);
                    flipped = true;
                } else {
                    os.push(z.clone());
                }
                zs.push(z);
            }
            return Some((format!("({})", zs.join(", ")), format!("({})", os.join(", "))));
        }
    }
    None
}

fn strip_generic<'a>(s: &'a str, name: &str) -> Option<&'a str> {
    let rest = s.strip_prefix(name)?.strip_prefix('<')?.strip_suffix('>')?;
    Some(rest)
}

fn split_top_level(s: &str, sep: char) -> Vec<&str> {
    let mut parts = Vec::new();
    let mut depth = 0usize;
    let mut start = 0usize;
    for (i, ch) in s.char_indices() {
        match ch {
            '(' | '[' | '<' => depth += 1,
            ')' | ']' | '>' => depth = depth.saturating_sub(1),
            c if c == sep && depth == 0 => {
                parts.push(s[start..i].trim());
                start = i + ch.len_utf8();
            }
            _ => {}
        }
    }
    parts.push(s[start..].trim());
    parts
}

type WitnessProbeResult = (
    Vec<String>,
    HashMap<String, Option<String>>,
    HashMap<String, Arc<FinalType>>,
);

fn recover_witness_names_by_probe(
    compiled: &CompiledProgram,
) -> Result<WitnessProbeResult, String> {
    let mut entries: Vec<(String, String)> = compiled
        .witness_types()
        .iter()
        .map(|(w, ty)| (w.as_str().to_string(), ty.to_string()))
        .collect();
    entries.sort_by(|a, b| a.0.cmp(&b.0));

    let source_type_by_wit: HashMap<String, Option<String>> = entries
        .iter()
        .map(|(name, ty_str)| {
            let st = if is_builtin_source_type(ty_str) {
                Some(ty_str.clone())
            } else {
                None
            };
            (name.clone(), st)
        })
        .collect();

    if entries.is_empty() {
        return Ok((Vec::new(), source_type_by_wit, HashMap::new()));
    }

    // Fast path: single declared witness — every Witness node in NoSharing order belongs to it.
    if entries.len() == 1 {
        let only_name = entries[0].0.clone();
        let commit = compiled.commit();
        let mut names = Vec::new();
        let mut ty_map = HashMap::new();
        for item in commit.post_order_iter::<NoSharing>() {
            if matches!(item.node.inner(), Inner::Witness(_)) {
                names.push(only_name.clone());
                ty_map.insert(only_name.clone(), item.node.arrow().target.clone());
            }
        }
        return Ok((names, source_type_by_wit, ty_map));
    }

    // Binary probe: ceil(log2(entries.len() + 1)) satisfies uniquely identify every witness
    // (1-based index so zero-valued witnesses can never collide with an absent bit).
    let bits_needed = (usize::BITS - (entries.len()).leading_zeros()).max(1) as usize;
    let mut zero_lits = Vec::with_capacity(entries.len());
    let mut one_lits = Vec::with_capacity(entries.len());
    for (name, ty_str) in &entries {
        let (z, o) = probe_literals(ty_str).ok_or_else(|| {
            format!(
                "cannot probe witness `{name}` of unsupported type `{ty_str}` (enums/custom types require upstream IR-1 named export)"
            )
        })?;
        if z == o {
            return Err(format!(
                "witness `{name}` has zero-bit type `{ty_str}`; cannot disambiguate via probe"
            ));
        }
        zero_lits.push(z);
        one_lits.push(o);
    }

    let satisfy_with_mask = |bit_idx: Option<usize>| -> Result<Vec<(Value, Arc<FinalType>)>, String> {
        let mut map = serde_json::Map::new();
        for (i, (name, _)) in entries.iter().enumerate() {
            let code = i + 1;
            let use_one = bit_idx.is_some_and(|b| (code >> b) & 1 == 1);
            let lit = if use_one { &one_lits[i] } else { &zero_lits[i] };
            map.insert(name.clone(), serde_json::Value::String(lit.clone()));
        }
        let unres: UnresolvedValues =
            serde_json::from_value(serde_json::Value::Object(map))
                .map_err(|e| format!("build probe witness map: {e}"))?;
        let wit_vals: WitnessValues = unres
            .resolve(compiled.witness_types())
            .map_err(|e| format!("resolve probe witnesses: {e}"))?;
        let sat = compiled
            .satisfy(wit_vals)
            .map_err(|e| format!("satisfy probe witnesses: {e}"))?;
        let out = sat
            .redeem()
            .as_ref()
            .post_order_iter::<NoSharing>()
            .filter_map(|item| match item.node.inner() {
                Inner::Witness(v) => Some((v.shallow_clone(), item.node.arrow().target.clone())),
                _ => None,
            })
            .collect();
        Ok(out)
    };

    let base_wits = satisfy_with_mask(None)?;
    let mut codes = vec![0usize; base_wits.len()];
    for b in 0..bits_needed {
        let probe = satisfy_with_mask(Some(b))?;
        if probe.len() != base_wits.len() {
            return Err("witness count varied across binary probe rounds".into());
        }
        for (k, ((pv, _), (bv, _))) in probe.iter().zip(base_wits.iter()).enumerate() {
            if pv != bv {
                codes[k] |= 1 << b;
            }
        }
    }

    let mut names = Vec::with_capacity(codes.len());
    let mut ty_map = HashMap::new();
    for (k, code) in codes.into_iter().enumerate() {
        if code == 0 || code > entries.len() {
            return Err(format!(
                "binary witness probe produced invalid code {code} for occurrence {k}"
            ));
        }
        let nm = entries[code - 1].0.clone();
        ty_map.insert(nm.clone(), base_wits[k].1.clone());
        names.push(nm);
    }
    Ok((names, source_type_by_wit, ty_map))
}

/// Compile a `.simf` file into an SOF object (`f : P -> 1`), optionally optimizing it.
pub fn compile_simf_to_sof(
    src_path: &Path,
    unstable: bool,
    optimize: bool,
    cfg: &OptConfig,
) -> Result<(SofObject, usize, usize), String> {
    let raw_bytes =
        fs::read(src_path).map_err(|e| format!("read {}: {e}", src_path.display()))?;
    let src_sha = sha256::Hash::hash(&raw_bytes).to_string();
    let src = String::from_utf8(raw_bytes)
        .map_err(|e| format!("utf8 {}: {e}", src_path.display()))?;

    // Check original parameters from unmodified source (preserving order & source_type).
    let orig_ast = if unstable {
        TemplateAst::new_with_unstable(
            src.as_str(),
            &simplicityhl::UnstableFeatures::all(),
            Box::new(ElementsJetHinter::new()),
        )
    } else {
        TemplateAst::new(src.as_str(), Box::new(ElementsJetHinter::new()))
    }
    .map_err(|e| format!("parse {}: {e}", src_path.display()))?;

    let mut param_entries: Vec<(String, String)> = orig_ast
        .parameters()
        .iter()
        .map(|(p, ty)| (p.as_str().to_string(), ty.to_string()))
        .collect();
    param_entries.sort_by(|a, b| a.0.cmp(&b.0));

    let compiler_version = orig_ast.compiler_version().to_string();
    let (compile_src, rewritten_params) = if param_entries.is_empty() {
        (src.clone(), BTreeMap::new())
    } else {
        rewrite_params_to_witnesses(&src)
    };

    for (pname, _) in &param_entries {
        if !rewritten_params.contains_key(pname) {
            return Err(format!(
                "parameter `{pname}` was declared but not rewritten; check source syntax"
            ));
        }
    }

    let compiled = if unstable {
        CompiledProgram::new_with_unstable(
            compile_src.as_str(),
            &simplicityhl::UnstableFeatures::all(),
            simplicityhl::Arguments::default(),
            false,
            Box::new(ElementsJetHinter::new()),
        )
    } else {
        CompiledProgram::new(
            compile_src.as_str(),
            simplicityhl::Arguments::default(),
            false,
            Box::new(ElementsJetHinter::new()),
        )
    }
    .map_err(|e| {
        if !param_entries.is_empty() && e.to_lowercase().contains("witness") {
            format!(
                "compile failed after rewriting param:: to placeholder witnesses \
                 (param:: inside helper functions requires upstream IR-1 compiler support): {e}"
            )
        } else {
            format!("compile {}: {e}", src_path.display())
        }
    })?;

    let (wit_names, source_type_by_wit, wit_ty_map) = recover_witness_names_by_probe(&compiled)?;
    let base_commit = compiled.commit();
    let (mut ir, mut root) = DagIr::from_commit_named(&base_commit, &wit_names)?;

    let mut params = Vec::with_capacity(param_entries.len());
    let mut lift_names = Vec::with_capacity(param_entries.len());
    let mut lift_types = Vec::with_capacity(param_entries.len());
    for (pname, ty_str) in &param_entries {
        let placeholders = rewritten_params
            .get(pname)
            .ok_or_else(|| format!("missing placeholder map for parameter `{pname}`"))?;
        let fty = placeholders
            .iter()
            .find_map(|ph| wit_ty_map.get(ph).cloned())
            .ok_or_else(|| format!("parameter `{pname}` was not retained in compiled witness table"))?;
        let source_type = if is_builtin_source_type(ty_str) {
            Some(ty_str.clone())
        } else {
            None
        };
        params.push(SofDecl {
            name: pname.clone(),
            ty: format_type_text(&fty),
            source_type,
        });
        lift_names.push(pname.clone());
        lift_types.push(fty);
    }

    if !lift_names.is_empty() {
        root = lift_params_to_input(&mut ir, root, &lift_names, &lift_types)?;
    }

    let base_commit_lifted = ir.to_commit(root)?;
    let base_bytes = crate::cost::encoded_commit_bit_length(&base_commit_lifted).div_ceil(8);
    let changes = if optimize {
        let (opt_root, c) = optimize_ir(&mut ir, root, cfg);
        root = opt_root;
        c
    } else {
        0
    };

    let rel_path = src_path
        .file_name()
        .map(|s| s.to_string_lossy().to_string())
        .unwrap_or_else(|| src_path.display().to_string());
    let mut opts = Vec::new();
    if unstable {
        opts.push("--unstable".into());
    }
    if optimize {
        opts.push(format!("simplicity-opt:{}", env!("CARGO_PKG_VERSION")));
    }

    let sof = build_sof_from_ir(
        &ir,
        root,
        SofBuildMeta {
            jet_set_name: "elements",
            source_language: Some("simplicityhl".into()),
            params,
            source_type_by_wit: &source_type_by_wit,
            signatures: None,
            provenance: Some(SofProvenance {
                compiler: "simc+simplicity-opt".into(),
                compiler_version,
                entry_point: None,
                options: if opts.is_empty() { None } else { Some(opts) },
                sources: vec![SofSource {
                    path: rel_path,
                    sha256: src_sha,
                }],
                repository: None,
            }),
        },
    )?;

    Ok((sof, base_bytes, changes))
}

// ---------------------------------------------------------------------------
// `const` linker (`comp (scribe p) f`) matching `rust-simplicity#422`
// ---------------------------------------------------------------------------

fn scribe_params<'brand>(
    ctx: &types::Context<'brand>,
    values: &[Value],
) -> Arc<simplicity::node::ConstructNode<'brand>> {
    use simplicity::node::CoreConstructible as _;
    let mut iter = values.iter().rev();
    match iter.next() {
        None => Arc::<ConstructNode>::unit(ctx),
        Some(last) => iter.fold(Arc::<ConstructNode>::scribe(ctx, last), |acc, v| {
            let c = Arc::<ConstructNode>::scribe(ctx, v);
            Arc::<ConstructNode>::pair(&c, &acc).expect("scribe source type is free")
        }),
    }
}

/// Link an SOF object with parameter values using the `const` strategy (`comp (scribe p) f`).
pub fn link_sof_const(
    sof: &SofObject,
    param_values: &BTreeMap<String, Value>,
) -> Result<Arc<CommitNode>, String> {
    let bytes = sof.body_bytes()?;
    let expected_cmr: Cmr = sof
        .body_cmr
        .parse()
        .map_err(|e| format!("invalid body_cmr `{}`: {e}", sof.body_cmr))?;

    for name in param_values.keys() {
        if !sof.params.iter().any(|p| &p.name == name) {
            return Err(format!("unknown parameter `{name}`"));
        }
    }
    let mut ordered = Vec::with_capacity(sof.params.len());
    for p in &sof.params {
        let p_ty = parse_type_text(&p.ty)?;
        let val = param_values
            .get(&p.name)
            .ok_or_else(|| format!("missing value for parameter `{}`", p.name))?;
        if val.ty() != p_ty.as_ref() {
            return Err(format!(
                "parameter `{}` type mismatch: expected {}, got {}",
                p.name,
                p.ty,
                format_type_text(val.ty())
            ));
        }
        ordered.push(val.shallow_clone());
    }

    let commit = types::Context::with_context(|ctx| {
        let bits = BitIter::from(bytes.iter().copied());
        let body = match sof.jet_set.name.as_str() {
            "elements" => ConstructNode::decode::<_, Elements>(&ctx, bits),
            "bitcoin" => ConstructNode::decode::<_, Bitcoin>(&ctx, bits),
            other => return Err(format!("unsupported jet set `{other}`")),
        }
        .map_err(|e| format!("decode SOF body: {e}"))?;

        if body.cmr() != expected_cmr {
            return Err(format!(
                "body_cmr mismatch: decoded {}, declared {}",
                body.cmr(),
                expected_cmr
            ));
        }

        let linked = if ordered.is_empty() {
            body
        } else {
            use simplicity::node::CoreConstructible as _;
            let params_node = scribe_params(&ctx, &ordered);
            Arc::<ConstructNode>::comp(&params_node, &body)
                .map_err(|e| format!("link comp(scribe(params), body): {e}"))?
        };
        linked
            .finalize_types()
            .map_err(|e| format!("finalize linked program: {e}"))
    })?;

    check_commit_witnesses(&sof.witnesses, &commit)?;
    Ok(commit)
}

/// Satisfy a linked `1 -> 1` SOF `CommitNode` with named witness values.
/// Omitted witnesses (for untaken branches) are zero-filled, matching `rust-simplicity#422`.
pub fn satisfy_sof(
    sof: &SofObject,
    linked: &CommitNode,
    witness_values: &BTreeMap<String, Value>,
) -> Result<Arc<RedeemNode>, String> {
    for name in witness_values.keys() {
        if !sof.witnesses.iter().any(|w| &w.name == name) {
            return Err(format!("unknown witness `{name}`"));
        }
    }
    let mut vals_by_name: HashMap<&str, Value> = HashMap::new();
    for w in &sof.witnesses {
        let w_ty = parse_type_text(&w.ty)?;
        let val = if let Some(v) = witness_values.get(&w.name) {
            if v.ty() != w_ty.as_ref() {
                return Err(format!(
                    "witness `{}` type mismatch: expected {}, got {}",
                    w.name,
                    w.ty,
                    format_type_text(v.ty())
                ));
            }
            v.shallow_clone()
        } else {
            Value::zero(&w_ty)
        };
        vals_by_name.insert(w.name.as_str(), val);
    }

    let ordered_wits: Vec<Value> = sof
        .witnesses
        .iter()
        .map(|w| vals_by_name[w.name.as_str()].shallow_clone())
        .collect();
    let mut cursor = ordered_wits.into_iter();

    struct FillWitnesses<I>(I);
    impl<I: Iterator<Item = Value>> simplicity::node::Converter<simplicity::node::Commit, simplicity::node::Redeem>
        for FillWitnesses<I>
    {
        type Error = String;

        fn convert_witness(
            &mut self,
            _: &simplicity::dag::PostOrderIterItem<&CommitNode>,
            _: &simplicity::node::NoWitness,
        ) -> Result<Value, Self::Error> {
            self.0
                .next()
                .ok_or_else(|| "internal error: ran out of witness values".to_string())
        }

        fn convert_disconnect(
            &mut self,
            _: &simplicity::dag::PostOrderIterItem<&CommitNode>,
            _: Option<&Arc<RedeemNode>>,
            _: &simplicity::node::NoDisconnect,
        ) -> Result<Arc<RedeemNode>, Self::Error> {
            Err("Disconnect is not supported in SOF satisfaction".into())
        }

        fn convert_data(
            &mut self,
            data: &simplicity::dag::PostOrderIterItem<&CommitNode>,
            inner: Inner<&Arc<RedeemNode>, &Arc<RedeemNode>, &Value>,
        ) -> Result<Arc<simplicity::node::RedeemData>, Self::Error> {
            let inner_data = inner
                .map(|n| n.cached_data())
                .map_disconnect(|d| d.cached_data())
                .map_witness(Value::shallow_clone);
            Ok(Arc::new(simplicity::node::RedeemData::new(
                data.node.arrow().clone(),
                inner_data,
            )))
        }
    }

    let redeem = linked.finalize(&mut FillWitnesses(&mut cursor))?;
    if cursor.next().is_some() {
        return Err("internal error: leftover witness values".into());
    }
    Ok(redeem)
}

/// Parse a JSON map of `{ "NAME": "literal" }` or `{ "NAME": { "value": "literal", ... } }`
/// against declared SOF types.
pub fn parse_values_json(
    json_str: &str,
    decls: &[SofDecl],
) -> Result<BTreeMap<String, Value>, String> {
    let raw: BTreeMap<String, serde_json::Value> =
        serde_json::from_str(json_str).map_err(|e| format!("parse values JSON: {e}"))?;
    let mut ty_map: HashMap<&str, Arc<FinalType>> = HashMap::new();
    for d in decls {
        ty_map.insert(d.name.as_str(), parse_type_text(&d.ty)?);
    }
    let mut out = BTreeMap::new();
    for (name, val_json) in raw {
        let ty = ty_map
            .get(name.as_str())
            .ok_or_else(|| format!("unknown field `{name}` in values JSON"))?;
        let lit = match val_json {
            serde_json::Value::String(s) => s,
            serde_json::Value::Object(obj) => obj
                .get("value")
                .and_then(|v| v.as_str())
                .ok_or_else(|| format!("field `{name}` object missing string `value`"))?
                .to_string(),
            serde_json::Value::Number(n) => n.to_string(),
            serde_json::Value::Bool(b) => b.to_string(),
            other => return Err(format!("unsupported JSON value for `{name}`: {other}")),
        };
        let v = parse_value_for_final(&lit, ty)
            .map_err(|e| format!("parse value for `{name}` (`{}`): {e}", format_type_text(ty)))?;
        out.insert(name, v);
    }
    Ok(out)
}

/// Parse a SimplicityHL-style value literal directly into a `simplicity::Value` of type `ty`.
pub fn parse_value_for_final(s: &str, ty: &Arc<FinalType>) -> Result<Value, String> {
    let t = s.trim();
    if ty.is_unit() {
        return if t == "()" || t.is_empty() {
            Ok(Value::unit())
        } else {
            Err(format!("expected `()`, got `{t}`"))
        };
    }
    if let Some(n) = ty.as_word() {
        let n_bits = 1usize << n;
        if let Some(hex) = t.strip_prefix("0x").or_else(|| t.strip_prefix("0X")) {
            let need_bytes = n_bits.div_ceil(8);
            if n_bits >= 8 {
                let bytes = decode_hex(hex)?;
                if bytes.len() != need_bytes {
                    return Err(format!(
                        "hex length mismatch: expected {need_bytes} bytes, got {}",
                        bytes.len()
                    ));
                }
                return Value::from_compact_bits(&mut BitIter::from(bytes.into_iter()), ty)
                    .map_err(|e| format!("word from hex: {e}"));
            }
            let val = u8::from_str_radix(hex, 16).map_err(|e| format!("hex parse: {e}"))?;
            return int_to_word_value(n as usize, val as u128);
        }
        if let Some(bin) = t.strip_prefix("0b").or_else(|| t.strip_prefix("0B")) {
            if bin.len() != n_bits {
                return Err(format!(
                    "binary length mismatch: expected {n_bits} bits, got {}",
                    bin.len()
                ));
            }
            let mut packed = vec![0u8; n_bits.div_ceil(8)];
            for (i, ch) in bin.chars().enumerate() {
                match ch {
                    '0' => {}
                    '1' => packed[i / 8] |= 1 << (7 - (i % 8)),
                    _ => return Err(format!("invalid binary digit `{ch}`")),
                }
            }
            return Value::from_compact_bits(&mut BitIter::from(packed.into_iter()), ty)
                .map_err(|e| format!("word from binary: {e}"));
        }
        if t == "false" && n == 0 {
            return Ok(Value::u1(0));
        }
        if t == "true" && n == 0 {
            return Ok(Value::u1(1));
        }
        let num = t
            .replace('_', "")
            .parse::<u128>()
            .map_err(|e| format!("invalid integer `{t}`: {e}"))?;
        return int_to_word_value(n as usize, num);
    }
    if let Some((l_ty, r_ty)) = ty.as_sum() {
        if l_ty.is_unit() && t == "None" {
            return Ok(Value::left(Value::unit(), r_ty.clone()));
        }
        if let Some(inner) = l_ty.is_unit().then(|| strip_call(t, "Some")).flatten() {
            let rv = parse_value_for_final(inner, r_ty)?;
            return Ok(Value::right(l_ty.clone(), rv));
        }
        if let Some(inner) = strip_call(t, "Left") {
            let lv = parse_value_for_final(inner, l_ty)?;
            return Ok(Value::left(lv, r_ty.clone()));
        }
        if let Some(inner) = strip_call(t, "Right") {
            let rv = parse_value_for_final(inner, r_ty)?;
            return Ok(Value::right(l_ty.clone(), rv));
        }
        return Err(format!("expected sum literal (`Left`/`Right`/`Some`/`None`), got `{t}`"));
    }
    if let Some((l_ty, r_ty)) = ty.as_product() {
        if t.starts_with('(') && t.ends_with(')') {
            let inner = &t[1..t.len() - 1];
            let parts = split_top_level(inner, ',');
            if parts.len() == 2 {
                let lv = parse_value_for_final(parts[0], l_ty)?;
                let rv = parse_value_for_final(parts[1], r_ty)?;
                return Ok(Value::product(lv, rv));
            }
            if parts.len() > 2 {
                let lv = parse_value_for_final(parts[0], l_ty)?;
                let rest = format!("({})", parts[1..].join(", "));
                let rv = parse_value_for_final(&rest, r_ty)?;
                return Ok(Value::product(lv, rv));
            }
        }
        return Err(format!("expected tuple literal, got `{t}`"));
    }
    Err(format!("unsupported type `{}` for literal `{t}`", format_type_text(ty)))
}

fn strip_call<'a>(s: &'a str, name: &str) -> Option<&'a str> {
    s.strip_prefix(name)?.strip_prefix('(')?.strip_suffix(')')
}

fn int_to_word_value(n: usize, num: u128) -> Result<Value, String> {
    let n_bits = 1usize << n;
    if n_bits < 128 && (num >> n_bits) != 0 {
        return Err(format!("value {num} does not fit in {n_bits} bits"));
    }
    let mut bytes = num.to_be_bytes().to_vec();
    let need = n_bits.div_ceil(8);
    if need > bytes.len() {
        let mut padded = vec![0u8; need - bytes.len()];
        padded.extend_from_slice(&bytes);
        bytes = padded;
    } else if need < bytes.len() {
        bytes = bytes[bytes.len() - need..].to_vec();
    }
    let ty = FinalType::two_two_n(n).map_err(|e| e.to_string())?;
    if n_bits < 8 {
        let packed = (num as u8) << (8 - n_bits);
        return Value::from_compact_bits(&mut BitIter::from(vec![packed].into_iter()), &ty)
            .map_err(|e| format!("word from int: {e}"));
    }
    Value::from_compact_bits(&mut BitIter::from(bytes.into_iter()), &ty)
        .map_err(|e| format!("word from int: {e}"))
}

fn decode_hex(hex: &str) -> Result<Vec<u8>, String> {
    let clean: String = hex.chars().filter(|c| !c.is_whitespace() && *c != '_').collect();
    if !clean.len().is_multiple_of(2) {
        return Err("hex string must have even length".into());
    }
    let mut out = Vec::with_capacity(clean.len() / 2);
    for i in (0..clean.len()).step_by(2) {
        let b = u8::from_str_radix(&clean[i..i + 2], 16)
            .map_err(|e| format!("invalid hex byte `{}`: {e}", &clean[i..i + 2]))?;
        out.push(b);
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::corpus::EnvSpec;
    use crate::verify::{verify_program_full, verify_tamper_rejected};

    #[test]
    fn type_text_round_trips_and_rejects_non_canonical() {
        let cases = [
            "1",
            "2",
            "2^8",
            "2^256",
            "2^512",
            "2?",
            "2^256?",
            "2^256*2^8",
            "(2^256+2^512)*2",
            "2??",
        ];
        for s in cases {
            let ty = parse_type_text(s).unwrap_or_else(|e| panic!("parse `{s}` failed: {e}"));
            assert_eq!(format_type_text(&ty), s);
        }
        assert!(parse_type_text("2^256*2^256").is_err(), "2^256*2^256 should require `2^512`");
        assert!(parse_type_text("(2^256)?").is_err(), "(2^256)? should require `2^256?`");
        assert!(parse_type_text("1+2").is_err(), "1+2 should require `2?`");
        assert!(parse_type_text("2^1").is_err(), "2^1 should require `2`");
        assert!(parse_type_text("2^3").is_err(), "2^3 is not a power of 2");
    }

    #[test]
    fn jet_set_hash_is_deterministic_hex64() {
        let eh1 = jet_set_hash("elements").unwrap();
        let eh2 = jet_set_hash("elements").unwrap();
        let bh = jet_set_hash("bitcoin").unwrap();
        assert_eq!(eh1, eh2);
        assert_eq!(eh1.len(), 64);
        assert_eq!(bh.len(), 64);
        assert_ne!(eh1, bh);
        assert!(eh1.chars().all(|c| c.is_ascii_hexdigit() && !c.is_ascii_uppercase()));
    }

    #[test]
    fn p2pk_emit_sof_link_and_verify() {
        let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
        let simf = root.join("upstream/SimplicityHL/examples/p2pk.simf");
        let args_s = fs::read_to_string(root.join("upstream/SimplicityHL/examples/p2pk.args")).unwrap();
        let wit_s = fs::read_to_string(root.join("upstream/SimplicityHL/examples/p2pk.wit")).unwrap();

        let (sof, _, _) = compile_simf_to_sof(&simf, false, true, &OptConfig::default()).unwrap();
        let json = sof.to_json_pretty().unwrap();
        let decoded = SofObject::from_json(&json).unwrap();
        assert_eq!(decoded.params.len(), 1);
        assert_eq!(decoded.params[0].name, "ALICE_PUBLIC_KEY");
        assert_eq!(decoded.params[0].ty, "2^256");
        assert_eq!(decoded.witnesses.len(), 1);
        assert_eq!(decoded.witnesses[0].name, "ALICE_SIGNATURE");
        assert_eq!(decoded.witnesses[0].ty, "2^512");

        let params = parse_values_json(&args_s, &decoded.params).unwrap();
        let wits = parse_values_json(&wit_s, &decoded.witnesses).unwrap();
        let linked = link_sof_const(&decoded, &params).unwrap();
        let redeem = satisfy_sof(&decoded, &linked, &wits).unwrap();
        let env = EnvSpec::default().to_elements_env();
        let (vr, pruned) = verify_program_full(&redeem, &env).unwrap();
        assert!(vr.c_consensus_ok);
        assert!(verify_tamper_rejected(&pruned, &env).unwrap() > 0);

        // Wrong pubkey parameter must fail execution.
        let mut wrong_params = BTreeMap::new();
        wrong_params.insert("ALICE_PUBLIC_KEY".into(), Value::u256([0x42u8; 32]));
        let wrong_linked = link_sof_const(&decoded, &wrong_params).unwrap();
        assert_ne!(wrong_linked.cmr(), linked.cmr());
        let wrong_redeem = satisfy_sof(&decoded, &wrong_linked, &wits).unwrap();
        assert!(verify_program_full(&wrong_redeem, &env).is_err());
    }

    #[test]
    fn multi_param_sof_links_two_instances_from_one_body_cmr() {
        let src = r#"
fn main() {
    let preimage: u256 = witness::PREIMAGE;
    match witness::USE_PRIMARY {
        true => {
            assert!(jet::lt_32(0, param::MIN_NONCE));
            let h: u256 = jet::sha_256_ctx_8_finalize(
                jet::sha_256_ctx_8_add_32(jet::sha_256_ctx_8_init(), preimage)
            );
            assert!(jet::eq_256(h, param::PRIMARY_HASH));
        },
        false => {
            // Reference `param::MIN_NONCE` a second time to verify repeated params work.
            assert!(jet::eq_32(param::MIN_NONCE, witness::NONCE));
            let h: u256 = jet::sha_256_ctx_8_finalize(
                jet::sha_256_ctx_8_add_32(jet::sha_256_ctx_8_init(), preimage)
            );
            assert!(jet::eq_256(h, param::BACKUP_HASH));
        },
    }
}
"#;
        let tmp = std::env::temp_dir().join("simplicity_opt_multi_param_test.simf");
        fs::write(&tmp, src).unwrap();
        let (sof, _, _) = compile_simf_to_sof(&tmp, false, true, &OptConfig::default()).unwrap();
        let _ = fs::remove_file(&tmp);

        let json = sof.to_json_pretty().unwrap();
        let decoded = SofObject::from_json(&json).unwrap();
        let param_names: Vec<&str> = decoded.params.iter().map(|p| p.name.as_str()).collect();
        assert_eq!(param_names, vec!["BACKUP_HASH", "MIN_NONCE", "PRIMARY_HASH"]);

        let pre1 = [0x11u8; 32];
        let pre2 = [0x22u8; 32];
        let h1 = sha256::Hash::hash(&pre1).to_byte_array();
        let h2 = sha256::Hash::hash(&pre2).to_byte_array();
        let env = EnvSpec::default().to_elements_env();

        // Instance 1: spend primary path
        let mut p1 = BTreeMap::new();
        p1.insert("PRIMARY_HASH".into(), Value::u256(h1));
        p1.insert("BACKUP_HASH".into(), Value::u256(h2));
        p1.insert("MIN_NONCE".into(), Value::u32(7));
        let linked1 = link_sof_const(&decoded, &p1).unwrap();
        let mut w1 = BTreeMap::new();
        w1.insert("USE_PRIMARY".into(), Value::u1(1));
        w1.insert("PREIMAGE".into(), Value::u256(pre1));
        let r1 = satisfy_sof(&decoded, &linked1, &w1).unwrap();
        let (vr1, pruned1) = verify_program_full(&r1, &env).unwrap();
        assert!(vr1.c_consensus_ok);
        assert!(verify_tamper_rejected(&pruned1, &env).unwrap() > 0);

        // Instance 2: different params, spend backup path
        let mut p2 = BTreeMap::new();
        p2.insert("PRIMARY_HASH".into(), Value::u256([0xaa; 32]));
        p2.insert("BACKUP_HASH".into(), Value::u256(h2));
        p2.insert("MIN_NONCE".into(), Value::u32(99));
        let linked2 = link_sof_const(&decoded, &p2).unwrap();
        assert_ne!(linked1.cmr(), linked2.cmr());
        let mut w2 = BTreeMap::new();
        w2.insert("USE_PRIMARY".into(), Value::u1(0));
        w2.insert("PREIMAGE".into(), Value::u256(pre2));
        w2.insert("NONCE".into(), Value::u32(99));
        let r2 = satisfy_sof(&decoded, &linked2, &w2).unwrap();
        let (vr2, pruned2) = verify_program_full(&r2, &env).unwrap();
        assert!(vr2.c_consensus_ok);
        assert!(verify_tamper_rejected(&pruned2, &env).unwrap() > 0);
    }

    #[test]
    fn shrincs_main_sof_links_stateful_and_stateless() {
        let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
        let simf = root.join("benchmarks/corpus_src/shrincs_main.simf");
        let (sof, _, _) =
            compile_simf_to_sof(&simf, false, false, &OptConfig::default()).unwrap();
        let json = sof.to_json_pretty().unwrap();
        let decoded = SofObject::from_json(&json).unwrap();
        assert!(decoded.params.is_empty());
        assert_eq!(decoded.witnesses.len(), 1);
        assert_eq!(decoded.witnesses[0].name, "PROOF");

        let linked = link_sof_const(&decoded, &BTreeMap::new()).unwrap();
        let env = EnvSpec::default().to_elements_env();

        for wit_rel in [
            "upstream/shrincs-simplicity-verifier/examples/shrincs/shrincs_main_stateful.wit",
            "upstream/shrincs-simplicity-verifier/examples/shrincs/shrincs_main_stateless.wit",
        ] {
            let wit_s = fs::read_to_string(root.join(wit_rel)).unwrap();
            let unres: UnresolvedValues = serde_json::from_str(&wit_s).unwrap();
            let ast = TemplateAst::new(
                fs::read_to_string(&simf).unwrap(),
                Box::new(ElementsJetHinter::new()),
            )
            .unwrap();
            let compiled = ast
                .instantiate(simplicityhl::Arguments::default(), false)
                .unwrap();
            let wit_vals = unres.resolve(compiled.witness_types()).unwrap();
            let sat = compiled.satisfy(wit_vals).unwrap();
            let proof_val = sat
                .redeem()
                .as_ref()
                .post_order_iter::<NoSharing>()
                .find_map(|item| match item.node.inner() {
                    Inner::Witness(v) => Some(v.shallow_clone()),
                    _ => None,
                })
                .unwrap();
            let mut wm = BTreeMap::new();
            wm.insert("PROOF".into(), proof_val);
            let redeem = satisfy_sof(&decoded, &linked, &wm).unwrap();
            let (vr, pruned) = verify_program_full(&redeem, &env).unwrap();
            assert!(vr.c_consensus_ok);
            assert!(verify_tamper_rejected(&pruned, &env).unwrap() > 0);
        }
    }

    #[test]
    fn opt_sof_preserves_signatures_and_accepts_sof_version() {
        let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
        let simf = root.join("upstream/SimplicityHL/examples/p2pk.simf");
        let (mut sof, _, _) =
            compile_simf_to_sof(&simf, false, false, &OptConfig::default()).unwrap();
        let mut sigs = BTreeMap::new();
        sigs.insert(
            "ALICE_SIGNATURE".to_string(),
            SofSignature {
                scheme: "bip340".into(),
                key: Some(SofSigKey {
                    param: "ALICE_PUBLIC_KEY".into(),
                }),
                message_builder: SofMessageBuilder {
                    jet: "sig_all_hash".into(),
                },
            },
        );
        sof.signatures = Some(sigs);

        // Verify `#486` input tolerance (`sof_version: 0`, no `jet_set.hash`).
        let mut v: serde_json::Value = serde_json::to_value(&sof).unwrap();
        let obj = v.as_object_mut().unwrap();
        obj.remove("sof_json");
        obj.insert("sof_version".into(), serde_json::json!(0));
        obj.get_mut("jet_set")
            .unwrap()
            .as_object_mut()
            .unwrap()
            .remove("hash");
        let ir2_parsed = SofObject::from_json(&serde_json::to_string(&v).unwrap()).unwrap();
        let (opt, _) = optimize_sof(&ir2_parsed, &OptConfig::default()).unwrap();
        assert_eq!(opt.sof_json, 0);
        assert_eq!(opt.jet_set.hash.len(), 64);
        assert_eq!(opt.signatures, sof.signatures);
    }
}
