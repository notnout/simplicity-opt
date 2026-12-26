use std::borrow::Cow;
use std::fs;
use std::io::Read;
use std::path::{Path, PathBuf};
use std::sync::Arc;

use base64::engine::general_purpose::STANDARD as B64;
use base64::Engine as _;
use flate2::read::GzDecoder;
use serde::{Deserialize, Serialize};
use simplicity::elements;
use simplicity::jet::elements::ElementsEnv;
use simplicity::jet::Elements;
use simplicity::node::RedeemNode;
use simplicity::BitIter;
use simplicityhl::ast::ElementsJetHinter;
use simplicityhl::{Arguments, CompiledProgram, WitnessValues};

#[derive(Clone, Debug, Default, Serialize, Deserialize)]
pub struct EnvSpec {
    pub lock_time_blocks: Option<u32>,
    pub lock_time_seconds: Option<u32>,
    pub sequence_height: Option<u16>,
    pub sequence_enable_locktime_no_rbf: bool,
    pub include_fee_output: bool,
}

impl EnvSpec {
    pub fn to_elements_env(&self) -> ElementsEnv<Arc<elements::Transaction>> {
        let lock_time = if let Some(h) = self.lock_time_blocks {
            elements::LockTime::Blocks(elements::locktime::Height::from_consensus(h).unwrap())
        } else if let Some(t) = self.lock_time_seconds {
            elements::LockTime::from_time(t).unwrap()
        } else {
            elements::LockTime::ZERO
        };
        let sequence = if let Some(d) = self.sequence_height {
            elements::Sequence::from_height(d)
        } else if self.sequence_enable_locktime_no_rbf
            || self.lock_time_blocks.is_some()
            || self.lock_time_seconds.is_some()
        {
            elements::Sequence::ENABLE_LOCKTIME_NO_RBF
        } else {
            elements::Sequence::MAX
        };
        simplicityhl::dummy_env::dummy_with(lock_time, sequence, self.include_fee_output)
    }
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct CachedEntry {
    pub name: String,
    pub category: String,
    pub env: EnvSpec,
    /// Unpruned program bytes (base64).
    pub prog_b64: String,
    /// Unpruned witness bytes (base64).
    pub wit_b64: String,
    /// Whether this program reads Elements environment jets.
    pub source_note: String,
}

pub struct CorpusItem {
    pub name: String,
    pub category: String,
    pub env_spec: EnvSpec,
    pub unpruned: Arc<RedeemNode>,
    pub source_note: String,
}

pub fn corpus_cache_dir(root: &Path) -> PathBuf {
    root.join(".cache").join("corpus")
}

struct HlSpec {
    name: &'static str,
    category: &'static str,
    src_rel: &'static str,
    args_rel: Option<&'static str>,
    wit_rel: Option<&'static str>,
    env: EnvSpec,
    unstable: bool,
}

fn hl_specs() -> Vec<HlSpec> {
    let e_default = EnvSpec::default;
    vec![
        HlSpec {
            name: "hl_cat",
            category: "simplicityhl",
            src_rel: "upstream/SimplicityHL/examples/cat.simf",
            args_rel: None,
            wit_rel: None,
            env: e_default(),
            unstable: false,
        },
        HlSpec {
            name: "hl_ctv",
            category: "simplicityhl",
            src_rel: "upstream/SimplicityHL/examples/ctv.simf",
            args_rel: None,
            wit_rel: None,
            env: e_default(),
            unstable: false,
        },
        HlSpec {
            name: "hl_pattern_matching",
            category: "simplicityhl",
            src_rel: "upstream/SimplicityHL/examples/pattern_matching.simf",
            args_rel: None,
            wit_rel: None,
            env: e_default(),
            unstable: false,
        },
        HlSpec {
            name: "hl_hash_loop",
            category: "simplicityhl",
            src_rel: "upstream/SimplicityHL/examples/hash_loop.simf",
            args_rel: None,
            wit_rel: None,
            env: e_default(),
            unstable: false,
        },
        HlSpec {
            name: "hl_raw_hash",
            category: "simplicityhl",
            src_rel: "upstream/SimplicityHL/examples/raw_hash.simf",
            args_rel: None,
            wit_rel: None,
            env: e_default(),
            unstable: true,
        },
        HlSpec {
            name: "hl_modules",
            category: "simplicityhl",
            src_rel: "upstream/SimplicityHL/examples/modules.simf",
            args_rel: None,
            wit_rel: None,
            env: e_default(),
            unstable: true,
        },
        HlSpec {
            name: "hl_array_fold",
            category: "simplicityhl",
            src_rel: "upstream/SimplicityHL/examples/array_fold.simf",
            args_rel: None,
            wit_rel: None,
            env: e_default(),
            unstable: false,
        },
        HlSpec {
            name: "hl_p2pk",
            category: "simplicityhl",
            src_rel: "upstream/SimplicityHL/examples/p2pk.simf",
            args_rel: Some("upstream/SimplicityHL/examples/p2pk.args"),
            wit_rel: Some("upstream/SimplicityHL/examples/p2pk.wit"),
            env: e_default(),
            unstable: false,
        },
        HlSpec {
            name: "hl_p2pkh",
            category: "simplicityhl",
            src_rel: "upstream/SimplicityHL/examples/p2pkh.simf",
            args_rel: None,
            wit_rel: Some("upstream/SimplicityHL/examples/p2pkh.wit"),
            env: e_default(),
            unstable: false,
        },
        HlSpec {
            name: "hl_p2ms",
            category: "simplicityhl",
            src_rel: "upstream/SimplicityHL/examples/p2ms.simf",
            args_rel: None,
            wit_rel: Some("upstream/SimplicityHL/examples/p2ms.wit"),
            env: e_default(),
            unstable: false,
        },
        HlSpec {
            name: "hl_htlc_complete",
            category: "simplicityhl",
            src_rel: "upstream/SimplicityHL/examples/htlc.simf",
            args_rel: None,
            wit_rel: Some("upstream/SimplicityHL/examples/htlc.complete.wit"),
            env: e_default(),
            unstable: false,
        },
        HlSpec {
            name: "hl_hodl_vault",
            category: "simplicityhl",
            src_rel: "upstream/SimplicityHL/examples/hodl_vault.simf",
            args_rel: None,
            wit_rel: Some("upstream/SimplicityHL/examples/hodl_vault.wit"),
            env: EnvSpec {
                lock_time_blocks: Some(1000),
                ..e_default()
            },
            unstable: false,
        },
        HlSpec {
            name: "hl_escrow_timeout",
            category: "simplicityhl",
            src_rel: "upstream/SimplicityHL/examples/escrow_with_delay.simf",
            args_rel: None,
            wit_rel: Some("upstream/SimplicityHL/examples/escrow_with_delay.timeout.wit"),
            env: EnvSpec {
                sequence_height: Some(1000),
                ..e_default()
            },
            unstable: false,
        },
        HlSpec {
            name: "hl_last_will_inherit",
            category: "simplicityhl",
            src_rel: "upstream/SimplicityHL/examples/last_will.simf",
            args_rel: None,
            wit_rel: Some("upstream/SimplicityHL/examples/last_will.inherit.wit"),
            env: EnvSpec {
                sequence_height: Some(25_920),
                ..e_default()
            },
            unstable: true,
        },
        HlSpec {
            name: "hl_presigned_vault",
            category: "simplicityhl",
            src_rel: "upstream/SimplicityHL/examples/presigned_vault.simf",
            args_rel: None,
            wit_rel: Some("upstream/SimplicityHL/examples/presigned_vault.complete.wit"),
            env: EnvSpec {
                sequence_height: Some(1000),
                ..e_default()
            },
            unstable: false,
        },
        HlSpec {
            name: "hl_transfer_timeout",
            category: "simplicityhl",
            src_rel: "upstream/SimplicityHL/examples/transfer_with_timeout.simf",
            args_rel: None,
            wit_rel: Some("upstream/SimplicityHL/examples/transfer_with_timeout.transfer.wit"),
            env: e_default(),
            unstable: false,
        },
        HlSpec {
            name: "hl_fee_bump",
            category: "simplicityhl",
            src_rel: "upstream/SimplicityHL/examples/non_interactive_fee_bump.simf",
            args_rel: None,
            wit_rel: Some("upstream/SimplicityHL/examples/non_interactive_fee_bump.wit"),
            env: EnvSpec {
                lock_time_seconds: Some(1_734_967_235 + 600),
                sequence_enable_locktime_no_rbf: true,
                include_fee_output: true,
                ..e_default()
            },
            unstable: false,
        },
        HlSpec {
            name: "hl_sighash_all_acp",
            category: "simplicityhl",
            src_rel: "upstream/SimplicityHL/examples/sighash_all_anyonecanpay.simf",
            args_rel: None,
            wit_rel: Some("upstream/SimplicityHL/examples/sighash_all_anyonecanpay.wit"),
            env: e_default(),
            unstable: false,
        },
        HlSpec {
            name: "hl_sighash_all_apo",
            category: "simplicityhl",
            src_rel: "upstream/SimplicityHL/examples/sighash_all_anyprevout.simf",
            args_rel: None,
            wit_rel: Some("upstream/SimplicityHL/examples/sighash_all_anyprevout.wit"),
            env: e_default(),
            unstable: false,
        },
        HlSpec {
            name: "hl_sighash_none",
            category: "simplicityhl",
            src_rel: "upstream/SimplicityHL/examples/sighash_none.simf",
            args_rel: None,
            wit_rel: Some("upstream/SimplicityHL/examples/sighash_none.wit"),
            env: e_default(),
            unstable: false,
        },
        HlSpec {
            name: "hl_sighash_single",
            category: "simplicityhl",
            src_rel: "upstream/SimplicityHL/examples/sighash_single.simf",
            args_rel: None,
            wit_rel: Some("upstream/SimplicityHL/examples/sighash_single.wit"),
            env: e_default(),
            unstable: false,
        },
        // SHRINCS PQ Verifier (staged clang-preprocessed copy)
        HlSpec {
            name: "shrincs_stateful",
            category: "pq_shrincs",
            src_rel: "benchmarks/corpus_src/shrincs_main.simf",
            args_rel: None,
            wit_rel: Some("upstream/shrincs-simplicity-verifier/examples/shrincs/shrincs_main_stateful.wit"),
            env: e_default(),
            unstable: false,
        },
        HlSpec {
            name: "shrincs_stateless",
            category: "pq_shrincs",
            src_rel: "benchmarks/corpus_src/shrincs_main.simf",
            args_rel: None,
            wit_rel: Some("upstream/shrincs-simplicity-verifier/examples/shrincs/shrincs_main_stateless.wit"),
            env: e_default(),
            unstable: false,
        },
        HlSpec {
            name: "pq_lamport",
            category: "pq_shrincs",
            src_rel: "benchmarks/corpus_src/lamport_main.simf",
            args_rel: None,
            wit_rel: Some("upstream/shrincs-simplicity-verifier/examples/lamport/lamport_main.wit"),
            env: e_default(),
            unstable: false,
        },
    ]
}

/// Compile a standalone SimplicityHL (`.simf`) file (with optional `.args` and `.wit` JSON files)
/// into an unpruned `RedeemNode`.
pub fn compile_simf_file(
    src_path: &Path,
    args_path: Option<&Path>,
    wit_path: Option<&Path>,
    unstable: bool,
) -> Result<Arc<RedeemNode>, String> {
    let label = src_path.display().to_string();
    let src = fs::read_to_string(src_path)
        .map_err(|e| format!("read {label}: {e}"))?;

    let args = if let Some(ap) = args_path {
        let s = fs::read_to_string(ap)
            .map_err(|e| format!("read args {}: {e}", ap.display()))?;
        let unres: simplicityhl::UnresolvedValues = serde_json::from_str(&s)
            .map_err(|e| format!("parse args {}: {e}", ap.display()))?;
        let ast = if unstable {
            simplicityhl::TemplateAst::new_with_unstable(
                Cow::Owned(src.clone()),
                &simplicityhl::UnstableFeatures::all(),
                Box::new(ElementsJetHinter::new()),
            )
        } else {
            simplicityhl::TemplateAst::new(Cow::Owned(src.clone()), Box::new(ElementsJetHinter::new()))
        }
        .map_err(|e| format!("parse {label}: {e}"))?;
        let args: Arguments = unres
            .resolve(ast.parameters())
            .map_err(|e| format!("resolve args {label}: {e}"))?;
        args
    } else {
        Arguments::default()
    };

    let compiled = if unstable {
        CompiledProgram::new_with_unstable(
            Cow::Owned(src),
            &simplicityhl::UnstableFeatures::all(),
            args,
            false,
            Box::new(ElementsJetHinter::new()),
        )
    } else {
        CompiledProgram::new(
            Cow::Owned(src),
            args,
            false,
            Box::new(ElementsJetHinter::new()),
        )
    }
    .map_err(|e| format!("compile {label}: {e}"))?;

    let wit_vals: WitnessValues = if let Some(wp) = wit_path {
        let s = fs::read_to_string(wp)
            .map_err(|e| format!("read wit {}: {e}", wp.display()))?;
        let unres: simplicityhl::UnresolvedValues = serde_json::from_str(&s)
            .map_err(|e| format!("parse wit {}: {e}", wp.display()))?;
        unres
            .resolve(compiled.witness_types())
            .map_err(|e| format!("resolve wit {label}: {e}"))?
    } else if !compiled.witness_types().as_ref().is_empty() {
        return Err(format!(
            "{label} declares witness inputs; please pass --wit <file.wit>"
        ));
    } else {
        WitnessValues::default()
    };

    let sat = compiled
        .satisfy(wit_vals)
        .map_err(|e| format!("satisfy {label}: {e}"))?;
    Ok(sat.redeem().clone())
}

fn compile_hl(root: &Path, spec: &HlSpec) -> Result<CachedEntry, String> {
    let src_path = root.join(spec.src_rel);
    let args_path = spec.args_rel.map(|p| root.join(p));
    let wit_path = spec.wit_rel.map(|p| root.join(p));
    let redeem = compile_simf_file(
        &src_path,
        args_path.as_deref(),
        wit_path.as_deref(),
        spec.unstable,
    )?;
    let (prog_bytes, wit_bytes) = redeem.to_vec_with_witness();

    Ok(CachedEntry {
        name: spec.name.to_string(),
        category: spec.category.to_string(),
        env: spec.env.clone(),
        prog_b64: B64.encode(&prog_bytes),
        wit_b64: B64.encode(&wit_bytes),
        source_note: spec.src_rel.to_string(),
    })
}

fn parse_groth_wit_value(v: &serde_json::Value) -> simplicity::Value {
    use simplicity::Value;
    if let Some(h) = v.get("w").and_then(|x| x.as_str()) {
        let bytes: Vec<u8> = (0..h.len())
            .step_by(2)
            .map(|i| u8::from_str_radix(&h[i..i + 2], 16).unwrap())
            .collect();
        let bits = bytes.len() * 8;
        match bits {
            8 => Value::u8(bytes[0]),
            16 => Value::u16(u16::from_be_bytes(bytes.try_into().unwrap())),
            32 => Value::u32(u32::from_be_bytes(bytes.try_into().unwrap())),
            64 => Value::u64(u64::from_be_bytes(bytes.try_into().unwrap())),
            128 => Value::u128(u128::from_be_bytes(bytes.try_into().unwrap())),
            256 => Value::u256(bytes.try_into().unwrap()),
            512 => Value::u512(bytes.try_into().unwrap()),
            _ => panic!("unsupported witness word width {bits}"),
        }
    } else if let Some(arr) = v.get("p").and_then(|x| x.as_array()) {
        let l = parse_groth_wit_value(&arr[0]);
        let r = parse_groth_wit_value(&arr[1]);
        Value::product(l, r)
    } else {
        panic!("unsupported witness JSON value: {v}");
    }
}

fn compile_groth16_fp_mul(root: &Path) -> Result<CachedEntry, String> {
    let p_path = root.join("upstream/simple-groth16/examples/fp_mul.simpl");
    let w_path = root.join("upstream/simple-groth16/examples/fp_mul.w0.json");
    let prog_txt = fs::read_to_string(&p_path).map_err(|e| format!("read fp_mul.simpl: {e}"))?;
    let wit_txt = fs::read_to_string(&w_path).map_err(|e| format!("read fp_mul.w0.json: {e}"))?;
    let forest = simplicity::human_encoding::Forest::parse::<Elements>(&prog_txt)
        .map_err(|e| format!("parse fp_mul.simpl: {e}"))?;
    let spec: serde_json::Value =
        serde_json::from_str(&wit_txt).map_err(|e| format!("parse fp_mul.w0.json: {e}"))?;
    let mut wit_map = std::collections::HashMap::new();
    for (k, v) in spec.as_object().unwrap() {
        wit_map.insert(Arc::from(k.as_str()), parse_groth_wit_value(v));
    }
    let mut node_res = None;
    simplicity::types::Context::with_context(|ctx| {
        if let Some(construct) = forest.to_witness_node(&ctx, &wit_map) {
            node_res = Some(
                construct
                    .finalize_unpruned()
                    .map_err(|e| format!("finalize fp_mul: {e}")),
            );
        }
    });
    let node = node_res
        .ok_or_else(|| "to_witness_node returned None".to_string())??;
    let (prog_bytes, wit_bytes) = node.to_vec_with_witness();
    Ok(CachedEntry {
        name: "groth16_fp_mul".into(),
        category: "raw_simplicity".into(),
        env: EnvSpec::default(),
        prog_b64: B64.encode(&prog_bytes),
        wit_b64: B64.encode(&wit_bytes),
        source_note: "upstream/simple-groth16/examples/fp_mul.simpl".into(),
    })
}

fn compile_groth16_multiplier(root: &Path) -> Result<CachedEntry, String> {
    let uprog_path = root.join("upstream/simple-groth16/examples/multiplier/verifier.uprog");
    let names_path = root.join("upstream/simple-groth16/examples/multiplier/verifier.wnames");
    let w_path = root.join("upstream/simple-groth16/examples/multiplier/verifier.w0.json.gz");
    let prog_bytes = fs::read(&uprog_path).map_err(|e| format!("read verifier.uprog: {e}"))?;
    let names: Vec<String> = serde_json::from_str(
        &fs::read_to_string(&names_path).map_err(|e| format!("read verifier.wnames: {e}"))?,
    )
    .map_err(|e| format!("parse verifier.wnames: {e}"))?;
    let mut wit_txt = String::new();
    GzDecoder::new(fs::File::open(&w_path).map_err(|e| format!("open verifier.w0.json.gz: {e}"))?)
        .read_to_string(&mut wit_txt)
        .map_err(|e| format!("gunzip verifier.w0.json.gz: {e}"))?;
    let spec: serde_json::Value =
        serde_json::from_str(&wit_txt).map_err(|e| format!("parse verifier.w0.json: {e}"))?;
    let mut wit_map = std::collections::HashMap::new();
    for (k, v) in spec.as_object().unwrap() {
        wit_map.insert(k.as_str(), parse_groth_wit_value(v));
    }
    let mut wbytes = Vec::new();
    {
        let mut bw = simplicity::BitWriter::new(&mut wbytes);
        for name in &names {
            let v = wit_map
                .get(name.as_str())
                .ok_or_else(|| format!("missing witness value for {name}"))?;
            simplicity::encode_value(v, &mut bw).map_err(|e| format!("encode witness: {e}"))?;
        }
        bw.flush_all().map_err(|e| format!("flush witness: {e}"))?;
    }
    // Validate decode cleanly
    let _node = RedeemNode::decode::<_, _, Elements>(
        BitIter::from(prog_bytes.iter().copied()),
        BitIter::from(wbytes.iter().copied()),
    )
    .map_err(|e| format!("decode groth16 multiplier: {e}"))?;
    Ok(CachedEntry {
        name: "groth16_multiplier".into(),
        category: "raw_simplicity".into(),
        env: EnvSpec::default(),
        prog_b64: B64.encode(&prog_bytes),
        wit_b64: B64.encode(&wbytes),
        source_note: "upstream/simple-groth16/examples/multiplier/verifier.uprog".into(),
    })
}

/// Compile and cache all corpus benchmarks. Skips already-cached unless `force == true`.
pub fn build_cache(root: &Path, force: bool, include_big: bool) -> (Vec<String>, Vec<(String, String)>) {
    let cache_dir = corpus_cache_dir(root);
    fs::create_dir_all(&cache_dir).expect("create cache dir");

    let mut ok = Vec::new();
    let mut skipped = Vec::new();

    for spec in hl_specs() {
        let out_file = cache_dir.join(format!("{}.json", spec.name));
        if out_file.exists() && !force {
            ok.push(spec.name.to_string());
            continue;
        }
        match compile_hl(root, &spec) {
            Ok(entry) => {
                let s = serde_json::to_string(&entry).unwrap();
                fs::write(&out_file, s).unwrap();
                ok.push(spec.name.to_string());
            }
            Err(e) => {
                skipped.push((spec.name.to_string(), e));
            }
        }
    }

    // Raw Simplicity: groth16_fp_mul
    let fp_file = cache_dir.join("groth16_fp_mul.json");
    if fp_file.exists() && !force {
        ok.push("groth16_fp_mul".into());
    } else {
        match compile_groth16_fp_mul(root) {
            Ok(entry) => {
                fs::write(&fp_file, serde_json::to_string(&entry).unwrap()).unwrap();
                ok.push("groth16_fp_mul".into());
            }
            Err(e) => skipped.push(("groth16_fp_mul".into(), e)),
        }
    }

    if include_big {
        let mult_file = cache_dir.join("groth16_multiplier.json");
        if mult_file.exists() && !force {
            ok.push("groth16_multiplier".into());
        } else {
            match compile_groth16_multiplier(root) {
                Ok(entry) => {
                    fs::write(&mult_file, serde_json::to_string(&entry).unwrap()).unwrap();
                    ok.push("groth16_multiplier".into());
                }
                Err(e) => skipped.push(("groth16_multiplier".into(), e)),
            }
        }
    }

    (ok, skipped)
}

/// Load all cached corpus items matching optional substring filter.
pub fn load_corpus(root: &Path, filter: Option<&str>) -> Result<Vec<CorpusItem>, String> {
    let cache_dir = corpus_cache_dir(root);
    if !cache_dir.exists() {
        return Err("corpus cache missing; run `simp-opt build-cache` first".into());
    }
    let mut entries: Vec<PathBuf> = fs::read_dir(&cache_dir)
        .map_err(|e| format!("read cache dir: {e}"))?
        .filter_map(|e| e.ok().map(|x| x.path()))
        .filter(|p| p.extension().and_then(|s| s.to_str()) == Some("json"))
        .collect();
    entries.sort();

    let mut out = Vec::new();
    for p in entries {
        let stem = p.file_stem().and_then(|s| s.to_str()).unwrap_or("");
        if let Some(f) = filter {
            if !stem.contains(f) {
                continue;
            }
        }
        let s = fs::read_to_string(&p).map_err(|e| format!("read {}: {e}", p.display()))?;
        let entry: CachedEntry =
            serde_json::from_str(&s).map_err(|e| format!("parse {}: {e}", p.display()))?;
        let prog_bytes = B64
            .decode(&entry.prog_b64)
            .map_err(|e| format!("b64 prog {}: {e}", entry.name))?;
        let wit_bytes = B64
            .decode(&entry.wit_b64)
            .map_err(|e| format!("b64 wit {}: {e}", entry.name))?;
        let unpruned = RedeemNode::decode::<_, _, Elements>(
            BitIter::from(prog_bytes.iter().copied()),
            BitIter::from(wit_bytes.iter().copied()),
        )
        .map_err(|e| format!("decode {}: {e}", entry.name))?;
        out.push(CorpusItem {
            name: entry.name,
            category: entry.category,
            env_spec: entry.env,
            unpruned,
            source_note: entry.source_note,
        });
    }
    Ok(out)
}
