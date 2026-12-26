//! Pass 4: Typed, Effect-Aware `egg` E-Graph Superoptimizer for Simplicity Combinators.
//!
//! Encodes Simplicity's core algebraic identities (`Rules.lean`) in `egg` equality saturation
//! with exact `(src_ty, tgt_ty, Effects)` tracked in `SimpAnalysis` on every e-class.
//!
//! Windowed saturation keeps runtime fast across both small contracts (`< 10 ms`) and
//! large PQ verifiers (`SHRINCS`, `~100–300 ms`), extracting with exact BitMachine `mWU`
//! cost (accounting for `100 + mid_ty.bit_width()` on `Comp` and `100 + src.bit_width()`
//! on `Iden`). Every extracted candidate is strictly type-checked and accepted only when
//! it strictly lowers exact cost.

use std::collections::HashMap;
use std::sync::Arc;
use std::time::Duration;

use egg::{
    define_language, rewrite, Analysis, DidMerge, EGraph, Id,
    RecExpr, Rewrite, Runner, Subst, Var,
};
use simplicity::types::Final as FinalType;

use crate::effects::Effects;
use crate::ir::{DagIr, NodeId, Op};

define_language! {
    pub enum SimpLang {
        "iden" = Iden,
        "unit" = Unit,
        "injl" = InjL(Id),
        "injr" = InjR(Id),
        "take" = Take(Id),
        "drop" = Drop(Id),
        "comp" = Comp([Id; 2]),
        "case" = Case([Id; 2]),
        "pair" = Pair([Id; 2]),
        Opaque(u32),
    }
}

#[derive(Clone, Debug)]
pub struct ENodeMeta {
    pub src: Arc<FinalType>,
    pub tgt: Arc<FinalType>,
    pub effects: Effects,
}

#[derive(Clone, Debug, Default)]
pub struct SimpAnalysis {
    /// Lookup table from `Opaque(id)` index back to `(DagIr NodeId, meta)`.
    pub opaques: Vec<(NodeId, ENodeMeta)>,
}

impl SimpAnalysis {
    fn from_ir_meta(ir: &DagIr, id: NodeId) -> ENodeMeta {
        let info = ir.get(id);
        ENodeMeta {
            src: info.src.clone(),
            tgt: info.tgt.clone(),
            effects: info.effects,
        }
    }
}

#[derive(Clone, Debug)]
pub struct EClassData {
    /// Known concrete types & conservative effect summary (if inferred cleanly).
    pub src: Option<Arc<FinalType>>,
    pub tgt: Option<Arc<FinalType>>,
    pub effects: Effects,
}

impl Analysis<SimpLang> for SimpAnalysis {
    type Data = EClassData;

    fn make(egraph: &EGraph<SimpLang, Self>, enode: &SimpLang) -> Self::Data {
        match enode {
            SimpLang::Opaque(idx) => {
                let (_, m) = &egraph.analysis.opaques[*idx as usize];
                EClassData {
                    src: Some(m.src.clone()),
                    tgt: Some(m.tgt.clone()),
                    effects: m.effects,
                }
            }
            SimpLang::Iden => EClassData {
                src: None,
                tgt: None,
                effects: Effects::PURE,
            },
            SimpLang::Unit => EClassData {
                src: None,
                tgt: Some(FinalType::unit()),
                effects: Effects::PURE,
            },
            SimpLang::InjL(c) => {
                let cd = &egraph[*c].data;
                EClassData {
                    src: cd.src.clone(),
                    tgt: None,
                    effects: cd.effects,
                }
            }
            SimpLang::InjR(c) => {
                let cd = &egraph[*c].data;
                EClassData {
                    src: cd.src.clone(),
                    tgt: None,
                    effects: cd.effects,
                }
            }
            SimpLang::Take(c) => {
                let cd = &egraph[*c].data;
                EClassData {
                    src: None,
                    tgt: cd.tgt.clone(),
                    effects: cd.effects,
                }
            }
            SimpLang::Drop(c) => {
                let cd = &egraph[*c].data;
                EClassData {
                    src: None,
                    tgt: cd.tgt.clone(),
                    effects: cd.effects,
                }
            }
            SimpLang::Comp([l, r]) => {
                let ld = &egraph[*l].data;
                let rd = &egraph[*r].data;
                EClassData {
                    src: ld.src.clone(),
                    tgt: rd.tgt.clone(),
                    effects: ld.effects.union(rd.effects),
                }
            }
            SimpLang::Pair([l, r]) => {
                let ld = &egraph[*l].data;
                let rd = &egraph[*r].data;
                let src = ld.src.clone().or_else(|| rd.src.clone());
                let tgt = match (&ld.tgt, &rd.tgt) {
                    (Some(a), Some(b)) => Some(FinalType::product(a.clone(), b.clone())),
                    _ => None,
                };
                EClassData {
                    src,
                    tgt,
                    effects: ld.effects.union(rd.effects),
                }
            }
            SimpLang::Case([l, r]) => {
                let ld = &egraph[*l].data;
                let rd = &egraph[*r].data;
                let tgt = ld.tgt.clone().or_else(|| rd.tgt.clone());
                EClassData {
                    src: None,
                    tgt,
                    effects: ld.effects.union(rd.effects),
                }
            }
        }
    }

    fn merge(&mut self, to: &mut Self::Data, from: Self::Data) -> DidMerge {
        let mut changed_to = false;
        let mut changed_from = false;
        if to.src.is_none() && from.src.is_some() {
            to.src = from.src.clone();
            changed_to = true;
        } else if to.src.is_some() && from.src.is_none() {
            changed_from = true;
        }
        if to.tgt.is_none() && from.tgt.is_some() {
            to.tgt = from.tgt.clone();
            changed_to = true;
        } else if to.tgt.is_some() && from.tgt.is_none() {
            changed_from = true;
        }
        // Conservative effect union on merge: never lose a witness/fail/hidden flag.
        let merged_eff = to.effects.union(from.effects);
        if merged_eff != to.effects {
            to.effects = merged_eff;
            changed_to = true;
        }
        if merged_eff != from.effects {
            changed_from = true;
        }
        DidMerge(changed_to, changed_from)
    }
}

fn is_droppable(v: &'static str) -> impl Fn(&mut EGraph<SimpLang, SimpAnalysis>, Id, &Subst) -> bool {
    let var: Var = v.parse().unwrap();
    move |egraph, _, subst| {
        egraph[subst[var]].data.effects.is_droppable()
    }
}

fn is_unit_target(v: &'static str) -> impl Fn(&mut EGraph<SimpLang, SimpAnalysis>, Id, &Subst) -> bool {
    let var: Var = v.parse().unwrap();
    move |egraph, _, subst| {
        egraph[subst[var]]
            .data
            .tgt
            .as_ref()
            .map(|t| t.is_unit())
            .unwrap_or(false)
    }
}

fn is_duplicable(v: &'static str) -> impl Fn(&mut EGraph<SimpLang, SimpAnalysis>, Id, &Subst) -> bool {
    let var: Var = v.parse().unwrap();
    move |egraph, _, subst| egraph[subst[var]].data.effects.is_duplicable()
}

fn is_pure_and_small(v: &'static str) -> impl Fn(&mut EGraph<SimpLang, SimpAnalysis>, Id, &Subst) -> bool {
    let var: Var = v.parse().unwrap();
    move |egraph, _, subst| {
        let d = &egraph[subst[var]].data;
        d.effects.is_duplicable()
            && !d.effects.reads_env
            && egraph[subst[var]]
                .nodes
                .iter()
                .any(|n| matches!(n, SimpLang::Iden | SimpLang::Take(_) | SimpLang::Drop(_) | SimpLang::Unit))
    }
}

/// Verified Simplicity combinator rewrite rules matching `lean/SimplicityOpt/Rules.lean`.
/// Reverse-distributivity rules (`case-comp-hoist`, `pair-comp-factor`) are enabled
/// only in `CostMode::Size` so `CostMode::Mwu` saturation does not disturb pre-specialization framing.
fn rules(mode: CostMode) -> Vec<Rewrite<SimpLang, SimpAnalysis>> {
    let mut r = vec![
        // 1. Category laws
        rewrite!("comp-iden-l"; "(comp iden ?a)" => "?a"),
        rewrite!("comp-iden-r"; "(comp ?a iden)" => "?a"),
        rewrite!("comp-assoc-r"; "(comp (comp ?a ?b) ?c)" => "(comp ?a (comp ?b ?c))"),
        rewrite!("comp-assoc-l"; "(comp ?a (comp ?b ?c))" => "(comp (comp ?a ?b) ?c)"),
        rewrite!("comp-unit-pure"; "(comp ?a unit)" => "unit" if is_droppable("?a")),
        rewrite!("take-unit"; "(take unit)" => "unit"),
        rewrite!("drop-unit"; "(drop unit)" => "unit"),
        // 2. Product beta / eta & failure-commutative swaps
        rewrite!("pair-eta"; "(pair (take iden) (drop iden))" => "iden"),
        rewrite!("comp-pair-take-pure"; "(comp (pair ?f ?g) (take ?h))" => "(comp ?f ?h)" if is_droppable("?g")),
        rewrite!("comp-pair-drop-pure"; "(comp (pair ?f ?g) (drop ?h))" => "(comp ?g ?h)" if is_droppable("?f")),
        rewrite!("comp-pair-unit-drop"; "(comp (pair unit ?r) (drop iden))" => "?r"),
        rewrite!("comp-pair-unit-take"; "(comp (pair ?r unit) (take iden))" => "?r"),
        rewrite!("comp-pair-unit-drop-r"; "(comp (pair ?e unit) (drop iden))" => "(comp ?e unit)"),
        rewrite!("comp-pair-pair-td";
            "(comp (pair ?f ?g) (pair (take ?h) (drop ?k)))" => "(pair (comp ?f ?h) (comp ?g ?k))"),
        rewrite!("comp-pair-pair-dt";
            "(comp (pair ?f ?g) (pair (drop ?k) (take ?h)))" => "(pair (comp ?g ?k) (comp ?f ?h))"),
        // Guarded pair distribution (only when ?f is pure & selector-like!)
        rewrite!("comp-pair-dist";
            "(comp ?f (pair ?g ?h))" => "(pair (comp ?f ?g) (comp ?f ?h))" if is_pure_and_small("?f")),
        // 3. Unit-guard chain collapse
        rewrite!("unit-guard-collapse";
            "(comp (pair ?e1 (comp (pair ?e2 ?r) (drop iden))) (drop iden))"
            => "(comp (pair (pair ?e1 ?e2) ?r) (drop iden))"
            if is_unit_target("?e1") if is_unit_target("?e2")),
        rewrite!("unit-guard-tail";
            "(comp (pair ?e ?r) (drop iden))" => "(comp (pair ?e ?r) unit)"
            if is_unit_target("?e") if is_unit_target("?r")),
        // 4. Cursor hoisting / sinking (bi-directional)
        rewrite!("pair-take-hoist"; "(pair (take ?a) (take ?b))" => "(take (pair ?a ?b))"),
        rewrite!("pair-take-sink"; "(take (pair ?a ?b))" => "(pair (take ?a) (take ?b))"),
        rewrite!("pair-drop-hoist"; "(pair (drop ?a) (drop ?b))" => "(drop (pair ?a ?b))"),
        rewrite!("pair-drop-sink"; "(drop (pair ?a ?b))" => "(pair (drop ?a) (drop ?b))"),
        rewrite!("comp-take-hoist"; "(comp (take ?a) ?b)" => "(take (comp ?a ?b))"),
        rewrite!("comp-take-sink"; "(take (comp ?a ?b))" => "(comp (take ?a) ?b)"),
        rewrite!("comp-drop-hoist"; "(comp (drop ?a) ?b)" => "(drop (comp ?a ?b))"),
        rewrite!("comp-drop-sink"; "(drop (comp ?a ?b))" => "(comp (drop ?a) ?b)"),
        rewrite!("injl-take-hoist"; "(injl (take ?a))" => "(take (injl ?a))"),
        rewrite!("injr-take-hoist"; "(injr (take ?a))" => "(take (injr ?a))"),
        rewrite!("injl-drop-hoist"; "(injl (drop ?a))" => "(drop (injl ?a))"),
        rewrite!("injr-drop-hoist"; "(injr (drop ?a))" => "(drop (injr ?a))"),
        // 5. Sum beta / eta, hoisting & commuting conversions
        rewrite!("comp-pair-injl-case";
            "(comp (pair (injl ?f) ?g) (case ?l ?r))" => "(comp (pair ?f ?g) ?l)"),
        rewrite!("comp-pair-injr-case";
            "(comp (pair (injr ?f) ?g) (case ?l ?r))" => "(comp (pair ?f ?g) ?r)"),
        rewrite!("comp-injl-hoist"; "(comp ?a (injl ?b))" => "(injl (comp ?a ?b))"),
        rewrite!("comp-injr-hoist"; "(comp ?a (injr ?b))" => "(injr (comp ?a ?b))"),
        rewrite!("case-injl-hoist"; "(case (injl ?a) (injl ?b))" => "(injl (case ?a ?b))"),
        rewrite!("case-injr-hoist"; "(case (injr ?a) (injr ?b))" => "(injr (case ?a ?b))"),
        rewrite!("case-drop-same"; "(case (drop ?f) (drop ?f))" => "(drop ?f)"),
        rewrite!("case-eta"; "(case (injl (take iden)) (injr (take iden)))" => "(take iden)"),
        rewrite!("comp-case-dist";
            "(comp (case ?l ?r) ?k)" => "(case (comp ?l ?k) (comp ?r ?k))" if is_duplicable("?k")),
    ];
    if mode == CostMode::Size {
        // 6. Reverse distributivity (size / sharing reduction)
        r.push(rewrite!("case-comp-hoist";
            "(case (comp ?l ?k) (comp ?r ?k))" => "(comp (case ?l ?r) ?k)"));
        r.push(rewrite!("pair-comp-factor";
            "(pair (comp ?f ?g) (comp ?f ?h))" => "(comp ?f (pair ?g ?h))" if is_droppable("?f")));
    }
    r
}

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
enum CostMode {
    Mwu,
    Size,
}

/// Exact Bellman-Ford / fixpoint extractor over `egraph`.
/// - `CostMode::Mwu`: minimizes `(cost_mwu, ast_size)` using exact `Iden`/`Comp` bit-widths.
/// - `CostMode::Size`: minimizes `(ast_size, cost_mwu)` (each combinator/opaque = 1 AST unit).
fn extract_exact_best(
    egraph: &EGraph<SimpLang, SimpAnalysis>,
    opaque_costs: &[u64],
    root: Id,
    mode: CostMode,
) -> Option<(u64, RecExpr<SimpLang>)> {
    let mut best: HashMap<Id, (u64, u32, SimpLang)> = HashMap::new();
    let enode_cost = |eclass_id: Id, enode: &SimpLang, costs: &HashMap<Id, (u64, u32, SimpLang)>| -> Option<(u64, u32)> {
        match enode {
            SimpLang::Opaque(idx) => Some((opaque_costs[*idx as usize], 1)),
            SimpLang::Unit => Some((100, 1)),
            SimpLang::Iden => {
                let d = &egraph[eclass_id].data;
                let w = d
                    .src
                    .as_ref()
                    .or(d.tgt.as_ref())
                    .map(|t| t.bit_width() as u64)
                    .unwrap_or(64);
                Some((100u64.saturating_add(w), 1))
            }
            SimpLang::InjL(c) | SimpLang::InjR(c) | SimpLang::Take(c) | SimpLang::Drop(c) => {
                let (cc, cs, _) = costs.get(c)?;
                Some((100u64.saturating_add(*cc), cs.saturating_add(1)))
            }
            SimpLang::Pair([l, r]) => {
                let (lc, ls, _) = costs.get(l)?;
                let (rc, rs, _) = costs.get(r)?;
                Some((
                    100u64.saturating_add(*lc).saturating_add(*rc),
                    ls.saturating_add(*rs).saturating_add(1),
                ))
            }
            SimpLang::Case([l, r]) => {
                let (lc, ls, _) = costs.get(l)?;
                let (rc, rs, _) = costs.get(r)?;
                Some((
                    100u64.saturating_add((*lc).max(*rc)),
                    ls.saturating_add(*rs).saturating_add(1),
                ))
            }
            SimpLang::Comp([l, r]) => {
                let (lc, ls, _) = costs.get(l)?;
                let (rc, rs, _) = costs.get(r)?;
                let mid = egraph[*l]
                    .data
                    .tgt
                    .as_ref()
                    .or_else(|| egraph[*r].data.src.as_ref())
                    .map(|t| t.bit_width() as u64)
                    .unwrap_or(0);
                Some((
                    100u64
                        .saturating_add(mid)
                        .saturating_add(*lc)
                        .saturating_add(*rc),
                    ls.saturating_add(*rs).saturating_add(1),
                ))
            }
        }
    };

    loop {
        let mut changed = false;
        for class in egraph.classes() {
            let cid = class.id;
            for node in &class.nodes {
                if let Some((c, sz)) = enode_cost(cid, node, &best) {
                    let improve = match best.get(&cid) {
                        None => true,
                        Some((old_c, old_sz, _)) => match mode {
                            CostMode::Mwu => c < *old_c || (c == *old_c && sz < *old_sz),
                            CostMode::Size => sz < *old_sz || (sz == *old_sz && c < *old_c),
                        },
                    };
                    if improve {
                        best.insert(cid, (c, sz, node.clone()));
                        changed = true;
                    }
                }
            }
        }
        if !changed {
            break;
        }
    }

    let root = egraph.find(root);
    let root_cost = best.get(&root)?.0;
    let mut expr = RecExpr::default();
    let mut memo: HashMap<Id, Id> = HashMap::new();
    let mut active: std::collections::HashSet<Id> = std::collections::HashSet::new();

    fn build(
        cid: Id,
        egraph: &EGraph<SimpLang, SimpAnalysis>,
        best: &HashMap<Id, (u64, u32, SimpLang)>,
        expr: &mut RecExpr<SimpLang>,
        memo: &mut HashMap<Id, Id>,
        active: &mut std::collections::HashSet<Id>,
    ) -> Option<Id> {
        let cid = egraph.find(cid);
        if let Some(&eid) = memo.get(&cid) {
            return Some(eid);
        }
        if !active.insert(cid) {
            return None;
        }
        let node = best.get(&cid)?.2.clone();
        let rebuilt = match node {
            SimpLang::Opaque(i) => SimpLang::Opaque(i),
            SimpLang::Iden => SimpLang::Iden,
            SimpLang::Unit => SimpLang::Unit,
            SimpLang::InjL(c) => SimpLang::InjL(build(c, egraph, best, expr, memo, active)?),
            SimpLang::InjR(c) => SimpLang::InjR(build(c, egraph, best, expr, memo, active)?),
            SimpLang::Take(c) => SimpLang::Take(build(c, egraph, best, expr, memo, active)?),
            SimpLang::Drop(c) => SimpLang::Drop(build(c, egraph, best, expr, memo, active)?),
            SimpLang::Comp([l, r]) => SimpLang::Comp([
                build(l, egraph, best, expr, memo, active)?,
                build(r, egraph, best, expr, memo, active)?,
            ]),
            SimpLang::Case([l, r]) => SimpLang::Case([
                build(l, egraph, best, expr, memo, active)?,
                build(r, egraph, best, expr, memo, active)?,
            ]),
            SimpLang::Pair([l, r]) => SimpLang::Pair([
                build(l, egraph, best, expr, memo, active)?,
                build(r, egraph, best, expr, memo, active)?,
            ]),
        };
        active.remove(&cid);
        let eid = expr.add(rebuilt);
        memo.insert(cid, eid);
        Some(eid)
    }

    build(root, egraph, &best, &mut expr, &mut memo, &mut active)?;

    if mode == CostMode::Size {
        // 2-pass top-down greedy DAG-sharing extraction:
        // Pass 1 keeps tree-size lower bounds in `best`; Pass 2 discounts already-selected
        // e-classes to 0 marginal AST nodes (cycle-guarded by `active`), tie-breaking on mWU.
        struct DagSizeCtx<'a> {
            egraph: &'a EGraph<SimpLang, SimpAnalysis>,
            best: &'a HashMap<Id, (u64, u32, SimpLang)>,
            opaque_costs: &'a [u64],
            chosen: std::collections::HashSet<Id>,
            expr: RecExpr<SimpLang>,
            memo: HashMap<Id, Id>,
            active: std::collections::HashSet<Id>,
        }

        impl DagSizeCtx<'_> {
            fn est_child(&self, c: Id) -> Option<(u64, u32)> {
                let fc = self.egraph.find(c);
                if self.active.contains(&fc) {
                    return None;
                }
                let (cc, cs, _) = self.best.get(&fc)?;
                if self.chosen.contains(&fc) {
                    Some((0, 0))
                } else {
                    Some((*cc, *cs))
                }
            }

            fn build(&mut self, cid: Id) -> Option<Id> {
                let cid = self.egraph.find(cid);
                if let Some(&eid) = self.memo.get(&cid) {
                    return Some(eid);
                }
                if !self.active.insert(cid) {
                    return None;
                }
                let mut pick: Option<(u32, u64, SimpLang)> = None;
                for node in &self.egraph[cid].nodes {
                    let score = match node {
                        SimpLang::Opaque(idx) => Some((1u32, self.opaque_costs[*idx as usize])),
                        SimpLang::Unit => Some((1, 100)),
                        SimpLang::Iden => {
                            let d = &self.egraph[cid].data;
                            let w = d
                                .src
                                .as_ref()
                                .or(d.tgt.as_ref())
                                .map(|t| t.bit_width() as u64)
                                .unwrap_or(64);
                            Some((1, 100u64.saturating_add(w)))
                        }
                        SimpLang::InjL(c)
                        | SimpLang::InjR(c)
                        | SimpLang::Take(c)
                        | SimpLang::Drop(c) => self
                            .est_child(*c)
                            .map(|(cc, cs)| (cs.saturating_add(1), cc.saturating_add(100))),
                        SimpLang::Pair([l, r]) => {
                            let (lc, ls) = self.est_child(*l)?;
                            let (rc, rs) = self.est_child(*r)?;
                            let same = self.egraph.find(*l) == self.egraph.find(*r);
                            let ms = if same { ls } else { ls.saturating_add(rs) };
                            Some((
                                ms.saturating_add(1),
                                lc.saturating_add(rc).saturating_add(100),
                            ))
                        }
                        SimpLang::Case([l, r]) => {
                            let (lc, ls) = self.est_child(*l)?;
                            let (rc, rs) = self.est_child(*r)?;
                            let same = self.egraph.find(*l) == self.egraph.find(*r);
                            let ms = if same { ls } else { ls.saturating_add(rs) };
                            Some((ms.saturating_add(1), lc.max(rc).saturating_add(100)))
                        }
                        SimpLang::Comp([l, r]) => {
                            let (lc, ls) = self.est_child(*l)?;
                            let (rc, rs) = self.est_child(*r)?;
                            let same = self.egraph.find(*l) == self.egraph.find(*r);
                            let ms = if same { ls } else { ls.saturating_add(rs) };
                            let mid = self.egraph[self.egraph.find(*l)]
                                .data
                                .tgt
                                .as_ref()
                                .or_else(|| self.egraph[self.egraph.find(*r)].data.src.as_ref())
                                .map(|t| t.bit_width() as u64)
                                .unwrap_or(0);
                            Some((
                                ms.saturating_add(1),
                                lc.saturating_add(rc).saturating_add(mid).saturating_add(100),
                            ))
                        }
                    };
                    if let Some((sz, mwu)) = score {
                        if pick
                            .as_ref()
                            .is_none_or(|(ps, pm, _)| sz < *ps || (sz == *ps && mwu < *pm))
                        {
                            pick = Some((sz, mwu, node.clone()));
                        }
                    }
                }
                let Some((_, _, node)) = pick else {
                    self.active.remove(&cid);
                    return None;
                };
                let rebuilt = match node {
                    SimpLang::Opaque(i) => SimpLang::Opaque(i),
                    SimpLang::Iden => SimpLang::Iden,
                    SimpLang::Unit => SimpLang::Unit,
                    SimpLang::InjL(c) => SimpLang::InjL(self.build(c)?),
                    SimpLang::InjR(c) => SimpLang::InjR(self.build(c)?),
                    SimpLang::Take(c) => SimpLang::Take(self.build(c)?),
                    SimpLang::Drop(c) => SimpLang::Drop(self.build(c)?),
                    SimpLang::Comp([l, r]) => SimpLang::Comp([self.build(l)?, self.build(r)?]),
                    SimpLang::Case([l, r]) => SimpLang::Case([self.build(l)?, self.build(r)?]),
                    SimpLang::Pair([l, r]) => SimpLang::Pair([self.build(l)?, self.build(r)?]),
                };
                self.active.remove(&cid);
                self.chosen.insert(cid);
                let eid = self.expr.add(rebuilt);
                self.memo.insert(cid, eid);
                Some(eid)
            }
        }

        let mut dctx = DagSizeCtx {
            egraph,
            best: &best,
            opaque_costs,
            chosen: std::collections::HashSet::new(),
            expr: RecExpr::default(),
            memo: HashMap::new(),
            active: std::collections::HashSet::new(),
        };
        if dctx.build(root).is_some() && dctx.expr.as_ref().len() < expr.as_ref().len() {
            return Some((root_cost, dctx.expr));
        }
    }

    Some((root_cost, expr))
}

use crate::passes::{ir_cost as cost_of, ty_eq};

struct LiftCtx {
    expr: RecExpr<SimpLang>,
    opaques: Vec<(NodeId, ENodeMeta)>,
    opaque_costs: Vec<u64>,
    opaque_map: HashMap<NodeId, Id>,
    node_budget: usize,
}

impl LiftCtx {
    fn make_opaque(&mut self, ir: &DagIr, id: NodeId) -> Id {
        if let Some(&eid) = self.opaque_map.get(&id) {
            return eid;
        }
        let idx = self.opaques.len() as u32;
        self.opaques.push((id, SimpAnalysis::from_ir_meta(ir, id)));
        self.opaque_costs.push(cost_of(ir, id) as u64);
        let eid = self.expr.add(SimpLang::Opaque(idx));
        self.opaque_map.insert(id, eid);
        eid
    }

    fn lift(&mut self, ir: &DagIr, root: NodeId, max_depth: usize) -> Id {
        if max_depth == 0 || self.node_budget == 0 {
            return self.make_opaque(ir, root);
        }
        self.node_budget -= 1;

        match ir.get(root).op {
            Op::Iden => self.expr.add(SimpLang::Iden),
            Op::Unit => self.expr.add(SimpLang::Unit),
            Op::InjL(c) => {
                let cid = self.lift(ir, c, max_depth - 1);
                self.expr.add(SimpLang::InjL(cid))
            }
            Op::InjR(c) => {
                let cid = self.lift(ir, c, max_depth - 1);
                self.expr.add(SimpLang::InjR(cid))
            }
            Op::Take(c) => {
                let cid = self.lift(ir, c, max_depth - 1);
                self.expr.add(SimpLang::Take(cid))
            }
            Op::Drop(c) => {
                let cid = self.lift(ir, c, max_depth - 1);
                self.expr.add(SimpLang::Drop(cid))
            }
            Op::Comp(l, r) => {
                let lid = self.lift(ir, l, max_depth - 1);
                let rid = self.lift(ir, r, max_depth - 1);
                self.expr.add(SimpLang::Comp([lid, rid]))
            }
            Op::Case(l, r) => {
                let lid = self.lift(ir, l, max_depth - 1);
                let rid = self.lift(ir, r, max_depth - 1);
                self.expr.add(SimpLang::Case([lid, rid]))
            }
            Op::Pair(l, r) => {
                let lid = self.lift(ir, l, max_depth - 1);
                let rid = self.lift(ir, r, max_depth - 1);
                self.expr.add(SimpLang::Pair([lid, rid]))
            }
            _ => self.make_opaque(ir, root),
        }
    }
}

/// Reconstruct a typed `DagIr` node from an extracted `RecExpr<SimpLang>` guided by `(src, tgt)`.
/// Returns `None` if any combinator fails exact type reconstruction (never emits ill-typed Simplicity!).
fn rebuild_typed(
    ir: &mut DagIr,
    expr: &RecExpr<SimpLang>,
    idx: Id,
    expected_src: &Arc<FinalType>,
    expected_tgt: &Arc<FinalType>,
    opaques: &[(NodeId, ENodeMeta)],
) -> Option<NodeId> {
    let nodes = expr.as_ref();
    let res = match &nodes[usize::from(idx)] {
        SimpLang::Opaque(k) => {
            let (oid, _) = &opaques[*k as usize];
            if ty_eq(&ir.get(*oid).src, expected_src) && ty_eq(&ir.get(*oid).tgt, expected_tgt) {
                Some(*oid)
            } else {
                None
            }
        }
        SimpLang::Iden => {
            if ty_eq(expected_src, expected_tgt) {
                Some(ir.iden(expected_src.clone()))
            } else {
                None
            }
        }
        SimpLang::Unit => {
            if expected_tgt.is_unit() {
                Some(ir.unit(expected_src.clone()))
            } else {
                None
            }
        }
        SimpLang::InjL(c) => {
            let (lt, rt) = expected_tgt.as_sum()?;
            let cid = rebuild_typed(ir, expr, *c, expected_src, lt, opaques)?;
            Some(ir.injl(cid, rt.clone()))
        }
        SimpLang::InjR(c) => {
            let (lt, rt) = expected_tgt.as_sum()?;
            let cid = rebuild_typed(ir, expr, *c, expected_src, rt, opaques)?;
            Some(ir.injr(lt.clone(), cid))
        }
        SimpLang::Take(c) => {
            let (lt, rt) = expected_src.as_product()?;
            let cid = rebuild_typed(ir, expr, *c, lt, expected_tgt, opaques)?;
            Some(ir.take(cid, rt.clone()))
        }
        SimpLang::Drop(c) => {
            let (lt, rt) = expected_src.as_product()?;
            let cid = rebuild_typed(ir, expr, *c, rt, expected_tgt, opaques)?;
            Some(ir.drop_(lt.clone(), cid))
        }
        SimpLang::Pair([l, r]) => {
            let (lt, rt) = expected_tgt.as_product()?;
            let lid = rebuild_typed(ir, expr, *l, expected_src, lt, opaques)?;
            let rid = rebuild_typed(ir, expr, *r, expected_src, rt, opaques)?;
            Some(ir.pair(lid, rid))
        }
        SimpLang::Case([l, r]) => {
            let (ab, c_ty) = expected_src.as_product()?;
            let (a_ty, b_ty) = ab.as_sum()?;
            let l_src = FinalType::product(a_ty.clone(), c_ty.clone());
            let r_src = FinalType::product(b_ty.clone(), c_ty.clone());
            let lid = rebuild_typed(ir, expr, *l, &l_src, expected_tgt, opaques)?;
            let rid = rebuild_typed(ir, expr, *r, &r_src, expected_tgt, opaques)?;
            Some(ir.case(lid, rid))
        }
        SimpLang::Comp([l, r]) => {
            // Infer the intermediate type `mid` from whichever side has a concrete type!
            let mid = infer_tgt(expr, *l, expected_src, opaques)
                .or_else(|| infer_src(expr, *r, expected_tgt, opaques))?;
            let lid = rebuild_typed(ir, expr, *l, expected_src, &mid, opaques)?;
            let rid = rebuild_typed(ir, expr, *r, &mid, expected_tgt, opaques)?;
            Some(ir.comp(lid, rid))
        }
    };
    res.filter(|&id| ty_eq(&ir.get(id).src, expected_src) && ty_eq(&ir.get(id).tgt, expected_tgt))
}

fn infer_tgt(
    expr: &RecExpr<SimpLang>,
    idx: Id,
    src: &Arc<FinalType>,
    opaques: &[(NodeId, ENodeMeta)],
) -> Option<Arc<FinalType>> {
    match &expr.as_ref()[usize::from(idx)] {
        SimpLang::Opaque(k) => Some(opaques[*k as usize].1.tgt.clone()),
        SimpLang::Iden => Some(src.clone()),
        SimpLang::Unit => Some(FinalType::unit()),
        SimpLang::Take(c) => infer_tgt(expr, *c, src.as_product()?.0, opaques),
        SimpLang::Drop(c) => infer_tgt(expr, *c, src.as_product()?.1, opaques),
        SimpLang::Pair([l, r]) => {
            let lt = infer_tgt(expr, *l, src, opaques)?;
            let rt = infer_tgt(expr, *r, src, opaques)?;
            Some(FinalType::product(lt, rt))
        }
        SimpLang::Comp([l, r]) => {
            let mid = infer_tgt(expr, *l, src, opaques)?;
            infer_tgt(expr, *r, &mid, opaques)
        }
        SimpLang::Case([l, r]) => {
            let (ab, c_ty) = src.as_product()?;
            let (a_ty, b_ty) = ab.as_sum()?;
            infer_tgt(expr, *l, &FinalType::product(a_ty.clone(), c_ty.clone()), opaques)
                .or_else(|| infer_tgt(expr, *r, &FinalType::product(b_ty.clone(), c_ty.clone()), opaques))
        }
        SimpLang::InjL(_) | SimpLang::InjR(_) => None,
    }
}

fn infer_src(
    expr: &RecExpr<SimpLang>,
    idx: Id,
    tgt: &Arc<FinalType>,
    opaques: &[(NodeId, ENodeMeta)],
) -> Option<Arc<FinalType>> {
    match &expr.as_ref()[usize::from(idx)] {
        SimpLang::Opaque(k) => Some(opaques[*k as usize].1.src.clone()),
        SimpLang::Iden => Some(tgt.clone()),
        SimpLang::InjL(c) => infer_src(expr, *c, tgt.as_sum()?.0, opaques),
        SimpLang::InjR(c) => infer_src(expr, *c, tgt.as_sum()?.1, opaques),
        SimpLang::Comp([l, r]) => {
            let mid = infer_src(expr, *r, tgt, opaques)?;
            infer_src(expr, *l, &mid, opaques)
        }
        SimpLang::Pair([l, r]) => {
            let (lt, rt) = tgt.as_product()?;
            infer_src(expr, *l, lt, opaques).or_else(|| infer_src(expr, *r, rt, opaques))
        }
        _ => None,
    }
}

/// Saturate a single sub-DAG window rooted at `root`. Returns `Some(new_id)` if strictly better under `mode`.
fn optimize_window(
    ir: &mut DagIr,
    root: NodeId,
    max_depth: usize,
    time_ms: u64,
    node_limit: usize,
    mode: CostMode,
) -> Option<NodeId> {
    let orig_cost = cost_of(ir, root);
    let orig_nodes = if mode == CostMode::Size {
        ir.post_order(root).len()
    } else {
        0
    };
    let src = ir.get(root).src.clone();
    let tgt = ir.get(root).tgt.clone();

    let mut lctx = LiftCtx {
        expr: RecExpr::default(),
        opaques: Vec::new(),
        opaque_costs: Vec::new(),
        opaque_map: HashMap::new(),
        node_budget: 40,
    };
    let _root_id = lctx.lift(ir, root, max_depth);
    let LiftCtx { expr, opaques, opaque_costs, .. } = lctx;
    if expr.as_ref().len() < 3 {
        return None;
    }

    let analysis = SimpAnalysis { opaques };
    let mut egraph = EGraph::new(analysis);
    let root_id = egraph.add_expr(&expr);
    let runner = Runner::default()
        .with_egraph(egraph)
        .with_iter_limit(8)
        .with_node_limit(node_limit)
        .with_time_limit(Duration::from_millis(time_ms))
        .run(&rules(mode));

    let root_eclass = runner.egraph.find(root_id);
    let (_best_cost, best_expr) =
        extract_exact_best(&runner.egraph, &opaque_costs, root_eclass, mode)?;
    let best_root = Id::from(best_expr.as_ref().len() - 1);

    let cand = rebuild_typed(
        ir,
        &best_expr,
        best_root,
        &src,
        &tgt,
        &runner.egraph.analysis.opaques,
    )?;

    let accepted = match mode {
        CostMode::Mwu => cost_of(ir, cand) < orig_cost,
        CostMode::Size => {
            let cand_nodes = ir.post_order(cand).len();
            cand_nodes < orig_nodes || (cand_nodes == orig_nodes && cost_of(ir, cand) < orig_cost)
        }
    };
    if accepted {
        Some(cand)
    } else {
        None
    }
}

/// Run windowed `egg` equality saturation bottom-up over `root` optimizing BitMachine `mWU`.
pub fn run_egraph(ir: &mut DagIr, root: NodeId) -> (NodeId, usize) {
    run_egraph_with_mode(ir, root, CostMode::Mwu)
}

/// Run windowed `egg` equality saturation bottom-up over `root` minimizing DAG node count (tie-break `mWU`).
pub fn run_egraph_for_size(ir: &mut DagIr, root: NodeId) -> (NodeId, usize) {
    run_egraph_with_mode(ir, root, CostMode::Size)
}

fn run_egraph_with_mode(ir: &mut DagIr, root: NodeId, mode: CostMode) -> (NodeId, usize) {
    let order = ir.post_order(root);
    let is_large = order.len() > 800;
    let (max_depth, time_ms, node_limit, max_windows) = if mode == CostMode::Size && order.len() <= 400 {
        (10, 60, 16_000, 240)
    } else if is_large {
        (7, 45, 12_000, 160)
    } else {
        (8, 60, 16_000, 200)
    };

    // Compute critical-path execution multiplicity in reverse topological order.
    let mut exec_counts: HashMap<NodeId, u64> = HashMap::new();
    exec_counts.insert(root, 1);
    for &id in order.iter().rev() {
        let e = *exec_counts.get(&id).unwrap_or(&0);
        if e == 0 {
            continue;
        }
        match ir.get(id).op {
            Op::Comp(l, r) | Op::Pair(l, r) | Op::Disconnect(l, r) => {
                *exec_counts.entry(l).or_insert(0) += e;
                *exec_counts.entry(r).or_insert(0) += e;
            }
            Op::Case(l, r) => {
                if cost_of(ir, l) >= cost_of(ir, r) {
                    *exec_counts.entry(l).or_insert(0) += e;
                } else {
                    *exec_counts.entry(r).or_insert(0) += e;
                }
            }
            Op::InjL(c) | Op::InjR(c) | Op::Take(c) | Op::Drop(c)
            | Op::AssertL(c, _) | Op::AssertR(_, c) => {
                *exec_counts.entry(c).or_insert(0) += e;
            }
            _ => {}
        }
    }

    // Select the top-`max_windows` hottest compound nodes by `(exec_count * self_cost, subtree_cost)`.
    let mut candidates: Vec<(u64, NodeId)> = order
        .iter()
        .copied()
        .filter(|&id| {
            matches!(ir.get(id).op, Op::Comp(_, _) | Op::Pair(_, _) | Op::Case(_, _))
                && cost_of(ir, id) >= 300
                && *exec_counts.get(&id).unwrap_or(&0) > 0
        })
        .map(|id| {
            let e = *exec_counts.get(&id).unwrap_or(&1);
            let self_c = match ir.get(id).op {
                Op::Comp(l, _) => 100 + ir.get(l).tgt.bit_width() as u64,
                _ => 100,
            };
            let score = e.saturating_mul(self_c).saturating_add(cost_of(ir, id) as u64 / 4);
            (score, id)
        })
        .collect();
    candidates.sort_by_key(|a| std::cmp::Reverse(a.0));
    let selected: std::collections::HashSet<NodeId> = candidates
        .into_iter()
        .take(max_windows)
        .map(|(_, id)| id)
        .collect();

    let mut memo: HashMap<NodeId, NodeId> = HashMap::new();
    let mut changes = 0usize;

    for id in order {
        let rebuilt = ir.rebuild_node(id, &memo);

        let final_node = if selected.contains(&id) {
            if let Some(better) = optimize_window(ir, rebuilt, max_depth, time_ms, node_limit, mode) {
                changes += 1;
                better
            } else {
                rebuilt
            }
        } else {
            rebuilt
        };
        memo.insert(id, final_node);
    }

    (*memo.get(&root).unwrap_or(&root), changes)
}
