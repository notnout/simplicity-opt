//! Hash-consed typed Simplicity combinator DAG IR (`DagIr`).
//!
//! Every node stores:
//! - exact finalized `(src, tgt)` Simplicity types
//! - static `Effects` (`may_fail`, `reads_env`, `has_witness`, `has_hidden`)
//! - exact `NodeBounds` (`cost`, `extra_cells`, `extra_frames`)
//! - structural hash-consing for instant `MaxSharing` DAG construction.
//!
//! Round-trips losslessly with `rust-simplicity::node::RedeemNode`.

use std::collections::HashMap;
use std::sync::Arc;

use simplicity::dag::{DagLike, InternalSharing};
use simplicity::jet::{Elements, Jet};
use simplicity::node::{Inner, RedeemData, RedeemNode};
use simplicity::types::{Final as FinalType, FinalArrow};
use simplicity::{Cmr, FailEntropy, NodeBounds, Tmr, Value, Word};

use crate::effects::{jet_effects, Effects};

#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct NodeId(pub u32);

#[derive(Clone)]
pub enum Op {
    Iden,
    Unit,
    InjL(NodeId),
    InjR(NodeId),
    Take(NodeId),
    Drop(NodeId),
    Comp(NodeId, NodeId),
    Case(NodeId, NodeId),
    AssertL(NodeId, Cmr),
    AssertR(Cmr, NodeId),
    Pair(NodeId, NodeId),
    Disconnect(NodeId, NodeId),
    /// Witness node preserving its unique ID and concrete `Value`.
    Witness { id: u32, value: Value },
    Fail(FailEntropy),
    /// Jet stored by canonical string key for hashing + typed clone.
    Jet(Elements),
    /// Constant word (source must be Unit, target must be `TWO^(2^n)`).
    Word(Word),
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
enum OpKey {
    Iden(usize, usize),
    Unit(usize),
    InjL(NodeId, usize),
    InjR(NodeId, usize),
    Take(NodeId, usize),
    Drop(NodeId, usize),
    Comp(NodeId, NodeId),
    Case(NodeId, NodeId),
    AssertL(NodeId, Cmr, usize),
    AssertR(Cmr, NodeId, usize),
    Pair(NodeId, NodeId),
    Disconnect(NodeId, NodeId),
    Witness(u32, usize),
    Fail(FailEntropy, usize, usize),
    Jet(Elements),
    Word(Vec<bool>, usize),
}

#[derive(Clone)]
pub struct NodeInfo {
    pub op: Op,
    pub src: Arc<FinalType>,
    pub tgt: Arc<FinalType>,
    pub effects: Effects,
    pub bounds: NodeBounds,
}

pub struct DagIr {
    nodes: Vec<NodeInfo>,
    /// TMR-keyed type interning helper for O(1) hash-consing keys.
    type_ids: HashMap<Tmr, usize>,
    intern: HashMap<OpKey, NodeId>,
    next_witness_id: u32,
    pub unit_ty: Arc<FinalType>,
}

impl DagIr {
    pub fn new() -> Self {
        Self {
            nodes: Vec::new(),
            type_ids: HashMap::new(),
            intern: HashMap::new(),
            next_witness_id: 0,
            unit_ty: FinalType::unit(),
        }
    }

    pub fn type_id(&mut self, ty: &Arc<FinalType>) -> usize {
        let next = self.type_ids.len();
        *self.type_ids.entry(ty.tmr()).or_insert(next)
    }

    #[inline]
    pub fn get(&self, id: NodeId) -> &NodeInfo {
        &self.nodes[id.0 as usize]
    }

    #[inline]
    pub fn len(&self) -> usize {
        self.nodes.len()
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.nodes.is_empty()
    }

    fn insert_raw(&mut self, key: OpKey, info: NodeInfo) -> NodeId {
        if let Some(&id) = self.intern.get(&key) {
            return id;
        }
        let id = NodeId(self.nodes.len() as u32);
        self.nodes.push(info);
        self.intern.insert(key, id);
        id
    }

    pub fn iden(&mut self, ty: Arc<FinalType>) -> NodeId {
        let tid = self.type_id(&ty);
        let bounds = NodeBounds::iden(ty.bit_width());
        self.insert_raw(
            OpKey::Iden(tid, tid),
            NodeInfo {
                op: Op::Iden,
                src: ty.clone(),
                tgt: ty,
                effects: Effects::PURE,
                bounds,
            },
        )
    }

    pub fn unit(&mut self, src: Arc<FinalType>) -> NodeId {
        let sid = self.type_id(&src);
        let tgt = self.unit_ty.clone();
        self.insert_raw(
            OpKey::Unit(sid),
            NodeInfo {
                op: Op::Unit,
                src,
                tgt,
                effects: Effects::PURE,
                bounds: NodeBounds::unit(),
            },
        )
    }

    pub fn injl(&mut self, child: NodeId, right_ty: Arc<FinalType>) -> NodeId {
        let c = self.get(child).clone();
        let rtid = self.type_id(&right_ty);
        let tgt = FinalType::sum(c.tgt.clone(), right_ty);
        let bounds = NodeBounds::injl(c.bounds);
        self.insert_raw(
            OpKey::InjL(child, rtid),
            NodeInfo {
                op: Op::InjL(child),
                src: c.src,
                tgt,
                effects: c.effects,
                bounds,
            },
        )
    }

    pub fn injr(&mut self, left_ty: Arc<FinalType>, child: NodeId) -> NodeId {
        let c = self.get(child).clone();
        let ltid = self.type_id(&left_ty);
        let tgt = FinalType::sum(left_ty, c.tgt.clone());
        let bounds = NodeBounds::injr(c.bounds);
        self.insert_raw(
            OpKey::InjR(child, ltid),
            NodeInfo {
                op: Op::InjR(child),
                src: c.src,
                tgt,
                effects: c.effects,
                bounds,
            },
        )
    }

    pub fn take(&mut self, child: NodeId, right_src: Arc<FinalType>) -> NodeId {
        let c = self.get(child).clone();
        let rsid = self.type_id(&right_src);
        let src = FinalType::product(c.src.clone(), right_src);
        let bounds = NodeBounds::take(c.bounds);
        self.insert_raw(
            OpKey::Take(child, rsid),
            NodeInfo {
                op: Op::Take(child),
                src,
                tgt: c.tgt,
                effects: c.effects,
                bounds,
            },
        )
    }

    pub fn drop_(&mut self, left_src: Arc<FinalType>, child: NodeId) -> NodeId {
        let c = self.get(child).clone();
        let lsid = self.type_id(&left_src);
        let src = FinalType::product(left_src, c.src.clone());
        let bounds = NodeBounds::drop(c.bounds);
        self.insert_raw(
            OpKey::Drop(child, lsid),
            NodeInfo {
                op: Op::Drop(child),
                src,
                tgt: c.tgt,
                effects: c.effects,
                bounds,
            },
        )
    }

    pub fn comp(&mut self, l: NodeId, r: NodeId) -> NodeId {
        let li = self.get(l).clone();
        let ri = self.get(r).clone();
        debug_assert_eq!(
            li.tgt.tmr(),
            ri.src.tmr(),
            "comp type mismatch: {} vs {}",
            li.tgt,
            ri.src
        );
        let bounds = NodeBounds::comp(li.bounds, ri.bounds, li.tgt.bit_width());
        self.insert_raw(
            OpKey::Comp(l, r),
            NodeInfo {
                op: Op::Comp(l, r),
                src: li.src,
                tgt: ri.tgt,
                effects: li.effects.union(ri.effects),
                bounds,
            },
        )
    }

    pub fn pair(&mut self, l: NodeId, r: NodeId) -> NodeId {
        let li = self.get(l).clone();
        let ri = self.get(r).clone();
        debug_assert_eq!(
            li.src.tmr(),
            ri.src.tmr(),
            "pair src mismatch: {} vs {}",
            li.src,
            ri.src
        );
        let tgt = FinalType::product(li.tgt.clone(), ri.tgt.clone());
        let bounds = NodeBounds::pair(li.bounds, ri.bounds);
        self.insert_raw(
            OpKey::Pair(l, r),
            NodeInfo {
                op: Op::Pair(l, r),
                src: li.src,
                tgt,
                effects: li.effects.union(ri.effects),
                bounds,
            },
        )
    }

    pub fn case(&mut self, l: NodeId, r: NodeId) -> NodeId {
        let li = self.get(l).clone();
        let ri = self.get(r).clone();
        let (a, c) = li.src.as_product().expect("case left src must be product");
        let (b, _c2) = ri.src.as_product().expect("case right src must be product");
        let src = FinalType::product(FinalType::sum(a.clone(), b.clone()), c.clone());
        let bounds = NodeBounds::case(li.bounds, ri.bounds);
        self.insert_raw(
            OpKey::Case(l, r),
            NodeInfo {
                op: Op::Case(l, r),
                src,
                tgt: li.tgt,
                effects: li.effects.union(ri.effects),
                bounds,
            },
        )
    }

    pub fn assertl(&mut self, l: NodeId, r_ty: Arc<FinalType>, r_cmr: Cmr) -> NodeId {
        let li = self.get(l).clone();
        let (a, c) = li.src.as_product().expect("assertl src must be product");
        let rtid = self.type_id(&r_ty);
        let src = FinalType::product(FinalType::sum(a.clone(), r_ty), c.clone());
        let mut effects = li.effects;
        effects.may_fail = true;
        effects.has_hidden = true;
        let bounds = NodeBounds::assertl(li.bounds);
        self.insert_raw(
            OpKey::AssertL(l, r_cmr, rtid),
            NodeInfo {
                op: Op::AssertL(l, r_cmr),
                src,
                tgt: li.tgt,
                effects,
                bounds,
            },
        )
    }

    pub fn assertr(&mut self, l_ty: Arc<FinalType>, l_cmr: Cmr, r: NodeId) -> NodeId {
        let ri = self.get(r).clone();
        let (b, c) = ri.src.as_product().expect("assertr src must be product");
        let ltid = self.type_id(&l_ty);
        let src = FinalType::product(FinalType::sum(l_ty, b.clone()), c.clone());
        let mut effects = ri.effects;
        effects.may_fail = true;
        effects.has_hidden = true;
        let bounds = NodeBounds::assertr(ri.bounds);
        self.insert_raw(
            OpKey::AssertR(l_cmr, r, ltid),
            NodeInfo {
                op: Op::AssertR(l_cmr, r),
                src,
                tgt: ri.tgt,
                effects,
                bounds,
            },
        )
    }

    pub fn disconnect(&mut self, l: NodeId, r: NodeId) -> NodeId {
        let li = self.get(l).clone();
        let ri = self.get(r).clone();
        let (b, c) = li.tgt.as_product().expect("disconnect left tgt must be product");
        let (_a, _c2) = ri.src.as_product().expect("disconnect right src must be product");
        // In Simplicity: disconnect l r has src = left.src (A - 256? Wait: l: 256*A -> B*C, r: C -> D => disc: A -> B*D)
        let src = li.src.as_product().map(|p| p.1.clone()).unwrap_or_else(|| li.src.clone());
        let tgt = FinalType::product(b.clone(), ri.tgt.clone());
        let mut effects = li.effects.union(ri.effects);
        effects.may_fail = true;
        effects.has_hidden = true;
        let bounds = NodeBounds::disconnect(
            li.bounds,
            ri.bounds,
            b.bit_width(),
            li.src.bit_width(),
            li.tgt.bit_width(),
        );
        let _ = c;
        self.insert_raw(
            OpKey::Disconnect(l, r),
            NodeInfo {
                op: Op::Disconnect(l, r),
                src,
                tgt,
                effects,
                bounds,
            },
        )
    }

    pub fn witness(&mut self, src: Arc<FinalType>, value: Value) -> NodeId {
        let id = self.next_witness_id;
        self.next_witness_id += 1;
        let sid = self.type_id(&src);
        let tgt = Arc::new(value.ty().clone());
        let bounds = NodeBounds::witness(tgt.bit_width());
        self.insert_raw(
            OpKey::Witness(id, sid),
            NodeInfo {
                op: Op::Witness { id, value },
                src,
                tgt,
                effects: Effects::WITNESS,
                bounds,
            },
        )
    }

    pub fn witness_with_id(&mut self, id: u32, src: Arc<FinalType>, value: Value) -> NodeId {
        if id >= self.next_witness_id {
            self.next_witness_id = id + 1;
        }
        let sid = self.type_id(&src);
        let tgt = Arc::new(value.ty().clone());
        let bounds = NodeBounds::witness(tgt.bit_width());
        self.insert_raw(
            OpKey::Witness(id, sid),
            NodeInfo {
                op: Op::Witness { id, value },
                src,
                tgt,
                effects: Effects::WITNESS,
                bounds,
            },
        )
    }

    pub fn fail(&mut self, src: Arc<FinalType>, tgt: Arc<FinalType>, entropy: FailEntropy) -> NodeId {
        let sid = self.type_id(&src);
        let tid = self.type_id(&tgt);
        self.insert_raw(
            OpKey::Fail(entropy, sid, tid),
            NodeInfo {
                op: Op::Fail(entropy),
                src,
                tgt,
                effects: Effects::FAIL,
                bounds: NodeBounds::fail(),
            },
        )
    }

    pub fn jet(&mut self, jet: Elements) -> NodeId {
        let name = jet.to_string();
        let effects = jet_effects(&name);
        let src = jet.source_ty().to_final();
        let tgt = jet.target_ty().to_final();
        let bounds = NodeBounds::jet(&jet);
        self.insert_raw(
            OpKey::Jet(jet),
            NodeInfo {
                op: Op::Jet(jet),
                src,
                tgt,
                effects,
                bounds,
            },
        )
    }

    pub fn word(&mut self, w: Word) -> NodeId {
        let bits: Vec<bool> = w.iter().collect();
        let n = w.n();
        let src = self.unit_ty.clone();
        let tgt = Arc::new(w.as_value().ty().clone());
        let bounds = NodeBounds::const_word(&w);
        self.insert_raw(
            OpKey::Word(bits, n),
            NodeInfo {
                op: Op::Word(w),
                src,
                tgt,
                effects: Effects::PURE,
                bounds,
            },
        )
    }

    /// Helper: `comp unit (word w) : src -> 2^(2^n)`, bare `word w` when `src == Unit`,
    /// or `injl/injr (unit src)` for 1-bit words on non-unit `src` (saves `101 mWU` + 1 node).
    pub fn const_word(&mut self, src: Arc<FinalType>, w: Word) -> NodeId {
        if src.bit_width() == 0 && src.is_unit() {
            return self.word(w);
        }
        if w.n() == 0 {
            let bit = w.iter().next().unwrap_or(false);
            let u = self.unit(src);
            let unit_ty = self.unit_ty.clone();
            return if bit {
                self.injr(unit_ty, u)
            } else {
                self.injl(u, unit_ty)
            };
        }
        let wnode = self.word(w);
        let u = self.unit(src);
        self.comp(u, wnode)
    }

    /// Import a `RedeemNode` DAG into `DagIr`.
    pub fn from_redeem(root: &RedeemNode) -> (Self, NodeId) {
        let mut ir = Self::new();
        let mut map: HashMap<*const RedeemNode, NodeId> = HashMap::new();
        let mut last = None;
        for item in root.post_order_iter::<InternalSharing>() {
            let n = item.node;
            let src = n.arrow().source.clone();
            let tgt = n.arrow().target.clone();
            let id = match n.inner() {
                Inner::Iden => ir.iden(src),
                Inner::Unit => ir.unit(src),
                Inner::InjL(c) => {
                    let cid = map[&(c.as_ref() as *const _)];
                    let (_l, r) = tgt.as_sum().unwrap();
                    ir.injl(cid, r.clone())
                }
                Inner::InjR(c) => {
                    let cid = map[&(c.as_ref() as *const _)];
                    let (l, _r) = tgt.as_sum().unwrap();
                    ir.injr(l.clone(), cid)
                }
                Inner::Take(c) => {
                    let cid = map[&(c.as_ref() as *const _)];
                    let (_l, r) = src.as_product().unwrap();
                    ir.take(cid, r.clone())
                }
                Inner::Drop(c) => {
                    let cid = map[&(c.as_ref() as *const _)];
                    let (l, _r) = src.as_product().unwrap();
                    ir.drop_(l.clone(), cid)
                }
                Inner::Comp(l, r) => {
                    let lid = map[&(l.as_ref() as *const _)];
                    let rid = map[&(r.as_ref() as *const _)];
                    ir.comp(lid, rid)
                }
                Inner::Pair(l, r) => {
                    let lid = map[&(l.as_ref() as *const _)];
                    let rid = map[&(r.as_ref() as *const _)];
                    ir.pair(lid, rid)
                }
                Inner::Case(l, r) => {
                    let lid = map[&(l.as_ref() as *const _)];
                    let rid = map[&(r.as_ref() as *const _)];
                    ir.case(lid, rid)
                }
                Inner::AssertL(l, rcmr) => {
                    let lid = map[&(l.as_ref() as *const _)];
                    let (ab, _c) = src.as_product().unwrap();
                    let (_a, b) = ab.as_sum().unwrap();
                    ir.assertl(lid, b.clone(), *rcmr)
                }
                Inner::AssertR(lcmr, r) => {
                    let rid = map[&(r.as_ref() as *const _)];
                    let (ab, _c) = src.as_product().unwrap();
                    let (a, _b) = ab.as_sum().unwrap();
                    ir.assertr(a.clone(), *lcmr, rid)
                }
                Inner::Disconnect(l, r) => {
                    let lid = map[&(l.as_ref() as *const _)];
                    let rid = map[&(r.as_ref() as *const _)];
                    ir.disconnect(lid, rid)
                }
                Inner::Witness(v) => ir.witness(src, v.shallow_clone()),
                Inner::Fail(e) => ir.fail(src, tgt, *e),
                Inner::Jet(j) => {
                    let ej: Elements = j
                        .to_string()
                        .parse()
                        .unwrap_or_else(|_| panic!("unknown Elements jet: {j}"));
                    ir.jet(ej)
                }
                Inner::Word(w) => ir.word(w.shallow_clone()),
            };
            map.insert(n as *const _, id);
            last = Some(id);
        }
        (ir, last.expect("non-empty RedeemNode"))
    }

    /// Reconstruct a finalized `RedeemNode` from `root` using bottom-up DAG memoization
    /// with maximal sharing via `Ihr` deduplication for witness-free subtrees.
    pub fn to_redeem(&self, root: NodeId) -> Result<Arc<RedeemNode>, String> {
        use simplicity::Ihr;
        let mut cache: HashMap<NodeId, Arc<RedeemNode>> = HashMap::new();
        let mut ihr_dedup: HashMap<Ihr, Arc<RedeemNode>> = HashMap::new();
        let order = self.post_order(root);
        for id in order {
            let info = self.get(id);
            let arrow = FinalArrow {
                source: info.src.clone(),
                target: info.tgt.clone(),
            };
            let data_inner: Inner<&Arc<RedeemData>, &Arc<RedeemData>, Value> = match &info.op {
                Op::Iden => Inner::Iden,
                Op::Unit => Inner::Unit,
                Op::InjL(c) => Inner::InjL(cache[c].cached_data()),
                Op::InjR(c) => Inner::InjR(cache[c].cached_data()),
                Op::Take(c) => Inner::Take(cache[c].cached_data()),
                Op::Drop(c) => Inner::Drop(cache[c].cached_data()),
                Op::Comp(l, r) => Inner::Comp(cache[l].cached_data(), cache[r].cached_data()),
                Op::Pair(l, r) => Inner::Pair(cache[l].cached_data(), cache[r].cached_data()),
                Op::Case(l, r) => Inner::Case(cache[l].cached_data(), cache[r].cached_data()),
                Op::AssertL(l, cmr) => Inner::AssertL(cache[l].cached_data(), *cmr),
                Op::AssertR(cmr, r) => Inner::AssertR(*cmr, cache[r].cached_data()),
                Op::Disconnect(l, r) => {
                    Inner::Disconnect(cache[l].cached_data(), cache[r].cached_data())
                }
                Op::Witness { value, .. } => Inner::Witness(value.shallow_clone()),
                Op::Fail(e) => Inner::Fail(*e),
                Op::Jet(j) => Inner::Jet(Box::new(*j)),
                Op::Word(w) => Inner::Word(w.shallow_clone()),
            };
            let data = Arc::new(RedeemData::new(arrow, data_inner));
            let node_inner: Inner<Arc<RedeemNode>, Arc<RedeemNode>, Value> = match &info.op {
                Op::Iden => Inner::Iden,
                Op::Unit => Inner::Unit,
                Op::InjL(c) => Inner::InjL(cache[c].clone()),
                Op::InjR(c) => Inner::InjR(cache[c].clone()),
                Op::Take(c) => Inner::Take(cache[c].clone()),
                Op::Drop(c) => Inner::Drop(cache[c].clone()),
                Op::Comp(l, r) => Inner::Comp(cache[l].clone(), cache[r].clone()),
                Op::Pair(l, r) => Inner::Pair(cache[l].clone(), cache[r].clone()),
                Op::Case(l, r) => Inner::Case(cache[l].clone(), cache[r].clone()),
                Op::AssertL(l, cmr) => Inner::AssertL(cache[l].clone(), *cmr),
                Op::AssertR(cmr, r) => Inner::AssertR(*cmr, cache[r].clone()),
                Op::Disconnect(l, r) => Inner::Disconnect(cache[l].clone(), cache[r].clone()),
                Op::Witness { value, .. } => Inner::Witness(value.shallow_clone()),
                Op::Fail(e) => Inner::Fail(*e),
                Op::Jet(j) => Inner::Jet(Box::new(*j)),
                Op::Word(w) => Inner::Word(w.shallow_clone()),
            };
            let redeem = Arc::new(RedeemNode::from_parts(node_inner, data));
            if info.effects.has_witness {
                // Skip IHR dedup on witness-bearing subtrees so concrete test witness values
                // never alter DAG sharing structure or merge distinct witness IDs.
                cache.insert(id, redeem);
            } else {
                let ihr = redeem.ihr();
                if let Some(existing) = ihr_dedup.get(&ihr) {
                    cache.insert(id, existing.clone());
                } else {
                    ihr_dedup.insert(ihr, redeem.clone());
                    cache.insert(id, redeem);
                }
            }
        }
        Ok(cache.remove(&root).unwrap())
    }

    /// Iterative post-order traversal reachable from `root` (stack-safe even for huge DAGs).
    pub fn post_order(&self, root: NodeId) -> Vec<NodeId> {
        let mut visited = vec![false; self.nodes.len()];
        let mut stack: Vec<(NodeId, bool)> = vec![(root, false)];
        let mut out = Vec::new();
        while let Some((id, expanded)) = stack.pop() {
            if expanded {
                out.push(id);
                continue;
            }
            if visited[id.0 as usize] {
                continue;
            }
            visited[id.0 as usize] = true;
            stack.push((id, true));
            match &self.nodes[id.0 as usize].op {
                Op::Iden | Op::Unit | Op::Witness { .. } | Op::Fail(_) | Op::Jet(_) | Op::Word(_) => {}
                Op::InjL(c) | Op::InjR(c) | Op::Take(c) | Op::Drop(c)
                | Op::AssertL(c, _) | Op::AssertR(_, c) => {
                    if !visited[c.0 as usize] {
                        stack.push((*c, false));
                    }
                }
                Op::Comp(l, r) | Op::Pair(l, r) | Op::Case(l, r) | Op::Disconnect(l, r) => {
                    if !visited[r.0 as usize] {
                        stack.push((*r, false));
                    }
                    if !visited[l.0 as usize] {
                        stack.push((*l, false));
                    }
                }
            }
        }
        out
    }

    /// Rebuild `id` by mapping each direct child `NodeId` through `map_child`.
    /// Returns `id` unchanged for leaf combinators (`Iden`, `Unit`, `Witness`, `Fail`, `Jet`, `Word`).
    pub fn rebuild_with(&mut self, id: NodeId, mut map_child: impl FnMut(NodeId) -> NodeId) -> NodeId {
        let info = self.get(id).clone();
        match info.op {
            Op::Comp(l, r) => {
                let l = map_child(l);
                let r = map_child(r);
                self.comp(l, r)
            }
            Op::Pair(l, r) => {
                let l = map_child(l);
                let r = map_child(r);
                self.pair(l, r)
            }
            Op::Case(l, r) => {
                let l = map_child(l);
                let r = map_child(r);
                self.case(l, r)
            }
            Op::Disconnect(l, r) => {
                let l = map_child(l);
                let r = map_child(r);
                self.disconnect(l, r)
            }
            Op::InjL(c) => {
                let c = map_child(c);
                let (_, rt) = info.tgt.as_sum().unwrap();
                self.injl(c, rt.clone())
            }
            Op::InjR(c) => {
                let c = map_child(c);
                let (lt, _) = info.tgt.as_sum().unwrap();
                self.injr(lt.clone(), c)
            }
            Op::Take(c) => {
                let c = map_child(c);
                let (_, rt) = info.src.as_product().unwrap();
                self.take(c, rt.clone())
            }
            Op::Drop(c) => {
                let c = map_child(c);
                let (lt, _) = info.src.as_product().unwrap();
                self.drop_(lt.clone(), c)
            }
            Op::AssertL(l, cmr) => {
                let l = map_child(l);
                let (ab, _) = info.src.as_product().unwrap();
                let (_, b) = ab.as_sum().unwrap();
                self.assertl(l, b.clone(), cmr)
            }
            Op::AssertR(cmr, r) => {
                let r = map_child(r);
                let (ab, _) = info.src.as_product().unwrap();
                let (a, _) = ab.as_sum().unwrap();
                self.assertr(a.clone(), cmr, r)
            }
            _ => id,
        }
    }

    /// Rebuild `id` using a child-remapping `memo` table (unmapped children stay unchanged).
    #[inline]
    pub fn rebuild_node(&mut self, id: NodeId, memo: &HashMap<NodeId, NodeId>) -> NodeId {
        self.rebuild_with(id, |c| *memo.get(&c).unwrap_or(&c))
    }

    /// Check if `id` is a `Unit`-valued constant, `comp unit (word w)`, or 1-bit `injl/injr unit`.
    pub fn is_const_word(&self, id: NodeId) -> Option<Word> {
        let info = self.get(id);
        match &info.op {
            Op::Word(w) => Some(w.shallow_clone()),
            Op::Comp(l, r) => match (&self.get(*l).op, &self.get(*r).op) {
                (Op::Unit, Op::Word(w)) => Some(w.shallow_clone()),
                _ => None,
            },
            Op::InjL(c) if matches!(self.get(*c).op, Op::Unit) && info.tgt.bit_width() == 1 => {
                if let Some((lt, rt)) = info.tgt.as_sum() {
                    if lt.is_unit() && rt.is_unit() {
                        return Value::u1(0).to_word();
                    }
                }
                None
            }
            Op::InjR(c) if matches!(self.get(*c).op, Op::Unit) && info.tgt.bit_width() == 1 => {
                if let Some((lt, rt)) = info.tgt.as_sum() {
                    if lt.is_unit() && rt.is_unit() {
                        return Value::u1(1).to_word();
                    }
                }
                None
            }
            _ => None,
        }
    }

    /// True if `id` is a pure structural selector made only of `Iden`/`Take`/`Drop`.
    pub fn is_selector(&self, id: NodeId) -> bool {
        let mut cur = id;
        loop {
            match self.get(cur).op {
                Op::Iden => return true,
                Op::Take(c) | Op::Drop(c) => cur = c,
                _ => return false,
            }
        }
    }

    /// True if `id` has zero `may_fail`, zero `reads_env`, zero `has_witness`, zero `has_hidden`,
    /// and is composed only of `Iden`, `Unit`, `Take`, `Drop`, `Pair`.
    pub fn is_pure_wiring(&self, id: NodeId) -> bool {
        let mut stack = vec![id];
        let mut seen = HashMap::new();
        while let Some(cur) = stack.pop() {
            if seen.insert(cur, ()).is_some() {
                continue;
            }
            match &self.get(cur).op {
                Op::Iden | Op::Unit => {}
                Op::Take(c) | Op::Drop(c) => stack.push(*c),
                Op::Pair(l, r) => {
                    stack.push(*l);
                    stack.push(*r);
                }
                _ => return false,
            }
        }
        true
    }
}

impl Default for DagIr {
    fn default() -> Self {
        Self::new()
    }
}


