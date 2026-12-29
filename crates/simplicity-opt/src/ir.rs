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
use simplicity::node::{CommitData, CommitNode, Inner, NoDisconnect, NoWitness, RedeemData, RedeemNode};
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
    /// Witness node preserving its unique ID, optional source name (for SOF / `CommitNode`),
    /// and optional concrete `Value` (absent on witness-free `CommitNode` DAGs).
    Witness {
        id: u32,
        name: Option<String>,
        value: Option<Value>,
    },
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
        let tgt = Arc::new(value.ty().clone());
        self.witness_named(src, tgt, None, Some(value))
    }

    pub fn witness_named(
        &mut self,
        src: Arc<FinalType>,
        tgt: Arc<FinalType>,
        name: Option<String>,
        value: Option<Value>,
    ) -> NodeId {
        let id = self.next_witness_id;
        self.next_witness_id += 1;
        self.witness_with_id_named(id, src, tgt, name, value)
    }

    pub fn witness_with_id(&mut self, id: u32, src: Arc<FinalType>, value: Value) -> NodeId {
        let tgt = Arc::new(value.ty().clone());
        self.witness_with_id_named(id, src, tgt, None, Some(value))
    }

    pub fn witness_with_id_named(
        &mut self,
        id: u32,
        src: Arc<FinalType>,
        tgt: Arc<FinalType>,
        name: Option<String>,
        value: Option<Value>,
    ) -> NodeId {
        if id >= self.next_witness_id {
            self.next_witness_id = id + 1;
        }
        let sid = self.type_id(&src);
        let bounds = NodeBounds::witness(tgt.bit_width());
        self.insert_raw(
            OpKey::Witness(id, sid),
            NodeInfo {
                op: Op::Witness { id, name, value },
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

    /// Import a witness-free `CommitNode` DAG into `DagIr`, attaching optional witness names
    /// in `NoSharing` post order (matching SOF's `witnesses` list).
    pub fn from_commit_named(
        root: &CommitNode,
        witness_names: &[String],
    ) -> Result<(Self, NodeId), String> {
        let mut has_wit: HashMap<*const CommitNode, bool> = HashMap::new();
        let mut wit_count = 0usize;
        for item in root.post_order_iter::<InternalSharing>() {
            let n = item.node;
            let hw = match n.inner() {
                Inner::Witness(_) => true,
                Inner::InjL(c)
                | Inner::InjR(c)
                | Inner::Take(c)
                | Inner::Drop(c)
                | Inner::AssertL(c, _)
                | Inner::AssertR(_, c) => has_wit[&(c.as_ref() as *const _)],
                Inner::Comp(l, r) | Inner::Pair(l, r) | Inner::Case(l, r) => {
                    has_wit[&(l.as_ref() as *const _)] || has_wit[&(r.as_ref() as *const _)]
                }
                Inner::Disconnect(l, _) => has_wit[&(l.as_ref() as *const _)],
                Inner::Iden | Inner::Unit | Inner::Fail(_) | Inner::Jet(_) | Inner::Word(_) => {
                    false
                }
            };
            has_wit.insert(n as *const _, hw);
        }

        // Count NoSharing witness occurrences to validate length before assigning names.
        let mut stack_cnt: Vec<&CommitNode> = vec![root];
        while let Some(n) = stack_cnt.pop() {
            if !has_wit[&(n as *const _)] {
                continue;
            }
            match n.inner() {
                Inner::Witness(_) => wit_count += 1,
                Inner::InjL(c)
                | Inner::InjR(c)
                | Inner::Take(c)
                | Inner::Drop(c)
                | Inner::AssertL(c, _)
                | Inner::AssertR(_, c) => stack_cnt.push(c.as_ref()),
                Inner::Comp(l, r) | Inner::Pair(l, r) | Inner::Case(l, r) => {
                    stack_cnt.push(r.as_ref());
                    stack_cnt.push(l.as_ref());
                }
                Inner::Disconnect(_, _) => {
                    return Err("Disconnect is not supported in CommitNode import".into());
                }
                _ => {}
            }
        }
        if !witness_names.is_empty() && wit_count != witness_names.len() {
            return Err(format!(
                "witness count mismatch: CommitNode has {wit_count} witness occurrences, got {} names",
                witness_names.len()
            ));
        }

        let mut ir = Self::new();
        let mut pure_memo: HashMap<*const CommitNode, NodeId> = HashMap::new();
        let mut wit_cursor = 0usize;

        enum Frame<'a> {
            Enter(&'a CommitNode),
            Exit(&'a CommitNode),
        }
        let mut stack: Vec<Frame<'_>> = vec![Frame::Enter(root)];
        let mut val_stack: Vec<NodeId> = Vec::new();

        while let Some(frame) = stack.pop() {
            match frame {
                Frame::Enter(n) => {
                    let ptr = n as *const CommitNode;
                    let hw = has_wit[&ptr];
                    if !hw {
                        if let Some(&id) = pure_memo.get(&ptr) {
                            val_stack.push(id);
                            continue;
                        }
                    }
                    stack.push(Frame::Exit(n));
                    match n.inner() {
                        Inner::InjL(c)
                        | Inner::InjR(c)
                        | Inner::Take(c)
                        | Inner::Drop(c)
                        | Inner::AssertL(c, _)
                        | Inner::AssertR(_, c) => stack.push(Frame::Enter(c.as_ref())),
                        Inner::Comp(l, r) | Inner::Pair(l, r) | Inner::Case(l, r) => {
                            stack.push(Frame::Enter(r.as_ref()));
                            stack.push(Frame::Enter(l.as_ref()));
                        }
                        Inner::Disconnect(l, _) => {
                            stack.push(Frame::Enter(l.as_ref()));
                        }
                        Inner::Iden
                        | Inner::Unit
                        | Inner::Witness(_)
                        | Inner::Fail(_)
                        | Inner::Jet(_)
                        | Inner::Word(_) => {}
                    }
                }
                Frame::Exit(n) => {
                    let ptr = n as *const CommitNode;
                    let src = n.arrow().source.clone();
                    let tgt = n.arrow().target.clone();
                    let id = match n.inner() {
                        Inner::Iden => ir.iden(src),
                        Inner::Unit => ir.unit(src),
                        Inner::InjL(_) => {
                            let cid = val_stack.pop().unwrap();
                            let (_l, r) = tgt.as_sum().unwrap();
                            ir.injl(cid, r.clone())
                        }
                        Inner::InjR(_) => {
                            let cid = val_stack.pop().unwrap();
                            let (l, _r) = tgt.as_sum().unwrap();
                            ir.injr(l.clone(), cid)
                        }
                        Inner::Take(_) => {
                            let cid = val_stack.pop().unwrap();
                            let (_l, r) = src.as_product().unwrap();
                            ir.take(cid, r.clone())
                        }
                        Inner::Drop(_) => {
                            let cid = val_stack.pop().unwrap();
                            let (l, _r) = src.as_product().unwrap();
                            ir.drop_(l.clone(), cid)
                        }
                        Inner::Comp(_, _) => {
                            let rid = val_stack.pop().unwrap();
                            let lid = val_stack.pop().unwrap();
                            ir.comp(lid, rid)
                        }
                        Inner::Pair(_, _) => {
                            let rid = val_stack.pop().unwrap();
                            let lid = val_stack.pop().unwrap();
                            ir.pair(lid, rid)
                        }
                        Inner::Case(_, _) => {
                            let rid = val_stack.pop().unwrap();
                            let lid = val_stack.pop().unwrap();
                            ir.case(lid, rid)
                        }
                        Inner::AssertL(_, rcmr) => {
                            let lid = val_stack.pop().unwrap();
                            let (ab, _c) = src.as_product().unwrap();
                            let (_a, b) = ab.as_sum().unwrap();
                            ir.assertl(lid, b.clone(), *rcmr)
                        }
                        Inner::AssertR(lcmr, _) => {
                            let rid = val_stack.pop().unwrap();
                            let (ab, _c) = src.as_product().unwrap();
                            let (a, _b) = ab.as_sum().unwrap();
                            ir.assertr(a.clone(), *lcmr, rid)
                        }
                        Inner::Disconnect(_, _) => {
                            return Err("Disconnect is not supported in CommitNode import".into());
                        }
                        Inner::Witness(_) => {
                            let name = if witness_names.is_empty() {
                                None
                            } else {
                                let nm = witness_names[wit_cursor].clone();
                                wit_cursor += 1;
                                Some(nm)
                            };
                            ir.witness_named(src, tgt, name, None)
                        }
                        Inner::Fail(e) => ir.fail(src, tgt, *e),
                        Inner::Jet(j) => {
                            let ej: Elements = j
                                .to_string()
                                .parse()
                                .map_err(|_| format!("unsupported non-Elements jet: {j}"))?;
                            ir.jet(ej)
                        }
                        Inner::Word(w) => ir.word(w.shallow_clone()),
                    };
                    if !has_wit[&ptr] {
                        pure_memo.insert(ptr, id);
                    }
                    val_stack.push(id);
                }
            }
        }
        debug_assert_eq!(val_stack.len(), 1);
        Ok((ir, val_stack.pop().unwrap()))
    }

    /// Reconstruct a finalized witness-free `CommitNode` from `root` using bottom-up DAG
    /// memoization with `Ihr` deduplication for witness-free subtrees.
    pub fn to_commit(&self, root: NodeId) -> Result<Arc<CommitNode>, String> {
        use simplicity::Ihr;
        let mut cache: HashMap<NodeId, Arc<CommitNode>> = HashMap::new();
        let mut ihr_dedup: HashMap<Ihr, Arc<CommitNode>> = HashMap::new();
        let order = self.post_order(root);
        for id in order {
            let info = self.get(id);
            let arrow = FinalArrow {
                source: info.src.clone(),
                target: info.tgt.clone(),
            };
            let data_inner: Inner<&Arc<CommitData>, &NoDisconnect, &NoWitness> = match &info.op {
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
                Op::Disconnect(_, _) => {
                    return Err("cannot export Disconnect node to CommitNode".into());
                }
                Op::Witness { .. } => Inner::Witness(&NoWitness),
                Op::Fail(e) => Inner::Fail(*e),
                Op::Jet(j) => Inner::Jet(Box::new(*j)),
                Op::Word(w) => Inner::Word(w.shallow_clone()),
            };
            let data = Arc::new(CommitData::from_final(arrow, data_inner));
            let node_inner: Inner<Arc<CommitNode>, NoDisconnect, NoWitness> = match &info.op {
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
                Op::Disconnect(_, _) => {
                    return Err("cannot export Disconnect node to CommitNode".into());
                }
                Op::Witness { .. } => Inner::Witness(NoWitness),
                Op::Fail(e) => Inner::Fail(*e),
                Op::Jet(j) => Inner::Jet(Box::new(*j)),
                Op::Word(w) => Inner::Word(w.shallow_clone()),
            };
            let commit = Arc::new(CommitNode::from_parts(node_inner, data));
            if info.effects.has_witness {
                cache.insert(id, commit);
            } else if let Some(ihr) = commit.ihr() {
                if let Some(existing) = ihr_dedup.get(&ihr) {
                    cache.insert(id, existing.clone());
                } else {
                    ihr_dedup.insert(ihr, commit.clone());
                    cache.insert(id, commit);
                }
            } else {
                cache.insert(id, commit);
            }
        }
        Ok(cache.remove(&root).unwrap())
    }

    /// Return `(name, target_type)` for every witness occurrence reachable from `root`
    /// in `NoSharing` post order (matching `CommitNode::post_order_iter::<NoSharing>()`).
    pub fn witnesses_no_sharing(&self, root: NodeId) -> Vec<(Option<String>, Arc<FinalType>)> {
        let mut out = Vec::new();
        let mut stack: Vec<NodeId> = vec![root];
        while let Some(id) = stack.pop() {
            let info = self.get(id);
            if !info.effects.has_witness {
                continue;
            }
            match &info.op {
                Op::Witness { name, .. } => out.push((name.clone(), info.tgt.clone())),
                Op::InjL(c)
                | Op::InjR(c)
                | Op::Take(c)
                | Op::Drop(c)
                | Op::AssertL(c, _)
                | Op::AssertR(_, c) => stack.push(*c),
                Op::Comp(l, r) | Op::Pair(l, r) | Op::Case(l, r) | Op::Disconnect(l, r) => {
                    stack.push(*r);
                    stack.push(*l);
                }
                _ => {}
            }
        }
        out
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
            let wit_val = match &info.op {
                Op::Witness { value, .. } => Some(
                    value
                        .as_ref()
                        .ok_or_else(|| {
                            "cannot build RedeemNode from witness-free DagIr without witness values"
                                .to_string()
                        })?
                        .shallow_clone(),
                ),
                _ => None,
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
                Op::Witness { .. } => Inner::Witness(wit_val.as_ref().unwrap().shallow_clone()),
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
                Op::Witness { .. } => Inner::Witness(wit_val.unwrap()),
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

/// Prefix used for temporary witness placeholders rewritten from `param::NAME`
/// when compiling parameterized SimplicityHL files into `f : P -> 1`.
pub const SOF_PARAM_PREFIX: &str = "__SOF_PARAM_";

/// Build the right-nested product type `p_0 * (p_1 * (... * p_{n-1}))`, or `Unit` if empty.
pub fn right_nested_product(tys: &[Arc<FinalType>]) -> Arc<FinalType> {
    match tys.split_last() {
        None => FinalType::unit(),
        Some((last, rest)) => rest
            .iter()
            .rev()
            .fold(last.clone(), |acc, t| FinalType::product(t.clone(), acc)),
    }
}

fn build_param_proj(ir: &mut DagIr, tys: &[Arc<FinalType>], idx: usize) -> NodeId {
    if tys.len() == 1 {
        debug_assert_eq!(idx, 0);
        return ir.iden(tys[0].clone());
    }
    let head = tys[0].clone();
    let tail = &tys[1..];
    if idx == 0 {
        let id = ir.iden(head);
        let rt = right_nested_product(tail);
        ir.take(id, rt)
    } else {
        let inner = build_param_proj(ir, tail, idx - 1);
        ir.drop_(head, inner)
    }
}

fn swap_ctx_for_case(
    ir: &mut DagIr,
    p_ty: &Arc<FinalType>,
    ab_ty: &Arc<FinalType>,
    c_ty: &Arc<FinalType>,
) -> NodeId {
    // P * ((A + B) * C) -> (A + B) * (P * C)
    let id_p = ir.iden(p_ty.clone());
    let abc_ty = FinalType::product(ab_ty.clone(), c_ty.clone());
    let p_sel = ir.take(id_p, abc_ty);

    let id_ab = ir.iden(ab_ty.clone());
    let ab_inner = ir.take(id_ab, c_ty.clone());
    let ab_sel = ir.drop_(p_ty.clone(), ab_inner);

    let id_c = ir.iden(c_ty.clone());
    let c_inner = ir.drop_(ab_ty.clone(), id_c);
    let c_sel = ir.drop_(p_ty.clone(), c_inner);

    let pc = ir.pair(p_sel, c_sel);
    ir.pair(ab_sel, pc)
}

fn swap_arm_ctx(
    ir: &mut DagIr,
    x_ty: &Arc<FinalType>,
    p_ty: &Arc<FinalType>,
    c_ty: &Arc<FinalType>,
) -> NodeId {
    // X * (P * C) -> P * (X * C)
    let id_p = ir.iden(p_ty.clone());
    let p_inner = ir.take(id_p, c_ty.clone());
    let p_sel = ir.drop_(x_ty.clone(), p_inner);

    let id_x = ir.iden(x_ty.clone());
    let pc_ty = FinalType::product(p_ty.clone(), c_ty.clone());
    let x_sel = ir.take(id_x, pc_ty);

    let id_c = ir.iden(c_ty.clone());
    let c_inner = ir.drop_(p_ty.clone(), id_c);
    let c_sel = ir.drop_(x_ty.clone(), c_inner);

    let xc = ir.pair(x_sel, c_sel);
    ir.pair(p_sel, xc)
}

/// Lift a `1 -> 1` DAG containing `__SOF_PARAM_<NAME>` placeholder witnesses into
/// an SOF body `f : P -> 1`, where `P` is the right-nested product of `param_types`.
pub fn lift_params_to_input(
    ir: &mut DagIr,
    root: NodeId,
    param_names: &[String],
    param_types: &[Arc<FinalType>],
) -> Result<NodeId, String> {
    if param_names.len() != param_types.len() {
        return Err("param_names and param_types length mismatch".into());
    }
    if param_names.is_empty() {
        for (wname, _) in ir.witnesses_no_sharing(root) {
            if wname.as_deref().is_some_and(|s| s.starts_with(SOF_PARAM_PREFIX)) {
                return Err(format!("unexpected param placeholder witness {wname:?}"));
            }
        }
        return Ok(root);
    }
    if !ir.get(root).src.is_unit() || !ir.get(root).tgt.is_unit() {
        return Err("lift_params_to_input expects a 1 -> 1 root program".into());
    }

    let p_ty = right_nested_product(param_types);
    let mut param_proj: HashMap<String, NodeId> = HashMap::new();
    for (i, name) in param_names.iter().enumerate() {
        param_proj.insert(name.clone(), build_param_proj(ir, param_types, i));
    }

    let order = ir.post_order(root);
    let mut has_param: HashMap<NodeId, bool> = HashMap::with_capacity(order.len());
    for &id in &order {
        let hp = match &ir.get(id).op {
            Op::Witness { name: Some(nm), .. } => nm.starts_with(SOF_PARAM_PREFIX),
            Op::InjL(c)
            | Op::InjR(c)
            | Op::Take(c)
            | Op::Drop(c)
            | Op::AssertL(c, _)
            | Op::AssertR(_, c) => has_param[c],
            Op::Comp(l, r) | Op::Pair(l, r) | Op::Case(l, r) | Op::Disconnect(l, r) => {
                has_param[l] || has_param[r]
            }
            _ => false,
        };
        has_param.insert(id, hp);
    }

    if !has_param[&root] {
        let u = ir.unit(p_ty);
        return Ok(ir.comp(u, root));
    }

    fn lift(
        ir: &mut DagIr,
        id: NodeId,
        p_ty: &Arc<FinalType>,
        param_proj: &HashMap<String, NodeId>,
        has_param: &HashMap<NodeId, bool>,
        memo: &mut HashMap<NodeId, NodeId>,
    ) -> Result<NodeId, String> {
        if let Some(&cached) = memo.get(&id) {
            return Ok(cached);
        }
        if !has_param[&id] {
            let out = ir.drop_(p_ty.clone(), id);
            memo.insert(id, out);
            return Ok(out);
        }
        let info = ir.get(id).clone();
        let out = match info.op {
            Op::Witness {
                id: wid,
                name,
                value,
            } => {
                if let Some(raw_tag) = name
                    .as_deref()
                    .and_then(|s| s.strip_prefix(SOF_PARAM_PREFIX))
                {
                    let pname = raw_tag
                        .split_once('_')
                        .map(|(_, n)| n)
                        .unwrap_or(raw_tag);
                    let proj = *param_proj
                        .get(pname)
                        .ok_or_else(|| format!("unknown parameter placeholder `{pname}`"))?;
                    let expected_ty = ir.get(proj).tgt.clone();
                    if expected_ty != info.tgt {
                        return Err(format!(
                            "parameter `{pname}` type mismatch: expected {expected_ty}, got {}",
                            info.tgt
                        ));
                    }
                    ir.take(proj, info.src)
                } else {
                    let new_src = FinalType::product(p_ty.clone(), info.src);
                    ir.witness_with_id_named(wid, new_src, info.tgt, name, value)
                }
            }
            Op::Take(c) => {
                let (l_ty, r_ty) = info.src.as_product().unwrap();
                let id_p = ir.iden(p_ty.clone());
                let p_sel = ir.take(id_p, info.src.clone());
                let id_l = ir.iden(l_ty.clone());
                let l_inner = ir.take(id_l, r_ty.clone());
                let l_sel = ir.drop_(p_ty.clone(), l_inner);
                let route = ir.pair(p_sel, l_sel);
                let lc = lift(ir, c, p_ty, param_proj, has_param, memo)?;
                ir.comp(route, lc)
            }
            Op::Drop(c) => {
                let (l_ty, r_ty) = info.src.as_product().unwrap();
                let id_p = ir.iden(p_ty.clone());
                let p_sel = ir.take(id_p, info.src.clone());
                let id_r = ir.iden(r_ty.clone());
                let r_inner = ir.drop_(l_ty.clone(), id_r);
                let r_sel = ir.drop_(p_ty.clone(), r_inner);
                let route = ir.pair(p_sel, r_sel);
                let lc = lift(ir, c, p_ty, param_proj, has_param, memo)?;
                ir.comp(route, lc)
            }
            Op::InjL(c) => {
                let (_, rt) = info.tgt.as_sum().unwrap();
                let lc = lift(ir, c, p_ty, param_proj, has_param, memo)?;
                ir.injl(lc, rt.clone())
            }
            Op::InjR(c) => {
                let (lt, _) = info.tgt.as_sum().unwrap();
                let lc = lift(ir, c, p_ty, param_proj, has_param, memo)?;
                ir.injr(lt.clone(), lc)
            }
            Op::Pair(l, r) => {
                let ll = lift(ir, l, p_ty, param_proj, has_param, memo)?;
                let lr = lift(ir, r, p_ty, param_proj, has_param, memo)?;
                ir.pair(ll, lr)
            }
            Op::Comp(l, r) => {
                let ll = lift(ir, l, p_ty, param_proj, has_param, memo)?;
                if !has_param[&r] {
                    ir.comp(ll, r)
                } else {
                    let id_p = ir.iden(p_ty.clone());
                    let p_sel = ir.take(id_p, info.src);
                    let pl = ir.pair(p_sel, ll);
                    let lr = lift(ir, r, p_ty, param_proj, has_param, memo)?;
                    ir.comp(pl, lr)
                }
            }
            Op::Case(l, r) => {
                let (ab_ty, c_ty) = info.src.as_product().unwrap();
                let (a_ty, b_ty) = ab_ty.as_sum().unwrap();
                let swap_in = swap_ctx_for_case(ir, p_ty, ab_ty, c_ty);
                let swap_l = swap_arm_ctx(ir, a_ty, p_ty, c_ty);
                let ll = lift(ir, l, p_ty, param_proj, has_param, memo)?;
                let arm_l = ir.comp(swap_l, ll);
                let swap_r = swap_arm_ctx(ir, b_ty, p_ty, c_ty);
                let lr = lift(ir, r, p_ty, param_proj, has_param, memo)?;
                let arm_r = ir.comp(swap_r, lr);
                let cas = ir.case(arm_l, arm_r);
                ir.comp(swap_in, cas)
            }
            Op::AssertL(l, rcmr) => {
                let (ab_ty, c_ty) = info.src.as_product().unwrap();
                let (a_ty, b_ty) = ab_ty.as_sum().unwrap();
                let swap_in = swap_ctx_for_case(ir, p_ty, ab_ty, c_ty);
                let swap_l = swap_arm_ctx(ir, a_ty, p_ty, c_ty);
                let ll = lift(ir, l, p_ty, param_proj, has_param, memo)?;
                let arm_l = ir.comp(swap_l, ll);
                let al = ir.assertl(arm_l, b_ty.clone(), rcmr);
                ir.comp(swap_in, al)
            }
            Op::AssertR(lcmr, r) => {
                let (ab_ty, c_ty) = info.src.as_product().unwrap();
                let (a_ty, b_ty) = ab_ty.as_sum().unwrap();
                let swap_in = swap_ctx_for_case(ir, p_ty, ab_ty, c_ty);
                let swap_r = swap_arm_ctx(ir, b_ty, p_ty, c_ty);
                let lr = lift(ir, r, p_ty, param_proj, has_param, memo)?;
                let arm_r = ir.comp(swap_r, lr);
                let ar = ir.assertr(a_ty.clone(), lcmr, arm_r);
                ir.comp(swap_in, ar)
            }
            Op::Disconnect(_, _) => {
                return Err("cannot lift param placeholders across Disconnect".into());
            }
            _ => unreachable!("non-param node handled above"),
        };
        memo.insert(id, out);
        Ok(out)
    }

    let mut memo = HashMap::new();
    let lifted = lift(ir, root, &p_ty, &param_proj, &has_param, &mut memo)?;
    let p_id = ir.iden(p_ty.clone());
    let p_u = ir.unit(p_ty.clone());
    let init = ir.pair(p_id, p_u);
    let out = ir.comp(init, lifted);

    if ir.get(out).src != p_ty || !ir.get(out).tgt.is_unit() {
        return Err(format!(
            "lift_params_to_input produced wrong root type: {} -> {}",
            ir.get(out).src,
            ir.get(out).tgt
        ));
    }
    for (wname, _) in ir.witnesses_no_sharing(out) {
        if wname.as_deref().is_some_and(|s| s.starts_with(SOF_PARAM_PREFIX)) {
            return Err(format!("uneliminated param placeholder witness {wname:?}"));
        }
    }
    Ok(out)
}

impl Default for DagIr {
    fn default() -> Self {
        Self::new()
    }
}


