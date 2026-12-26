use std::sync::Arc;

use simplicity::bit_machine::BitMachine;
use simplicity::jet::Elements;
use simplicity::node::{Inner, RedeemData, RedeemNode};
use simplicity::types::{Final as FinalType, FinalArrow};
use simplicity::{FailEntropy, Value};
use simplicity_opt::ir::DagIr;
use simplicity_opt::passes::const_fold::ConstFoldMode;
use simplicity_opt::passes::{optimize_ir, OptConfig};

/// Deterministic xorshift64 PRNG so tests are 100% reproducible.
struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.0 = x;
        x
    }
    fn range(&mut self, n: usize) -> usize {
        (self.next() as usize) % n
    }
    fn bool(&mut self) -> bool {
        (self.next() & 1) == 1
    }
}

fn eval_opt(node: &RedeemNode, input: &Value) -> Result<Value, String> {
    let env = simplicityhl::dummy_env::dummy();
    let mut mac = BitMachine::for_program(node).map_err(|e| e.to_string())?;
    mac.input(input).map_err(|e| e.to_string())?;
    mac.exec(node, &env).map_err(|e| e.to_string())
}

fn rand_value(rng: &mut Rng, ty: &FinalType) -> Value {
    if ty.is_unit() {
        Value::unit()
    } else if let Some((l, r)) = ty.as_product() {
        Value::product(rand_value(rng, l), rand_value(rng, r))
    } else if let Some((l, r)) = ty.as_sum() {
        if rng.bool() {
            Value::left(rand_value(rng, l), r.clone())
        } else {
            Value::right(l.clone(), rand_value(rng, r))
        }
    } else {
        unreachable!("unexpected Simplicity type")
    }
}

fn gen_term(rng: &mut Rng, ir: &mut DagIr, src: Arc<FinalType>, tgt: Arc<FinalType>, depth: usize) -> simplicity_opt::ir::NodeId {
    if depth == 0 {
        if tgt.is_unit() {
            return match rng.range(4) {
                0 => ir.unit(src),
                1 => {
                    // May-fail unit guard: `comp (pair false true) (eq_1)`? Simpler: Fail or Unit.
                    ir.fail(src, tgt, FailEntropy::ZERO)
                }
                2 => {
                    let b_ty = FinalType::two_two_n(0).unwrap();
                    let v = Value::u1(rng.range(2) as u8);
                    let w = ir.const_word(src.clone(), v.to_word().unwrap());
                    let j: Elements = "verify".parse().unwrap();
                    let _ = b_ty;
                    let jn = ir.jet(j);
                    ir.comp(w, jn)
                }
                _ => ir.unit(src),
            };
        }
        if src.to_string() == tgt.to_string() && rng.bool() {
            return ir.iden(src);
        }
        if let Some((lt, rt)) = tgt.as_product() {
            let l = gen_term(rng, ir, src.clone(), lt.clone(), 0);
            let r = gen_term(rng, ir, src, rt.clone(), 0);
            return ir.pair(l, r);
        }
        if let Some((lt, rt)) = tgt.as_sum() {
            if rng.bool() {
                let c = gen_term(rng, ir, src, lt.clone(), 0);
                return ir.injl(c, rt.clone());
            } else {
                let c = gen_term(rng, ir, src, rt.clone(), 0);
                return ir.injr(lt.clone(), c);
            }
        }
        return ir.fail(src, tgt, FailEntropy::ZERO);
    }

    match rng.range(9) {
        0 if src.to_string() == tgt.to_string() => ir.iden(src),
        1 if tgt.is_unit() => ir.unit(src),
        2 => {
            if let Some((a, b)) = src.as_product() {
                if rng.bool() {
                    let c = gen_term(rng, ir, a.clone(), tgt, depth - 1);
                    return ir.take(c, b.clone());
                } else {
                    let c = gen_term(rng, ir, b.clone(), tgt, depth - 1);
                    return ir.drop_(a.clone(), c);
                }
            }
            gen_term(rng, ir, src, tgt, depth - 1)
        }
        3 => {
            if let Some((lt, rt)) = tgt.as_product() {
                let l = gen_term(rng, ir, src.clone(), lt.clone(), depth - 1);
                let r = gen_term(rng, ir, src, rt.clone(), depth - 1);
                return ir.pair(l, r);
            }
            gen_term(rng, ir, src, tgt, depth - 1)
        }
        4 => {
            if let Some((lt, rt)) = tgt.as_sum() {
                if rng.bool() {
                    let c = gen_term(rng, ir, src, lt.clone(), depth - 1);
                    return ir.injl(c, rt.clone());
                } else {
                    let c = gen_term(rng, ir, src, rt.clone(), depth - 1);
                    return ir.injr(lt.clone(), c);
                }
            }
            gen_term(rng, ir, src, tgt, depth - 1)
        }
        5 => {
            // Case if src is `(A + B) * C`
            if let Some((ab, c_ty)) = src.as_product() {
                if let Some((a_ty, b_ty)) = ab.as_sum() {
                    let l = gen_term(rng, ir, FinalType::product(a_ty.clone(), c_ty.clone()), tgt.clone(), depth - 1);
                    let r = gen_term(rng, ir, FinalType::product(b_ty.clone(), c_ty.clone()), tgt, depth - 1);
                    return ir.case(l, r);
                }
            }
            gen_term(rng, ir, src, tgt, depth - 1)
        }
        6 => {
            // Comp with random intermediate type
            let u = FinalType::unit();
            let bit = FinalType::two_two_n(0).unwrap();
            let mid_choices = [
                u.clone(),
                bit.clone(),
                FinalType::product(bit.clone(), bit.clone()),
                FinalType::product(bit.clone(), u.clone()),
                src.clone(),
            ];
            let mid = mid_choices[rng.range(mid_choices.len())].clone();
            let l = gen_term(rng, ir, src, mid.clone(), depth - 1);
            let r = gen_term(rng, ir, mid, tgt, depth - 1);
            ir.comp(l, r)
        }
        7 if tgt.is_unit() => {
            // Pure or failing bit verification!
            let b_ty = FinalType::two_two_n(0).unwrap();
            let l = gen_term(rng, ir, src, b_ty, depth - 1);
            let j: Elements = "verify".parse().unwrap();
            let jn = ir.jet(j);
            ir.comp(l, jn)
        }
        _ => gen_term(rng, ir, src, tgt, depth - 1),
    }
}

#[test]
fn differential_fuzz_2500_random_dags() {
    let mut rng = Rng(0xDEADBEEF_CAFEBABE);
    let bit = FinalType::two_two_n(0).unwrap();
    let u = FinalType::unit();
    let types = [
        u.clone(),
        bit.clone(),
        FinalType::product(bit.clone(), bit.clone()),
        FinalType::product(FinalType::product(bit.clone(), bit.clone()), bit.clone()),
        FinalType::product(bit.clone(), FinalType::product(bit.clone(), u.clone())),
    ];

    let cfg = OptConfig::default();

    let mut both_ok = 0usize;
    let mut both_fail = 0usize;

    for case in 0..2500 {
        let src = types[rng.range(types.len())].clone();
        let tgt = types[rng.range(types.len())].clone();
        let mut ir = DagIr::new();
        let root = gen_term(&mut rng, &mut ir, src.clone(), tgt.clone(), 4);
        let orig_redeem = ir.to_redeem(root).expect("orig to_redeem");

        let (opt_root, _changes) = optimize_ir(&mut ir, root, &cfg);
        let opt_redeem = ir.to_redeem(opt_root).expect("opt to_redeem");

        for _trial in 0..3 {
            let inp = rand_value(&mut rng, &src);
            let r_orig = eval_opt(&orig_redeem, &inp);
            let r_opt = eval_opt(&opt_redeem, &inp);
            match (&r_orig, &r_opt) {
                (Ok(v1), Ok(v2)) => {
                    assert_eq!(
                        v1, v2,
                        "VALUE MISMATCH case={case} src={src} tgt={tgt} inp={inp}"
                    );
                    both_ok += 1;
                }
                (Err(_), Err(_)) => {
                    both_fail += 1;
                }
                _ => {
                    panic!(
                        "FAIL/SUCCEED MISMATCH case={case} src={src} tgt={tgt} inp={inp}\n  orig={r_orig:?}\n  opt ={r_opt:?}"
                    );
                }
            }
        }
    }
    assert!(both_ok > 500, "expected plenty of succeeding trials, got {both_ok}");
    assert!(both_fail > 500, "expected plenty of failing trials, got {both_fail}");
    println!("diff_fuzz: 2500 DAGs x 3 inputs: both_ok={both_ok}, both_fail={both_fail}");
}

#[test]
fn never_drops_may_fail_guard_in_pair_take() {
    let u = FinalType::unit();
    let bit = FinalType::two_two_n(0).unwrap();
    let mut ir = DagIr::new();
    let ok_val = ir.const_word(u.clone(), Value::u1(1).to_word().unwrap());
    let fail_guard = ir.fail(u.clone(), u.clone(), FailEntropy::ZERO);
    let p = ir.pair(ok_val, fail_guard);
    let id_b = ir.iden(bit.clone());
    let tk = ir.take(id_b, u.clone());
    let root = ir.comp(p, tk);

    let cfg = OptConfig::default();
    let (opt_root, _) = optimize_ir(&mut ir, root, &cfg);
    let opt = ir.to_redeem(opt_root).expect("to_redeem");
    assert!(eval_opt(&opt, &Value::unit()).is_err(), "optimizer dropped fail guard!");
}

#[test]
fn never_drops_verify_false_in_unit_chain() {
    let u = FinalType::unit();
    let mut ir = DagIr::new();
    let false_bit = ir.const_word(u.clone(), Value::u1(0).to_word().unwrap());
    let verify_jet: Elements = "verify".parse().unwrap();
    let vj = ir.jet(verify_jet);
    let assert_false = ir.comp(false_bit, vj);
    let tail = ir.unit(u.clone());
    let p = ir.pair(assert_false, tail);
    let id_u = ir.iden(u.clone());
    let dr = ir.drop_(u.clone(), id_u);
    let root = ir.comp(p, dr);

    let cfg = OptConfig::default();
    let (opt_root, _) = optimize_ir(&mut ir, root, &cfg);
    let opt = ir.to_redeem(opt_root).expect("to_redeem");
    assert!(eval_opt(&opt, &Value::unit()).is_err(), "optimizer dropped verify(false)!");

    // Sanity check direct RedeemNode::from_parts unused warnings
    let _ = (Inner::<Arc<RedeemNode>, Arc<RedeemNode>, Value>::Unit, FinalArrow { source: u.clone(), target: u });
    let _ = std::marker::PhantomData::<RedeemData>;
    let _ = ConstFoldMode::SubExpr;
}
