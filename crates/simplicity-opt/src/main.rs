use std::fs;
use std::path::PathBuf;
use std::time::Instant;

use base64::engine::general_purpose::STANDARD as B64;
use base64::Engine as _;
use clap::{Parser, Subcommand};
use rayon::prelude::*;
use serde::{Deserialize, Serialize};

use simplicity_opt::corpus::{build_cache, compile_simf_file, load_corpus, EnvSpec};
use simplicity_opt::cost::{
    format_metrics_brief, measure_redeem, profile_program, ProgramMetrics,
};
use simplicity_opt::ir::DagIr;
use simplicity_opt::passes::const_fold::ConstFoldMode;
use simplicity_opt::passes::{optimize_ir, OptConfig};
use simplicity_opt::sof::{
    compile_simf_to_sof, link_sof_const, optimize_sof, parse_values_json, satisfy_sof, SofObject,
};
use simplicity_opt::verify::{verify_program_full, verify_tamper_rejected};

#[derive(Parser)]
#[command(name = "simp-opt", about = "Simplicity / SimplicityHL combinator superoptimizer")]
struct Cli {
    #[arg(long, default_value = ".")]
    root: PathBuf,

    #[command(subcommand)]
    cmd: Cmd,
}

#[derive(Subcommand)]
enum Cmd {
    /// Compile and cache the benchmark corpus under .cache/corpus/
    BuildCache {
        #[arg(long)]
        force: bool,
        #[arg(long)]
        include_big: bool,
    },
    /// Measure baseline metrics and verify all cached benchmarks through Rust + C consensus
    Baseline {
        #[arg(long)]
        only: Option<String>,
        #[arg(long)]
        save: Option<PathBuf>,
        #[arg(long)]
        tamper: bool,
    },
    /// Optimize corpus programs, verify against Rust + C consensus CHECK_ALL, and print scoreboard
    Opt {
        #[arg(long)]
        only: Option<String>,
        #[arg(long)]
        full_const_fold: bool,
        #[arg(long)]
        tamper: bool,
        #[arg(long)]
        save: Option<PathBuf>,
        #[arg(long)]
        no_env_narrow: bool,
        #[arg(long)]
        no_algebraic: bool,
        #[arg(long)]
        no_const_fold: bool,
        #[arg(long)]
        no_egraph: bool,
        #[arg(long)]
        no_loop_opt: bool,
        #[arg(long)]
        profile_after: bool,
    },
    /// Compile, optimize (unpruned), and verify a standalone SimplicityHL (.simf) file
    OptFile {
        /// Path to the .simf source file
        file: PathBuf,
        /// Optional .args JSON file
        #[arg(long)]
        args: Option<PathBuf>,
        /// Optional .wit JSON file
        #[arg(long)]
        wit: Option<PathBuf>,
        /// Enable unstable SimplicityHL features
        #[arg(long)]
        unstable: bool,
        /// Optional output path for base64-encoded optimized unpruned program bytes
        #[arg(long)]
        out: Option<PathBuf>,
        /// Run witness bit-flip tamper rejection checks
        #[arg(long)]
        tamper: bool,
    },
    /// Compile a SimplicityHL (.simf) file to a Simplicity Object Format (SOF) JSON file
    EmitSof {
        /// Path to the .simf source file
        file: PathBuf,
        /// Optional output path for the SOF JSON object (defaults to stdout)
        #[arg(short, long)]
        out: Option<PathBuf>,
        /// Enable unstable SimplicityHL features
        #[arg(long)]
        unstable: bool,
        /// Emit the unoptimized SOF object
        #[arg(long)]
        no_opt: bool,
    },
    /// Optimize an existing Simplicity Object Format (SOF) JSON object (f : P -> 1)
    OptSof {
        /// Path to the input SOF JSON file
        input: PathBuf,
        /// Optional output path for the optimized SOF JSON object (defaults to stdout)
        #[arg(short, long)]
        out: Option<PathBuf>,
    },
    /// Link an SOF JSON object via `const` strategy and optionally verify with witnesses
    LinkSof {
        /// Path to the SOF JSON file
        file: PathBuf,
        /// Optional .args JSON file with parameter values
        #[arg(long)]
        args: Option<PathBuf>,
        /// Optional .wit JSON file with witness values (runs C CHECK_ALL verification)
        #[arg(long)]
        wit: Option<PathBuf>,
        /// Run witness bit-flip tamper rejection checks
        #[arg(long)]
        tamper: bool,
        /// Optional Elements lock_time block height for env-dependent verification
        #[arg(long)]
        lock_time_blocks: Option<u32>,
        /// Optional Elements lock_time timestamp (seconds) for env-dependent verification
        #[arg(long)]
        lock_time_seconds: Option<u32>,
    },
    /// Emit machine-checked Lean 4 rewrite certificates (`GeneratedCert.lean`)
    EmitLean {
        #[arg(long, default_value = "lean/SimplicityOpt/GeneratedCert.lean")]
        out: PathBuf,
    },
    /// Print per-combinator cost breakdown and top 15 hottest DAG nodes
    Profile {
        #[arg(long)]
        only: Option<String>,
        #[arg(long)]
        opt: bool,
    },
}

#[derive(Clone, Debug, Serialize, Deserialize)]
struct BaselineRow {
    name: String,
    category: String,
    metrics: ProgramMetrics,
    c_consensus_ok: bool,
    tamper_rejected: usize,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
struct OptRow {
    name: String,
    category: String,
    opt_unpruned_cmr: String,
    base: ProgramMetrics,
    opt: ProgramMetrics,
    changes: usize,
    c_ok: bool,
    tamper_base: usize,
    tamper_opt: usize,
}

fn main() {
    let cli = Cli::parse();
    match cli.cmd {
        Cmd::BuildCache { force, include_big } => {
            let t0 = Instant::now();
            let (ok, skipped) = build_cache(&cli.root, force, include_big);
            println!(
                "[build-cache] cached={} skipped={} in {:.2}s",
                ok.len(),
                skipped.len(),
                t0.elapsed().as_secs_f64()
            );
            for (name, err) in &skipped {
                let first = err.lines().next().unwrap_or(err);
                println!("  [skip] {name}: {first}");
            }
        }
        Cmd::Baseline { only, save, tamper } => {
            let t0 = Instant::now();
            let items = load_corpus(&cli.root, only.as_deref()).expect("load_corpus");
            let mut rows: Vec<Result<BaselineRow, (String, String)>> = items
                .par_iter()
                .map(|item| {
                    let env = item.env_spec.to_elements_env();
                    let (vr, pruned) = verify_program_full(&item.unpruned, &env)
                        .map_err(|e| (item.name.clone(), e))?;
                    let (metrics, _) = measure_redeem(&item.unpruned, &env)
                        .map_err(|e| (item.name.clone(), e))?;
                    let tr = if tamper {
                        verify_tamper_rejected(&pruned, &env)
                            .map_err(|e| (item.name.clone(), e))?
                    } else {
                        0
                    };
                    Ok(BaselineRow {
                        name: item.name.clone(),
                        category: item.category.clone(),
                        metrics,
                        c_consensus_ok: vr.c_consensus_ok,
                        tamper_rejected: tr,
                    })
                })
                .collect();
            rows.sort_by(|a, b| {
                let na = a.as_ref().map(|r| r.name.as_str()).unwrap_or_else(|(n, _)| n.as_str());
                let nb = b.as_ref().map(|r| r.name.as_str()).unwrap_or_else(|(n, _)| n.as_str());
                na.cmp(nb)
            });

            let mut ok_rows = Vec::new();
            let mut fail_count = 0usize;
            for r in rows {
                match r {
                    Ok(row) => {
                        println!(
                            "  [OK] {:22} | {}",
                            row.name,
                            format_metrics_brief(&row.metrics)
                        );
                        ok_rows.push(row);
                    }
                    Err((name, err)) => {
                        fail_count += 1;
                        println!("  [FAIL] {:20} | {}", name, err.lines().next().unwrap_or(&err));
                    }
                }
            }
            println!(
                "[baseline] ok={} fail={} in {:.3}s",
                ok_rows.len(),
                fail_count,
                t0.elapsed().as_secs_f64()
            );
            if let Some(save_path) = save {
                if let Some(parent) = save_path.parent() {
                    fs::create_dir_all(parent).ok();
                }
                fs::write(&save_path, serde_json::to_string_pretty(&ok_rows).unwrap() + "\n")
                    .expect("write baseline json");
                println!("[saved] {}", save_path.display());
            }
            if fail_count > 0 {
                std::process::exit(1);
            }
        }
        Cmd::Opt {
            only,
            full_const_fold,
            tamper,
            save,
            no_env_narrow,
            no_algebraic,
            no_const_fold,
            no_egraph,
            no_loop_opt,
            profile_after,
        } => {
            let t0 = Instant::now();
            let cfg = OptConfig {
                enable_env_narrow: !no_env_narrow,
                enable_algebraic: !no_algebraic,
                enable_wiring_inline: true,
                enable_jet_opt: true,
                enable_const_prop: true,
                enable_frame_opt: true,
                enable_egraph: !no_egraph,
                enable_loop_opt: !no_loop_opt,
                enable_const_fold: !no_const_fold,
                const_fold_mode: if full_const_fold {
                    ConstFoldMode::Full
                } else {
                    ConstFoldMode::SubExpr
                },
                max_iters: 16,
            };
            let items = load_corpus(&cli.root, only.as_deref()).expect("load_corpus");
            let mut rows: Vec<Result<OptRow, (String, String)>> = items
                .par_iter()
                .map(|item| {
                    let env = item.env_spec.to_elements_env();
                    let (base_m, base_pruned) = measure_redeem(&item.unpruned, &env)
                        .map_err(|e| (item.name.clone(), format!("base measure: {e}")))?;

                    // Compile-time optimization runs on the unpruned DAG so all spending paths
                    // remain committed under a single CMR; pruning happens only at spend time.
                    let (mut ir, root) = DagIr::from_redeem(&item.unpruned);
                    let (opt_root, changes) = optimize_ir(&mut ir, root, &cfg);
                    let opt_unpruned = ir
                        .to_redeem(opt_root)
                        .map_err(|e| (item.name.clone(), format!("to_redeem: {e}")))?;
                    let opt_unpruned_cmr = opt_unpruned.cmr().to_string();

                    let (vr, opt_pruned) = verify_program_full(&opt_unpruned, &env)
                        .map_err(|e| (item.name.clone(), format!("verify opt: {e}")))?;
                    let (opt_m, _) = measure_redeem(&opt_unpruned, &env)
                        .map_err(|e| (item.name.clone(), format!("opt measure: {e}")))?;

                    let (tb, to) = if tamper {
                        let tb = verify_tamper_rejected(&base_pruned, &env)
                            .map_err(|e| (item.name.clone(), e))?;
                        let to = verify_tamper_rejected(&opt_pruned, &env)
                            .map_err(|e| (item.name.clone(), e))?;
                        (tb, to)
                    } else {
                        (0, 0)
                    };

                    if profile_after {
                        if let Ok(rep) = profile_program(&format!("{} (OPT)", item.name), &opt_unpruned, &env) {
                            let b = &rep.metrics.breakdown;
                            let tot = rep.metrics.cost_mwu.max(1) as f64;
                            println!(
                                "  [PROF {}] Comp={:.1}% Iden={:.1}% Pair={:.1}% TakeDrop={:.1}% Case={:.1}% InjUW={:.1}% Wit={:.1}% Jet={:.1}%",
                                item.name,
                                100.0 * b.comp_mwu as f64 / tot,
                                100.0 * b.iden_mwu as f64 / tot,
                                100.0 * b.pair_mwu as f64 / tot,
                                100.0 * b.take_drop_mwu as f64 / tot,
                                100.0 * b.case_assert_mwu as f64 / tot,
                                100.0 * b.inj_unit_word_mwu as f64 / tot,
                                100.0 * b.witness_mwu as f64 / tot,
                                100.0 * b.jet_mwu as f64 / tot,
                            );
                        }
                    }

                    Ok(OptRow {
                        name: item.name.clone(),
                        category: item.category.clone(),
                        opt_unpruned_cmr,
                        base: base_m,
                        opt: opt_m,
                        changes,
                        c_ok: vr.c_consensus_ok,
                        tamper_base: tb,
                        tamper_opt: to,
                    })
                })
                .collect();

            rows.sort_by(|a, b| {
                let na = a.as_ref().map(|r| r.name.as_str()).unwrap_or_else(|(n, _)| n.as_str());
                let nb = b.as_ref().map(|r| r.name.as_str()).unwrap_or_else(|(n, _)| n.as_str());
                na.cmp(nb)
            });

            println!(
                "{:22} | {:>24} | {:>15} | {:>15} | {:>8} | {:>4}",
                "Benchmark", "mWU (base -> opt, Δ%)", "progB (b->o)", "txWU (b->o)", "cellsΔ", "C-OK"
            );
            println!("{}", "-".repeat(102));

            let mut ok_rows = Vec::new();
            let mut fail_count = 0usize;
            for r in rows {
                match r {
                    Ok(row) => {
                        let dm = pct_delta(row.base.cost_mwu as f64, row.opt.cost_mwu as f64);
                        let cells_d = pct_delta(row.base.total_cells as f64, row.opt.total_cells as f64);
                        println!(
                            "{:22} | {:>9} -> {:>9} {:>+5.1}% | {:>5} -> {:>5}B | {:>6} -> {:>6} | {:>+6.1}% | {}",
                            row.name,
                            row.base.cost_mwu,
                            row.opt.cost_mwu,
                            dm,
                            row.base.prog_bytes,
                            row.opt.prog_bytes,
                            row.base.tx_weight_wu,
                            row.opt.tx_weight_wu,
                            cells_d,
                            if row.c_ok { "PASS" } else { "FAIL" }
                        );
                        ok_rows.push(row);
                    }
                    Err((name, err)) => {
                        fail_count += 1;
                        println!("{:22} | FAIL: {}", name, err.lines().next().unwrap_or(&err));
                    }
                }
            }
            if let (Some(sf), Some(sl)) = (
                ok_rows.iter().find(|r| r.name == "shrincs_stateful"),
                ok_rows.iter().find(|r| r.name == "shrincs_stateless"),
            ) {
                if sf.opt_unpruned_cmr != sl.opt_unpruned_cmr {
                    eprintln!(
                        "[FAIL] shrincs unpruned CMR mismatch: stateful={} stateless={}",
                        sf.opt_unpruned_cmr, sl.opt_unpruned_cmr
                    );
                    fail_count += 1;
                } else {
                    println!("[cmr] shrincs shared unpruned CMR: {}", sf.opt_unpruned_cmr);
                }
            }
            println!(
                "[opt] ok={} fail={} in {:.3}s",
                ok_rows.len(),
                fail_count,
                t0.elapsed().as_secs_f64()
            );
            if let Some(save_path) = save {
                if let Some(parent) = save_path.parent() {
                    fs::create_dir_all(parent).ok();
                }
                fs::write(&save_path, serde_json::to_string_pretty(&ok_rows).unwrap() + "\n")
                    .expect("write opt json");
                println!("[saved] {}", save_path.display());
            }
            if fail_count > 0 {
                std::process::exit(1);
            }
        }
        Cmd::OptFile {
            file,
            args,
            wit,
            unstable,
            out,
            tamper,
        } => {
            let t0 = Instant::now();
            let cfg = OptConfig::default();
            let unpruned = match compile_simf_file(&file, args.as_deref(), wit.as_deref(), unstable)
            {
                Ok(p) => p,
                Err(e) => {
                    eprintln!("[opt-file] error: {e}");
                    std::process::exit(1);
                }
            };
            let env = EnvSpec::default().to_elements_env();
            let (base_m, base_pruned) = match measure_redeem(&unpruned, &env) {
                Ok(v) => v,
                Err(e) => {
                    eprintln!("[opt-file] base measure/prune failed: {e}");
                    std::process::exit(1);
                }
            };
            let (mut ir, root) = DagIr::from_redeem(&unpruned);
            let (opt_root, changes) = optimize_ir(&mut ir, root, &cfg);
            let opt_unpruned = match ir.to_redeem(opt_root) {
                Ok(p) => p,
                Err(e) => {
                    eprintln!("[opt-file] to_redeem failed: {e}");
                    std::process::exit(1);
                }
            };
            let (vr, opt_pruned) = match verify_program_full(&opt_unpruned, &env) {
                Ok(v) => v,
                Err(e) => {
                    eprintln!("[opt-file] verify failed: {e}");
                    std::process::exit(1);
                }
            };
            let (opt_m, _) = match measure_redeem(&opt_unpruned, &env) {
                Ok(v) => v,
                Err(e) => {
                    eprintln!("[opt-file] opt measure failed: {e}");
                    std::process::exit(1);
                }
            };

            println!("File: {}", file.display());
            println!("  Base unpruned CMR : {}", unpruned.cmr());
            println!("  Opt  unpruned CMR : {}", opt_unpruned.cmr());
            println!("  Rewrite steps     : {changes}");
            println!(
                "  Unpruned prog B   : {} -> {} ({:+.1}%)",
                base_m.unpruned_prog_bytes,
                opt_m.unpruned_prog_bytes,
                pct_delta(
                    base_m.unpruned_prog_bytes as f64,
                    opt_m.unpruned_prog_bytes as f64
                )
            );
            println!(
                "  Pruned prog B     : {} -> {} ({:+.1}%)",
                base_m.prog_bytes,
                opt_m.prog_bytes,
                pct_delta(base_m.prog_bytes as f64, opt_m.prog_bytes as f64)
            );
            println!(
                "  Witness B         : {} -> {}",
                base_m.wit_bytes, opt_m.wit_bytes
            );
            println!(
                "  BitMachine mWU    : {} -> {} ({:+.1}%)",
                base_m.cost_mwu,
                opt_m.cost_mwu,
                pct_delta(base_m.cost_mwu as f64, opt_m.cost_mwu as f64)
            );
            println!(
                "  Annex padding B   : {} -> {}",
                base_m.annex_padding_bytes, opt_m.annex_padding_bytes
            );
            println!(
                "  Liquid tx WU      : {} -> {} ({:+.1}%)",
                base_m.tx_weight_wu,
                opt_m.tx_weight_wu,
                pct_delta(base_m.tx_weight_wu as f64, opt_m.tx_weight_wu as f64)
            );
            println!(
                "  C CHECK_ALL       : {}",
                if vr.c_consensus_ok { "PASS" } else { "FAIL" }
            );
            if tamper {
                let tb = verify_tamper_rejected(&base_pruned, &env).unwrap_or_else(|e| {
                    eprintln!("[opt-file] base tamper check error: {e}");
                    std::process::exit(1);
                });
                let to = verify_tamper_rejected(&opt_pruned, &env).unwrap_or_else(|e| {
                    eprintln!("[opt-file] opt tamper check error: {e}");
                    std::process::exit(1);
                });
                println!("  Tamper rejected   : {tb} -> {to}");
            }
            if let Some(out_path) = out {
                let (prog_bytes, _) = opt_unpruned.to_vec_with_witness();
                if let Some(parent) = out_path.parent() {
                    if !parent.as_os_str().is_empty() {
                        fs::create_dir_all(parent).ok();
                    }
                }
                fs::write(&out_path, B64.encode(&prog_bytes) + "\n")
                    .expect("write optimized program");
                println!("  Wrote             : {}", out_path.display());
            }
            println!("[opt-file] done in {:.3}s", t0.elapsed().as_secs_f64());
        }
        Cmd::EmitSof {
            file,
            out,
            unstable,
            no_opt,
        } => {
            let t0 = Instant::now();
            let cfg = OptConfig::default();
            let (sof, base_bytes, changes) =
                compile_simf_to_sof(&file, unstable, !no_opt, &cfg).unwrap_or_else(|e| {
                    eprintln!("[emit-sof] error: {e}");
                    std::process::exit(1);
                });
            let json = sof.to_json_pretty().unwrap_or_else(|e| {
                eprintln!("[emit-sof] serialize error: {e}");
                std::process::exit(1);
            });
            let opt_bytes = sof.body_bytes().map(|b| b.len()).unwrap_or(0);
            let pnames: Vec<&str> = sof.params.iter().map(|p| p.name.as_str()).collect();
            let wnames: Vec<&str> = sof.witnesses.iter().map(|w| w.name.as_str()).collect();
            if let Some(out_path) = out {
                if let Some(parent) = out_path.parent() {
                    if !parent.as_os_str().is_empty() {
                        fs::create_dir_all(parent).ok();
                    }
                }
                fs::write(&out_path, json).expect("write SOF JSON");
                println!("File: {}", file.display());
                println!("  body_cmr  : {}", sof.body_cmr);
                println!("  body B    : {base_bytes} -> {opt_bytes} ({changes} rewrite steps)");
                println!("  params    : {pnames:?}");
                println!("  witnesses : {wnames:?}");
                println!("  wrote     : {} ({:.3}s)", out_path.display(), t0.elapsed().as_secs_f64());
            } else {
                eprintln!(
                    "[emit-sof] body_cmr={} body={}B->{}B steps={} params={pnames:?} witnesses={wnames:?} ({:.3}s)",
                    sof.body_cmr,
                    base_bytes,
                    opt_bytes,
                    changes,
                    t0.elapsed().as_secs_f64()
                );
                print!("{json}");
            }
        }
        Cmd::OptSof { input, out } => {
            let t0 = Instant::now();
            let raw = fs::read_to_string(&input).unwrap_or_else(|e| {
                eprintln!("[opt-sof] read {}: {e}", input.display());
                std::process::exit(1);
            });
            let sof = SofObject::from_json(&raw).unwrap_or_else(|e| {
                eprintln!("[opt-sof] invalid SOF: {e}");
                std::process::exit(1);
            });
            let base_bytes = sof.body_bytes().map(|b| b.len()).unwrap_or(0);
            let (opt_sof, changes) = optimize_sof(&sof, &OptConfig::default()).unwrap_or_else(|e| {
                eprintln!("[opt-sof] optimize error: {e}");
                std::process::exit(1);
            });
            let opt_bytes = opt_sof.body_bytes().map(|b| b.len()).unwrap_or(0);
            let json = opt_sof.to_json_pretty().unwrap_or_else(|e| {
                eprintln!("[opt-sof] serialize error: {e}");
                std::process::exit(1);
            });
            if let Some(out_path) = out {
                if let Some(parent) = out_path.parent() {
                    if !parent.as_os_str().is_empty() {
                        fs::create_dir_all(parent).ok();
                    }
                }
                fs::write(&out_path, json).expect("write optimized SOF JSON");
                println!("Input: {}", input.display());
                println!("  base body_cmr : {}", sof.body_cmr);
                println!("  opt  body_cmr : {}", opt_sof.body_cmr);
                println!("  body B        : {base_bytes} -> {opt_bytes} ({changes} rewrite steps)");
                println!("  wrote         : {} ({:.3}s)", out_path.display(), t0.elapsed().as_secs_f64());
            } else {
                eprintln!(
                    "[opt-sof] {} -> {} body={}B->{}B steps={} ({:.3}s)",
                    sof.body_cmr,
                    opt_sof.body_cmr,
                    base_bytes,
                    opt_bytes,
                    changes,
                    t0.elapsed().as_secs_f64()
                );
                print!("{json}");
            }
        }
        Cmd::LinkSof {
            file,
            args,
            wit,
            tamper,
            lock_time_blocks,
            lock_time_seconds,
        } => {
            let t0 = Instant::now();
            let raw = fs::read_to_string(&file).unwrap_or_else(|e| {
                eprintln!("[link-sof] read {}: {e}", file.display());
                std::process::exit(1);
            });
            let sof = SofObject::from_json(&raw).unwrap_or_else(|e| {
                eprintln!("[link-sof] invalid SOF: {e}");
                std::process::exit(1);
            });
            let param_vals = if let Some(ap) = args {
                let s = fs::read_to_string(&ap).unwrap_or_else(|e| {
                    eprintln!("[link-sof] read args {}: {e}", ap.display());
                    std::process::exit(1);
                });
                parse_values_json(&s, &sof.params).unwrap_or_else(|e| {
                    eprintln!("[link-sof] parse args error: {e}");
                    std::process::exit(1);
                })
            } else {
                std::collections::BTreeMap::new()
            };
            let linked = link_sof_const(&sof, &param_vals).unwrap_or_else(|e| {
                eprintln!("[link-sof] link error: {e}");
                std::process::exit(1);
            });
            println!("SOF: {}", file.display());
            println!("  body_cmr   : {}", sof.body_cmr);
            println!("  linked CMR : {}", linked.cmr());

            if wit.is_some() || sof.witnesses.is_empty() {
                let wit_vals = if let Some(wp) = wit {
                    let s = fs::read_to_string(&wp).unwrap_or_else(|e| {
                        eprintln!("[link-sof] read wit {}: {e}", wp.display());
                        std::process::exit(1);
                    });
                    parse_values_json(&s, &sof.witnesses).unwrap_or_else(|e| {
                        eprintln!("[link-sof] parse wit error: {e}");
                        std::process::exit(1);
                    })
                } else {
                    std::collections::BTreeMap::new()
                };
                let redeem = satisfy_sof(&sof, &linked, &wit_vals).unwrap_or_else(|e| {
                    eprintln!("[link-sof] satisfy error: {e}");
                    std::process::exit(1);
                });
                let env_spec = EnvSpec {
                    lock_time_blocks,
                    lock_time_seconds,
                    ..EnvSpec::default()
                };
                let env = env_spec.to_elements_env();
                let (vr, pruned) = verify_program_full(&redeem, &env).unwrap_or_else(|e| {
                    eprintln!("[link-sof] verify error: {e}");
                    std::process::exit(1);
                });
                let (m, _) = measure_redeem(&redeem, &env).unwrap_or_else(|e| {
                    eprintln!("[link-sof] measure error: {e}");
                    std::process::exit(1);
                });
                println!("  pruned B   : {}", m.prog_bytes);
                println!("  witness B  : {}", m.wit_bytes);
                println!("  mWU        : {}", m.cost_mwu);
                println!("  annex pad  : {} B", m.annex_padding_bytes);
                println!("  Liquid WU  : {}", m.tx_weight_wu);
                println!("  C CHECK_ALL: {}", if vr.c_consensus_ok { "PASS" } else { "FAIL" });
                if tamper {
                    let tr = verify_tamper_rejected(&pruned, &env).unwrap_or_else(|e| {
                        eprintln!("[link-sof] tamper error: {e}");
                        std::process::exit(1);
                    });
                    println!("  tamper rej : {tr}");
                }
            }
            println!("[link-sof] done in {:.3}s", t0.elapsed().as_secs_f64());
        }
        Cmd::EmitLean { out } => {
            let full_out = if out.is_absolute() { out } else { cli.root.join(out) };
            simplicity_opt::cert::emit_lean_certs(&cli.root, &full_out).expect("emit_lean_certs");
            println!("[emit-lean] wrote {}", full_out.display());
        }
        Cmd::Profile { only, opt } => {
            let cfg = OptConfig::default();
            let items = load_corpus(&cli.root, only.as_deref()).expect("load_corpus");
            for item in &items {
                let env = item.env_spec.to_elements_env();
                let target = if opt {
                    let (mut ir, root) = DagIr::from_redeem(&item.unpruned);
                    let (opt_root, _) = optimize_ir(&mut ir, root, &cfg);
                    ir.to_redeem(opt_root).expect("to_redeem")
                } else {
                    item.unpruned.clone()
                };
                match profile_program(&item.name, &target, &env) {
                    Ok(rep) => {
                        let m = &rep.metrics;
                        let b = &m.breakdown;
                        println!("=== {} ({}) ===", rep.name, item.source_note);
                        println!("  {}", format_metrics_brief(m));
                        let tot = m.cost_mwu.max(1) as f64;
                        println!(
                            "  Breakdown: Comp={:.1}% (w={:.1}%, n={}) | Iden={:.1}% (w={:.1}%, n={}) | Pair={:.1}% | TakeDrop={:.1}% | CaseAssert={:.1}% | InjUnitWord={:.1}% | Wit={:.1}% | Jet={:.1}%",
                            100.0 * b.comp_mwu as f64 / tot,
                            100.0 * b.comp_width_mwu as f64 / tot,
                            b.comp_count,
                            100.0 * b.iden_mwu as f64 / tot,
                            100.0 * b.iden_width_mwu as f64 / tot,
                            b.iden_count,
                            100.0 * b.pair_mwu as f64 / tot,
                            100.0 * b.take_drop_mwu as f64 / tot,
                            100.0 * b.case_assert_mwu as f64 / tot,
                            100.0 * b.inj_unit_word_mwu as f64 / tot,
                            100.0 * b.witness_mwu as f64 / tot,
                            100.0 * b.jet_mwu as f64 / tot,
                        );
                        println!("  Top hot nodes:");
                        for h in rep.top_hot_nodes.iter().take(10) {
                            println!(
                                "    {:28} self={:7} exec={:5} total={:9} ({:5.1}%) src={} tgt={} mid={}",
                                h.kind,
                                h.self_mwu,
                                h.exec_count,
                                h.total_attributed_mwu,
                                100.0 * h.total_attributed_mwu as f64 / tot,
                                h.src_bits,
                                h.tgt_bits,
                                h.mid_or_ty_bits,
                            );
                        }
                    }
                    Err(e) => println!("=== {} ERROR: {} ===", item.name, e),
                }
            }
        }
    }
}

fn pct_delta(base: f64, opt: f64) -> f64 {
    if base == 0.0 {
        0.0
    } else {
        100.0 * (opt - base) / base
    }
}
