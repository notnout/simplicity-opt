# Proof Dependency Graph (`lean/SimplicityOpt/`)

Status legend:
- Green (`done`): proved constructively (`[]`, `[propext]`, or `[propext, Quot.sound]`, zero `sorry`, zero `Classical.choice`, zero `native_decide`).
- Amber (`part`): partial coverage.
- Grey (`todo`): unformalized.
- Dashed (`hyp`): external boundary / empirical check.

```mermaid
flowchart TD
  subgraph core["Pure-Lean 4 Semantics (zero Mathlib)"]
    ty["Ty.lean: bitWidth, Val"]
    ast["Core.lean: 9 combinators + partial eval"]
    eff["Effects.lean: eval_total_of_not_mayFail"]
  end
  subgraph laws["Rewrite Soundness & Cost"]
    rules["Rules.lean: combinator rewrite soundness"]
    cost["Cost.lean: BitMachine cost lemmas"]
  end
  subgraph certs["Certificates & Compile-Time Gate"]
    cert["CertCheck.lean: Cert.sound"]
    gen["GeneratedCert.lean: 8 pattern + 8 full-program certs"]
    audit["AxiomCheck.lean: constructive axiom gate"]
  end
  subgraph boundary["Assumed / External Boundary"]
    cffi["libsimplicity C CHECK_ALL + unit + diff-fuzz tests"]
    jets["Core jet totality table (C/jets.c)"]
  end

  ty --> ast
  ast --> eff
  eff --> rules
  ast --> cost
  rules --> cert
  cert --> gen
  rules --> audit
  cost --> audit
  gen --> audit
  jets -.-> eff
  cffi -.-> cert

  style core fill:none,stroke:#868e96
  style laws fill:none,stroke:#868e96
  style certs fill:none,stroke:#868e96
  style boundary fill:none,stroke:#868e96

  classDef done fill:#d3f9d8,stroke:#2b8a3e,color:#0b3d1a
  classDef part fill:#fff3bf,stroke:#e67700,color:#4a2c00
  classDef todo fill:#e9ecef,stroke:#868e96,color:#495057
  classDef hyp fill:#ffffff,stroke:#868e96,color:#343a40,stroke-dasharray: 5 3

  class ty,ast,eff,rules,cost,cert,gen,audit done
  class cffi,jets hyp
```

## Proof Gaps & Open Work

| Item | Status | Notes |
| :--- | :--- | :--- |
| Full per-program certificates for the full optimizer pipeline | Open | `GeneratedCert.lean` certifies 8 corpus rewrite patterns and 8 end-to-end full-program algebraic contracts (`hl_cat`, `hl_p2pk`, `hl_modules`, `groth16_fp_mul`, `hl_p2pkh`, `hl_ctv`, `hl_htlc_complete`, `hl_sighash_none`) emitted by a separate proof-producing algebraic simplifier (`src/cert.rs`), not by the full 11-pass optimizer pipeline. Proof emission does not yet cover `jet_opt`, `const_prop`, `frame_opt`, `size_opt`, `outline_opt`, or large SHRINCS/Lamport DAGs. |
| Lean formalization of jet bit-level semantics | Open | Jet peepholes, `Ctx8` coalescing, and `const_prop` jet folding are verified empirically via unit tests, randomized differential fuzzing, witness-tamper parity, and C `CHECK_ALL`. |
| Formal proof of `C/jets.c` totality allowlist | Open | Manually audited against `upstream/simplicity/C/jets.c`. |
| Formal link to `Coq/Simplicity/BitMachine.v` | External | Cost lemmas mirror `rust-simplicity/src/analysis.rs` (`NodeBounds`). |
