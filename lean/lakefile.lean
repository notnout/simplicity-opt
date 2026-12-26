import Lake
open Lake DSL

package simplicity_opt where
  leanOptions := #[
    ⟨`autoImplicit, false⟩,
    ⟨`warningAsError, true⟩
  ]

@[default_target]
lean_lib SimplicityOpt where
  roots := #[`SimplicityOpt, `SimplicityOpt.AxiomCheck]
