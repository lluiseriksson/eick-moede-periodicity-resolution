import Lake
open Lake DSL

package EickMoedePeriodicity where
  leanOptions := #[
    ⟨`warningAsError, true⟩
  ]

@[default_target]
lean_lib EickMoedePeriodicity where
  roots := #[`EickMoedePeriodicity, `AuditAxioms]
