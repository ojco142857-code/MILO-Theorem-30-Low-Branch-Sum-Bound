import Lake
open Lake DSL

package «Teorema30RamaBajaCotaSuma» where
  leanOptions := #[
    ⟨`autoImplicit, false⟩
  ]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.36.0"

@[default_target]
lean_lib «Teorema30RamaBajaCotaSuma» where
  roots := #[`Teorema30RamaBajaCotaSuma, `Teorema30RamaBajaCotaSumaVerificado]
