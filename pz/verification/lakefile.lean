import Lake
open Lake DSL

package pzProofs where
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target] lean_lib FictionetPz

@[default_target] lean_lib PzAttr

@[default_target] lean_lib PzProofs

@[default_target] lean_lib PzBe

@[default_target] lean_lib PzBits

@[default_target] lean_lib PzVar
