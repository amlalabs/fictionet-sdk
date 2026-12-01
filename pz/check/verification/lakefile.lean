import Lake
open Lake DSL

require pzProofs from "../../verification"

package pzCheck where
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target] lean_lib FictionetPzCheck

@[default_target] lean_lib FictionetPzCheckPz


@[default_target] lean_lib OptionRecord
