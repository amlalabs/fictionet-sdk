import Lake
open Lake DSL

-- Character data shared by the protocol specs. It needs no other package.
package protoCharsetsSpec where
  leanOptions := #[⟨`warningAsError, false⟩]

@[default_target] lean_lib Charsets

-- Writes Charsets/Data from the published data files; see Gen.lean.
lean_exe charsetsgen where
  root := `Gen
