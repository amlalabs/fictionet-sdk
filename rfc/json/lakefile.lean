import Lake
open Lake DSL

-- RFC 8259 and RFC 7493 (JSON), RFC 4648 and RFC 7515 §2 (base64url).
package jsonProtoSpec where
  leanOptions := #[⟨`warningAsError, false⟩]

@[default_target] lean_lib JsonProtoSpec where
  globs := #[.submodules `JsonProtoSpec]
