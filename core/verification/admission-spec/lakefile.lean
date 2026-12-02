import Lake
open Lake DSL

-- Charged ownership, admission gates and finite runs shared by the engine
-- specifications. It needs no other package. Each protocol keeps its own
-- refusal rule, reserve shape and fallback.
package admissionSpec where
  leanOptions := #[⟨`warningAsError, false⟩, ⟨`autoImplicit, false⟩]

@[default_target] lean_lib Admission where
  globs := #[.andSubmodules `Admission]
