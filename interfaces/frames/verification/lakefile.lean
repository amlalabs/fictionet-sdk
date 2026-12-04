import Lake
open Lake DSL

package interfaceFrames where
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target] lean_lib FictionetInterfaceFrames where
  srcDir := "generated"
