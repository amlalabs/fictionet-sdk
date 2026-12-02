import Lake
open Lake DSL

-- The timer table and the retransmission schedules shared by the protocol
-- and engine specifications. It needs no other package.
package timersSpec where
  leanOptions := #[⟨`warningAsError, false⟩, ⟨`autoImplicit, false⟩]

@[default_target] lean_lib TimersSpec
