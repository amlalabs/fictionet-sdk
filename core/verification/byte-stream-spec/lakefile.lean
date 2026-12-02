import Lake
open Lake DSL

-- Reassembly, credit windows and the duplex service shared by stream protocols.
package byteStreamSpec where
  leanOptions := #[⟨`warningAsError, false⟩]

@[default_target] lean_lib ByteStream

-- Counted held-entry operations (work bounds); imported by the protocols
-- that charge their reassembly work.
@[default_target] lean_lib ByteStreamHeldWork where
  roots := #[`ByteStream.HeldWork]

-- A plain model that meets every obligation at once. Nothing imports it.
@[default_target] lean_lib ByteStreamSatisfiable where
  roots := #[`ByteStream.Satisfiable]

@[default_target] lean_lib ByteStreamServiceSatisfiable where
  roots := #[`ByteStream.ServiceSatisfiable]
