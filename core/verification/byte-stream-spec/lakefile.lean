import Lake
open Lake DSL

-- Reassembly, credit windows and the duplex service shared by stream protocols.
package byteStreamSpec where
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target] lean_lib ByteStream

-- A plain model that meets every obligation at once. Nothing imports it.
@[default_target] lean_lib ByteStreamSatisfiable where
  roots := #[`ByteStream.Satisfiable]

@[default_target] lean_lib ByteStreamServiceSatisfiable where
  roots := #[`ByteStream.ServiceSatisfiable]
