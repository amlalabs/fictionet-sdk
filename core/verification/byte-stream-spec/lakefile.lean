import Lake
open Lake DSL

-- The reassembly buffer and the credit window that TCP, QUIC, MPTCP, TLS,
-- HTTP/2 and SSH share. It needs no other package.
package byteStreamSpec where
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target] lean_lib ByteStream
