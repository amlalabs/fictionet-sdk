import Lake
open Lake DSL

require aeneas from "/home/souvik/tools/aeneas/backends/lean"

package protocolProofs where
  packagesDir := "/home/souvik/tools/aeneas/backends/lean/.lake/packages"
  leanOptions := #[⟨`warningAsError, true⟩]

lean_lib FictionetProtocols
lean_lib Feed
lean_lib PrefixInt
lean_lib HttpProtocols
lean_lib HttpProofs
@[default_target] lean_lib QuicVarint
lean_lib QuicRules
@[default_target] lean_lib PacketNumber
lean_lib QpackRules
@[default_target] lean_lib QpackTable
lean_lib FictionetPki
@[default_target] lean_lib Pki
lean_lib FictionetDnsDhcp
@[default_target] lean_lib DnsDhcp
lean_lib SshProtocols
@[default_target] lean_lib Proofs
@[default_target] lean_lib SshProofs
@[default_target] lean_lib SshCuts
lean_lib Tls
@[default_target] lean_lib TlsProofs
lean_lib FictionetLink
@[default_target] lean_lib LinkProofs
