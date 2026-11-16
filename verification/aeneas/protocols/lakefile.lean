import Lake
open Lake DSL

require aeneas from "/home/souvik/tools/aeneas/backends/lean"
require coreProofs from "../core"
require codecProofs from "../codec"

package protocolProofs where
  packagesDir := "/home/souvik/tools/aeneas/backends/lean/.lake/packages"
  leanOptions := #[⟨`warningAsError, true⟩]

lean_lib FictionetProtocols
lean_lib Feed
lean_lib PrefixInt
lean_lib HttpProofs
@[default_target] lean_lib QuicVarint
lean_lib QuicRules
@[default_target] lean_lib PacketNumber
lean_lib QpackRules
@[default_target] lean_lib QpackTable
@[default_target] lean_lib Pki
@[default_target] lean_lib DnsDhcp
@[default_target] lean_lib Proofs
@[default_target] lean_lib SshProofs
@[default_target] lean_lib SshCuts
@[default_target] lean_lib TlsProofs
@[default_target] lean_lib LinkProofs
@[default_target] lean_lib LayoutProofs
