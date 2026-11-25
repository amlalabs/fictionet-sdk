import Lake
open Lake DSL

require aeneas from (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean"))
require wirePrelude from "../../codec/verification/prelude"
require addressesRoutesSpec from "../../core/verification/address-spec"

package protoIpSpec where
  packagesDir := (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean")) / ".lake/packages"
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target] lean_lib IpWireSpec
@[default_target] lean_lib IpExtWireSpec
@[default_target] lean_lib IpProtoSpec
@[default_target] lean_lib IpHostRules
@[default_target] lean_lib IpHostPaths
@[default_target] lean_lib IpReceive4
@[default_target] lean_lib IpReceiveIcmp
@[default_target] lean_lib IpReceive6
@[default_target] lean_lib IpPmtu
@[default_target] lean_lib IpReassemble4
@[default_target] lean_lib IpWire
@[default_target] lean_lib IpMachines
@[default_target] lean_lib IpPadding
@[default_target] lean_lib IpCodec
@[default_target] lean_lib IpHostActs
@[default_target] lean_lib IpTransport
@[default_target] lean_lib IpReassemble6
@[default_target] lean_lib IpPaths
@[default_target] lean_lib IpPmtu6Witnesses
@[default_target] lean_lib IpIcmpActs
@[default_target] lean_lib IpIcmp6Report
@[default_target] lean_lib IpSourceRoute
@[default_target] lean_lib IpEncodeUnique
@[default_target] lean_lib IpRoutingSpec
@[default_target] lean_lib IpAuditR3Witnesses
@[default_target] lean_lib IpAuditClaudeWitnesses
@[default_target] lean_lib IpTxFragWitnesses
@[default_target] lean_lib IpMulticastSpec
@[default_target] lean_lib IpIcmpExtRecvWitnesses
