import Lake
open Lake DSL

require protoIpSpec from "../../../protocols/ip/verification/spec"
require addressesRoutesSpec from "../../../core/verification/address-spec"

package ipSpec where
  packagesDir := (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean")) / ".lake/packages"
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target] lean_lib IpEngineSpec

@[default_target] lean_lib IpAdapterPreservation

@[default_target] lean_lib IpSatisfiable

@[default_target] lean_lib IpRateLimit

@[default_target] lean_lib IpReassembly4

@[default_target] lean_lib IpReassembly6

@[default_target] lean_lib IpReassemblyContracts4

@[default_target] lean_lib IpReassemblyContracts6
@[default_target] lean_lib IpReassemblyOrder6

@[default_target] lean_lib IpIcmpResponder

@[default_target] lean_lib IpEchoEncoded
@[default_target] lean_lib IpEchoEncoded4
@[default_target] lean_lib IpEchoActionEncoded4
@[default_target] lean_lib IpEchoContextEncoded4
@[default_target] lean_lib IpEchoRebuiltContext4
@[default_target] lean_lib IpEchoRebuiltEncoded4

@[default_target] lean_lib IpEchoOptions

@[default_target] lean_lib IpEchoContext4
@[default_target] lean_lib IpEchoAssembly4
@[default_target] lean_lib IpEchoOrigin4
@[default_target] lean_lib IpEchoEnvelope4
@[default_target] lean_lib IpEchoReturnRoute4
@[default_target] lean_lib IpEchoKinds4

@[default_target] lean_lib IpTtlBound

@[default_target] lean_lib IpEmit4Encoded
@[default_target] lean_lib IpSendOptionsExamples

@[default_target] lean_lib IpPathMtuBounds

@[default_target] lean_lib IpEchoSenderOptions

@[default_target] lean_lib IpStampRoutes

@[default_target] lean_lib IpErrorCauses

@[default_target] lean_lib IpErrorCauses6

@[default_target] lean_lib IpPacketPrefix
@[default_target] lean_lib IpJumboPrefix

@[default_target] lean_lib IpErrorPrefix6

@[default_target] lean_lib IpErrorFragments6

@[default_target] lean_lib IpReassemblyPrefix6
@[default_target] lean_lib IpParsedSemantics6
@[default_target] lean_lib IpSavedPrefix6
@[default_target] lean_lib IpReceivedCauses6
@[default_target] lean_lib IpRebuiltPrefix6
@[default_target] lean_lib IpRebuiltContext6
@[default_target] lean_lib IpReceiveTrace6

@[default_target] lean_lib IpErrorTrace4
@[default_target] lean_lib IpErrorActions6
@[default_target] lean_lib IpErrorTrace6

@[default_target] lean_lib IpProgress

@[default_target] lean_lib IpSpecDone

@[default_target] lean_lib IpEchoAssembly4

@[default_target] lean_lib IpEchoContext4

@[default_target] lean_lib IpEchoEncoded

@[default_target] lean_lib IpEchoEnvelope4

@[default_target] lean_lib IpEchoKinds4

@[default_target] lean_lib IpEchoOptions

@[default_target] lean_lib IpEchoOrigin4

@[default_target] lean_lib IpEchoSenderOptions

@[default_target] lean_lib IpEmit4Encoded

@[default_target] lean_lib IpErrorActions6

@[default_target] lean_lib IpErrorCauses

@[default_target] lean_lib IpErrorCauses6

@[default_target] lean_lib IpErrorFragments6

@[default_target] lean_lib IpErrorPrefix6

@[default_target] lean_lib IpErrorTrace4

@[default_target] lean_lib IpErrorTrace6

@[default_target] lean_lib IpJumboPrefix

@[default_target] lean_lib IpPacketPrefix

@[default_target] lean_lib IpParsedSemantics6

@[default_target] lean_lib IpPathMtuBounds

@[default_target] lean_lib IpReassemblyContracts4

@[default_target] lean_lib IpReassemblyContracts6

@[default_target] lean_lib IpReassemblyPrefix6

@[default_target] lean_lib IpRebuiltContext6

@[default_target] lean_lib IpRebuiltPrefix6

@[default_target] lean_lib IpReceiveTrace6

@[default_target] lean_lib IpReceivedCauses6

@[default_target] lean_lib IpSavedPrefix6

@[default_target] lean_lib IpSendOptionsExamples

@[default_target] lean_lib IpStampRoutes

@[default_target] lean_lib IpTtlBound
