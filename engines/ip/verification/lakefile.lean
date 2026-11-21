import Lake
open Lake DSL

require aeneas from (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean"))
require coreProofs from "../../../core/verification"
require codecProofs from "../../../codec/verification"
require codecMeaning from "../../../codec/verification/meaning"
require protoIpSpec from "../../../rfc/ip"
require addressesRoutesSpec from "../../../core/verification/address-spec"
require admissionSpec from "../../../core/verification/admission-spec"
require interfacePackets from "../../../interfaces/packets/verification"
require interfaceDatagrams from "../../../interfaces/datagrams/verification"

package ipSpec where
  packagesDir := (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean")) / ".lake/packages"
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target] lean_lib IpEngineSpec
@[default_target] lean_lib IpKeptSlots
@[default_target] lean_lib IpKeptDelivered6
@[default_target] lean_lib IpKeptIcmpOptions4
@[default_target] lean_lib IpKeptSent
@[default_target] lean_lib IpGood
@[default_target] lean_lib IpDeadline

@[default_target] lean_lib IpAdapterPreservation

@[default_target] lean_lib IpSatisfiable
@[default_target] lean_lib IpProbeRuns
@[default_target] lean_lib IpBudgetRuns
@[default_target] lean_lib IpReroute
@[default_target] lean_lib IpRedirectRuns
@[default_target] lean_lib IpLeast
@[default_target] lean_lib IpTickLeast
@[default_target] lean_lib IpLeast6

@[default_target] lean_lib IpRateLimit

@[default_target] lean_lib IpReassembly4

@[default_target] lean_lib IpReassembly6

@[default_target] lean_lib IpReassemblyContracts4

@[default_target] lean_lib IpReassemblyContracts6
@[default_target] lean_lib IpReassemblyOrder6

@[default_target] lean_lib IpIcmpResponder
@[default_target] lean_lib IpIcmpEncodable
@[default_target] lean_lib IpDelivered
@[default_target] lean_lib IpIdentification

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

@[default_target] lean_lib IpAnswered
@[default_target] lean_lib IpAnsweredHoles
@[default_target] lean_lib IpAnsweredRuns
@[default_target] lean_lib IpAnsweredIcmp
@[default_target] lean_lib IpAnsweredSettled

-- The definitions the shared admission algebra replaced, kept as they were,
-- and their equivalence with the shared ones.
@[default_target] lean_lib IpAdmissionEquivalence

@[default_target] lean_lib IpAddressView

-- `src/routes.rs` against the `AddressesRoutes` spec's `ImplementationObligations`.
@[default_target] lean_lib RoutesBasic

@[default_target] lean_lib RoutesAddress

@[default_target] lean_lib RoutesHost4

@[default_target] lean_lib RoutesTable

@[default_target] lean_lib RoutesRouter

@[default_target] lean_lib RoutesFacts

@[default_target] lean_lib RoutesAccessors

@[default_target] lean_lib RoutesNode6

@[default_target] lean_lib RoutesNode6Lists

@[default_target] lean_lib RoutesNode6Model

@[default_target] lean_lib RoutesConformance

@[default_target] lean_lib RoutesStructural
-- The translated Rust engine (cargo xtask aeneas engine-ip).
@[default_target] lean_lib FictionetEngineIp

-- The translated engine against the spec.
@[default_target] lean_lib IpRustView
@[default_target] lean_lib IpRustSettings
@[default_target] lean_lib IpRustStarts
@[default_target] lean_lib IpRustValid
@[default_target] lean_lib IpRustOptions
@[default_target] lean_lib IpRustStamp
@[default_target] lean_lib IpRustRun
@[default_target] lean_lib IpRustCharge
@[default_target] lean_lib IpRustLinks
@[default_target] lean_lib IpRustLinksPush
@[default_target] lean_lib IpRustSlotOf
@[default_target] lean_lib IpRustStep
@[default_target] lean_lib IpRustQueries
@[default_target] lean_lib IpRustRoutes
@[default_target] lean_lib IpRustEncode
@[default_target] lean_lib IpRustIds
@[default_target] lean_lib IpRustProbe
@[default_target] lean_lib IpRustSizes
@[default_target] lean_lib IpRustAdvise
@[default_target] lean_lib IpRustFail
@[default_target] lean_lib IpRustReroute
@[default_target] lean_lib IpRustRedirect
@[default_target] lean_lib IpRustRedirectStep
@[default_target] lean_lib IpRustNextHop
@[default_target] lean_lib IpRustPutOptions
@[default_target] lean_lib IpRustReport
@[default_target] lean_lib IpRustReport6
@[default_target] lean_lib IpRustPayload6
@[default_target] lean_lib IpRustReceive4
@[default_target] lean_lib IpRustValidIcmp4
@[default_target] lean_lib IpRustOptionArms4
@[default_target] lean_lib IpRustDeliver
@[default_target] lean_lib IpRustDispatch4
@[default_target] lean_lib IpRustStamp4
@[default_target] lean_lib IpRustWhole4
@[default_target] lean_lib IpRustEchoOptions4
@[default_target] lean_lib IpRustPacket4
@[default_target] lean_lib IpRustFrees
@[default_target] lean_lib IpRustFreesIcmp
@[default_target] lean_lib IpRustHeld4
@[default_target] lean_lib IpRustIcmpArms4
@[default_target] lean_lib IpRustIcmpArms4b
@[default_target] lean_lib IpRustIcmpArms4c
@[default_target] lean_lib IpSendOptions4
@[default_target] lean_lib IpRustTick
@[default_target] lean_lib IpRustPortUnreachable
@[default_target] lean_lib IpRustPortUnreachable6
@[default_target] lean_lib IpRustExpiry
@[default_target] lean_lib IpRustLinksRemove
@[default_target] lean_lib IpRustFreeSlot
@[default_target] lean_lib IpRustTickHistories
@[default_target] lean_lib IpRustDueReports
@[default_target] lean_lib IpRustExpireSlots
@[default_target] lean_lib IpRustTickStep
@[default_target] lean_lib IpRustClip
@[default_target] lean_lib IpRustSendHead
@[default_target] lean_lib IpRustSendOptions
@[default_target] lean_lib IpRustSendable4
@[default_target] lean_lib IpRustWriteHead
@[default_target] lean_lib IpSend4Cost
@[default_target] lean_lib IpRustTransmit
@[default_target] lean_lib IpRustCommit
@[default_target] lean_lib IpRustTransmit4
@[default_target] lean_lib IpRustSendLeaves
@[default_target] lean_lib IpRustSend4
@[default_target] lean_lib IpSend4Whole
@[default_target] lean_lib IpRustSend4Whole
@[default_target] lean_lib IpRustSendMixed
@[default_target] lean_lib IpRustSendFragments4
@[default_target] lean_lib IpCopiedOptions4
@[default_target] lean_lib IpFragmentCharge4
@[default_target] lean_lib IpFragmentPacket4
@[default_target] lean_lib IpFragmentPlan4
@[default_target] lean_lib IpRustTransmitFragments4
@[default_target] lean_lib IpFragmentsPlanned4
@[default_target] lean_lib IpRustReadFrame
@[default_target] lean_lib IpRustTransmitFragments4Spec
@[default_target] lean_lib IpRustSend4Within
@[default_target] lean_lib IpRustSend6
@[default_target] lean_lib IpSendJumbo6
@[default_target] lean_lib IpRustSendJumbo6
@[default_target] lean_lib IpFragments6Agree
@[default_target] lean_lib IpRustReassembly6
@[default_target] lean_lib IpRustLinksKeep
@[default_target] lean_lib IpRustKeep
@[default_target] lean_lib IpRustFragment4
@[default_target] lean_lib IpRustFinish4
@[default_target] lean_lib IpRustPacket4Step
@[default_target] lean_lib IpRustFrame
@[default_target] lean_lib IpRustEngine
@[default_target] lean_lib IpRustObligations
@[default_target] lean_lib IpRustCalls
@[default_target] lean_lib IpMachine
@[default_target] lean_lib IpMachineRuns
@[default_target] lean_lib IpRustLayer

-- Reassembly slot update and history release as they were before they used
-- the shared Admission keyed rows, and their equivalence with them. Nothing
-- imports it.
@[default_target] lean_lib IpHistoryEquivalence
@[default_target] lean_lib IpRustProbe4
@[default_target] lean_lib IpRustWalk6
@[default_target] lean_lib IpRustEmit4
@[default_target] lean_lib IpRustEmitFragments4
@[default_target] lean_lib IpRustEmit6
@[default_target] lean_lib IpRustCommitFragments6
@[default_target] lean_lib IpRustSentFragments6
@[default_target] lean_lib IpRustEmitFragments6
@[default_target] lean_lib IpRustIcmpFragments6
@[default_target] lean_lib IpRustEmitIcmp
@[default_target] lean_lib IpRustDispatch6
@[default_target] lean_lib IpRustIcmpArms6
@[default_target] lean_lib IpRustRunLimits
@[default_target] lean_lib IpRustDeadline
@[default_target] lean_lib IpRustFragment6Problems
@[default_target] lean_lib IpRustQueue6
@[default_target] lean_lib IpRustFinish6
@[default_target] lean_lib IpRustEcho6
@[default_target] lean_lib IpRustKeep6
@[default_target] lean_lib IpRustKeep6Released
@[default_target] lean_lib IpRustNested6
@[default_target] lean_lib IpRustPacket6
@[default_target] lean_lib IpRustFinish6Walk
@[default_target] lean_lib IpRustQuote6
@[default_target] lean_lib IpRustTooBig6
@[default_target] lean_lib IpRustPacket6Step
@[default_target] lean_lib IpRustFragmentable6
@[default_target] lean_lib IpRustSendFragments6
@[default_target] lean_lib IpRustFreshId6
@[default_target] lean_lib IpFragmentsPlanned6
@[default_target] lean_lib IpRustFrame6
@[default_target] lean_lib IpRustTransmitFragments6
@[default_target] lean_lib IpRustSend6Within
