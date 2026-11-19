import Lake
open Lake DSL

require aeneas from (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean"))
require coreProofs from "../../../core/verification"
require protoDhcpSpec from "../../../protocols/dhcp/verification/spec"
require protoDhcp from "../../../protocols/dhcp/verification"
require dhcpProofs from "../../../protocols/dhcp/verification/proofs"
require addressesRoutesSpec from "../../../core/verification/address-spec"

package dhcpEngineSpec where
  packagesDir := (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean")) / ".lake/packages"

/-- The satisfiability example (spec-only). -/
@[default_target] lean_lib DhcpEngineSpecSatisfiable where
  roots := #[`DhcpEngineSpec.Satisfiable]

@[default_target] lean_lib DhcpEngineSpecSemanticSatisfiable where
  roots := #[`DhcpEngineSpec.SemanticSatisfiable, `DhcpEngineSpec.InformCapacity]

@[default_target] lean_lib DhcpEngineSpecServerRunSemantics where
  roots := #[`DhcpEngineSpec.ServerWire, `DhcpEngineSpec.ServerRunSemantics]

@[default_target] lean_lib DhcpEngineSpecServerRefinement where
  roots := #[`DhcpEngineSpec.ServerRefinement, `DhcpEngineSpec.ServerAdmission,
    `DhcpEngineSpec.InformNetwork, `DhcpEngineSpec.ServerProgress]

@[default_target] lean_lib DhcpEngineSpecClientRunSemantics where
  roots := #[`DhcpEngineSpec.ClientRunSemantics, `DhcpEngineSpec.ClientLifecycle]

@[default_target] lean_lib DhcpEngineSpec where
  roots := #[`DhcpEngineSpec, `DhcpEngineSpec.Capacity, `DhcpEngineSpec.Probes,
    `DhcpEngineSpec.ClientCapacity, `DhcpEngineSpec.Packing,
    `DhcpEngineSpec.ClientOutputCapacity, `DhcpEngineSpec.ClientOutputBound,
    `DhcpEngineSpec.RememberedLease, `DhcpEngineSpec.OfferCapacity,
    `DhcpEngineSpec.BindingCapacity, `DhcpEngineSpec.BindingHistory,
    `DhcpEngineSpec.Renewal, `DhcpEngineSpec.ClientSemantic,
    `DhcpEngineSpec.TimerConflict, `DhcpEngineSpec.History,
    `DhcpEngineSpec.ClientUniversal, `DhcpEngineSpec.BindingPersistence,
    `DhcpEngineSpec.SpecDone, `DhcpEngineSpec.ClientOfferBytes, `DhcpEngineSpec.DeclineFrame,
    `DhcpEngineSpec.TranslatedCodec, `DhcpEngineSpec.ClientSession,
    `DhcpEngineSpec.Work, `DhcpEngineSpec.AdapterPreservation,
    `DhcpEngineSpec.WorkInputDomain,
    `DhcpEngineSpec.ClientReacquire, `DhcpEngineSpec.ClientProgress,
    `DhcpEngineSpec.ClientInvalidAck, `DhcpEngineSpec.DurationRange,
    `DhcpEngineSpec.AddressWithdrawal, `DhcpEngineSpec.ServerExpiries]

/-- The Aeneas translation of the client engine in `engines/dhcp/src`. -/
@[default_target] lean_lib FictionetEngineDhcp

/-- A candidate lease exists only while requesting or rebooting (spec only). -/
@[default_target] lean_lib DhcpClientCandidate

/-- The translated client as the spec client: views and the relation. -/
@[default_target] lean_lib DhcpClientView

/-- The fallback parameters a client builds, and configuration codes. -/
@[default_target] lean_lib DhcpClientFallback

/-- The constructor starts in the spec start state. -/
@[default_target] lean_lib DhcpClientStart

/-- The client functions against the spec functions. -/
@[default_target] lean_lib DhcpClientSteps

/-- Room, held outputs and the due timer. -/
@[default_target] lean_lib DhcpClientTimer

/-- The restart and the expiry timers. -/
@[default_target] lean_lib DhcpClientExpiry

/-- Sends: the message, its destination, and the timers they set. -/
@[default_target] lean_lib DhcpClientSend

/-- The ordinary timers. -/
@[default_target] lean_lib DhcpClientTimers

/-- The start timer. -/
@[default_target] lean_lib DhcpClientStartTimer

/-- Choosing an offer. -/
@[default_target] lean_lib DhcpClientChoose

/-- The retry timer. -/
@[default_target] lean_lib DhcpClientRetry

/-- Reading a received message: its spec message, and options through the index. -/
@[default_target] lean_lib DhcpClientRead

/-- Which option values are configuration parameters (`values::valid`). -/
@[default_target] lean_lib DhcpClientValid

/-- A received message's configuration parameters (`parameter_in`). -/
@[default_target] lean_lib DhcpClientParameter

/-- `Received::new`: the engine takes exactly the deliverable payloads. -/
@[default_target] lean_lib DhcpClientReceived

/-- The wake moment: the earliest clock reading with a due timer. -/
@[default_target] lean_lib DhcpClientWake

/-- The addresses the host may use, and the count that finds a queued
DHCPRELEASE. -/
@[default_target] lean_lib DhcpClientAddresses

/-- The client invariant, and what a timer step does to it. -/
@[default_target] lean_lib DhcpClientInv

/-- Giving up: INFORM defaults, the remembered-lease fallback, restart. -/
@[default_target] lean_lib DhcpClientGiveUp

/-- One firing of any due timer, or the pump's stop (`done`, `full`). -/
@[default_target] lean_lib DhcpClientFire

/-- At most two timer steps in a row (spec). -/
@[default_target] lean_lib DhcpClientChain

/-- The pump and the tick. -/
@[default_target] lean_lib DhcpClientPump

/-- Settled states and the drain. -/
@[default_target] lean_lib DhcpClientDrain

/-- Releasing the lease, and the Release command. -/
@[default_target] lean_lib DhcpClientRelease

/-- Collecting an offer, with the facts its row holds. -/
@[default_target] lean_lib DhcpClientCollect

/-- Whether an offer is acceptable (`acceptableOffer`). -/
@[default_target] lean_lib DhcpClientAccept

/-- Whose reply it is (`replyMatches`). -/
@[default_target] lean_lib DhcpClientIdentified

/-- A lease's server and timers (`leaseFrom`), and `ackFor`. -/
@[default_target] lean_lib DhcpClientTimes

/-- The parts of `configure`: the vendor in effect, the covered fallback codes. -/
@[default_target] lean_lib DhcpClientConfigure

/-- `configure` is `configured`. -/
@[default_target] lean_lib DhcpClientConfiguration

/-- The parts of an answer to a request: `fuzz`, `nak`. -/
@[default_target] lean_lib DhcpClientAnswer

/-- Accepting an ACK: `vendorNotices`, `acceptAck`, `informAck`. -/
@[default_target] lean_lib DhcpClientAck

/-- A received message in a state with room: `ClientInputStep`. -/
@[default_target] lean_lib DhcpClientInput

/-- Receiving a message: `receive` and `fullReceive`, then the pump. -/
@[default_target] lean_lib DhcpClientReceive

/-- The address check: `clear`, `conflict`, `fullProbe`, `staleProbe`. -/
@[default_target] lean_lib DhcpClientProbe

/-- The whole step: `step_spec`, every action. -/
@[default_target] lean_lib DhcpClientStep

/-- The closing theorem: `client_start` and `client_step`. -/
@[default_target] lean_lib DhcpClientClose

/-- Runs meet the machine domain: the clock is the sum of the ticks, the
counters grow with the number of actions. -/
@[default_target] lean_lib DhcpClientCounters

/-- Every sound configuration that fits a machine is a Rust configuration. -/
@[default_target] lean_lib DhcpClientFits

/-- The receive obligations over `Received::new`. -/
@[default_target] lean_lib DhcpClientAdapter

/-- The top theorem: `Interface.ClientObligations` for the translated
client, under the supported domain of decision 1. -/
@[default_target] lean_lib DhcpClientObligations

/-- The spec's adapter theorems for the translated client. -/
@[default_target] lean_lib DhcpClientAdapterPreservation

/-- A witness run of the top theorem's implementation through the Interface. -/
@[default_target] lean_lib DhcpClientWitness

/-- Witness runs 2 to 5 and a stale probe, through the Interface. -/
@[default_target] lean_lib DhcpClientWitnessRuns

/-- A full output queue: Busy and Blocked, through the Interface. -/
@[default_target] lean_lib DhcpClientWitnessFull

/-- Reboot with a saved lease, no answer, fallback, through the Interface. -/
@[default_target] lean_lib DhcpClientWitnessReboot

/-- Every lease a realistic run of fitting actions holds fits (`LeaseFits`). -/
@[default_target] lean_lib DhcpClientLeaseFits

/-- Two acceptable offers: the Rust takes the first, one allowed successor. -/
@[default_target] lean_lib DhcpClientWitnessTwo

/-- The choice made after a drain: it waited for room at the tick. -/
@[default_target] lean_lib DhcpClientWitnessDrain

/-- A lease the client made, saved and booted with: admission from the run. -/
@[default_target] lean_lib DhcpClientWitnessSaved

/-- A reply type under a request 'op': `Received::new` returns none. -/
@[default_target] lean_lib DhcpClientMismatch

/-- Booting, and the Boot command. -/
@[default_target] lean_lib DhcpClientBoot

/-- Renewing early, and the RenewEarly command. -/
@[default_target] lean_lib DhcpClientEarly

/-- Informing, and the Inform command. -/
@[default_target] lean_lib DhcpClientInform

/-- A network change, and the NetworkChanged command. -/
@[default_target] lean_lib DhcpClientChanged

/-- Every command: the five command theorems as one. -/
@[default_target] lean_lib DhcpClientCommand

/-- The message view, and a concrete run that meets the hypotheses. -/
@[default_target] lean_lib DhcpClientExamples

/-- Concrete runs through the step theorems. -/
@[default_target] lean_lib DhcpClientRuns

/-- The translated server as the spec server: views, the relation, the invariant. -/
@[default_target] lean_lib DhcpServerView

/-- The server's restart, clock, storage completion and drain. -/
@[default_target] lean_lib DhcpServerSteps

/-- A received message's client key, registration, pool and address availability. -/
@[default_target] lean_lib DhcpServerAvailable

/-- A client's binding (`bindingFor`) and the lease policy (`policyDuration`). -/
@[default_target] lean_lib DhcpServerPolicy

/-- The address (`offerAddresses`) and the lease time (`offerDuration`) of an offer. -/
@[default_target] lean_lib DhcpServerOffer

/-- The renewal and rebinding times of a reply (`serverTimers`). -/
@[default_target] lean_lib DhcpServerTimers

/-- The kind of a DHCPREQUEST (`requestKind`) and the lease of its ACK (`AckDuration`). -/
@[default_target] lean_lib DhcpServerAck

/-- The Host Requirements defaults of a reply (`hostDefaults`), and `Clone`. -/
@[default_target] lean_lib DhcpServerParameters

/-- The parameters of a reply (`selectParameters`). -/
@[default_target] lean_lib DhcpServerSelect

/-- The frame of a reply (`replyBase`) and its route (`ReplyRoute`). -/
@[default_target] lean_lib DhcpServerReply

/-- Whether a DHCPREQUEST gets an ACK (`mayAcknowledge`) or a NAK (`shouldNak`). -/
@[default_target] lean_lib DhcpServerNak

/-- An ACK keeps to the offer it accepts (`offerAgrees`, `same_value`). -/
@[default_target] lean_lib DhcpServerAgree

-- The recommended retransmission delay as it was before it used the shared
-- TimersSpec.Dhcp.retransmitDelay, its equivalence with it, and the bridge to
-- the shared randomized exponential backoff. Nothing imports it.
@[default_target] lean_lib DhcpTimerEquivalence
