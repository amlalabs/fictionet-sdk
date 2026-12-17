import StackProofs.Top.Glue.PollConfiguredPublicHeadlineCore
import StackProofs.Top.Glue.PollDeviceGrantTrace

/-! Public poll answers with ordered native device grant observations. -/

open Aeneas Aeneas.Std Result fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Input" => PollEgressInput R MB D TM UM TE UE B G C O U P Rows Addr

/-- The exact returned poll result and native RX and TX device histories for
the same prefix, egress run, and closing sweep. -/
def PublicGrantPollStepObservation
    (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (start out : State) (timestamp : time.Instant) (answer : iface.PollResult) : Prop :=
  ∃ (input : Input) (mid : State) (changed swept : Bool)
    (rx : List (Slice U8)) (tx : List (GrantFrameOp D)),
    pollBeforeEgress driver tcp udp start timestamp = ok input ∧
    RxDeviceTrace driver input.now start.dev rx input.state.dev ∧
    input.received = !rx.isEmpty ∧
    EgressLoopRun driver input.now tcp udp input.isIp input.udpEmpty
      input.state mid input.received changed ∧
    TxGrantTrace driver input.now input.state.dev tx out.dev ∧
    sockets.upper.SocketSet.finish_egress_poll tcp udp mid.sockets = ok (swept, out.sockets) ∧
    iface.poll_result_of (changed || swept) = ok answer ∧
    mid.ifaceState = out.ifaceState ∧ mid.dev = out.dev

/-- The observation describes exactly a completed poll and its returned state. -/
theorem public_grant_poll_step_observation_iff
    {start out : State} {timestamp : time.Instant} {answer : iface.PollResult} :
    (iface.InterfaceOf.poll driver tcp udp start.ifaceState timestamp start.dev start.sockets =
      ok (answer, out.toTuple)) ↔
    PublicGrantPollStepObservation driver tcp udp start out timestamp answer := by
  constructor
  · intro returned
    obtain ⟨input, mid, changed, swept, prepared, egress, sweep, result, ifaceEq, devEq⟩ :=
      (public_poll_run_iff driver tcp udp start out timestamp answer).1 returned
    obtain ⟨rx, received, flag⟩ := poll_before_egress_observes_rx driver tcp udp prepared
    obtain ⟨tx, transmitted⟩ := egress_loop_tx_grant_trace egress
    exact ⟨input, mid, changed, swept, rx, tx, prepared, received, flag, egress,
      by simpa only [devEq] using transmitted, sweep, result, ifaceEq, devEq⟩
  · intro obs
    obtain ⟨input, mid, changed, swept, _, _, prepared, _, _, egress, _, sweep, result, ifaceEq, devEq⟩ := obs
    exact (public_poll_run_iff driver tcp udp start out timestamp answer).2
      ⟨input, mid, changed, swept, prepared, egress, sweep, result, ifaceEq, devEq⟩

theorem PublicGrantPollStepObservation.toGrantPollStepTrace
    {start out : State} {timestamp : time.Instant} {answer : iface.PollResult}
    (obs : PublicGrantPollStepObservation driver tcp udp start out timestamp answer) :
    GrantPollStepTrace driver tcp udp start out timestamp := by
  obtain ⟨input, _, _, _, rx, tx, prepared, received, flag, _, sent, _, _, _, _⟩ := obs
  exact ⟨input, rx, tx, prepared, received, flag, sent⟩

theorem PublicGrantPollStepObservation.toPublicPollStepObservation
    {start out : State} {timestamp : time.Instant} {answer : iface.PollResult}
    (obs : PublicGrantPollStepObservation driver tcp udp start out timestamp answer)
    (exactGrant : ∀ ts, ExactTxGrant driver ts) :
    PublicPollStepObservation driver tcp udp start out timestamp answer := by
  obtain ⟨input, mid, changed, swept, rx, tx, prepared, received, flag, egress, sent,
    sweep, result, ifaceEq, devEq⟩ := obs
  exact ⟨input, mid, changed, swept, rx, tx.map GrantFrameOp.toFrameOp,
    prepared, received, flag, egress, (sent.toTxDeviceTrace (exactGrant input.now)).1,
    sweep, result, ifaceEq, devEq⟩

/-- The returned answer and shared native RX and TX histories of every poll
in a sequence, in order. -/
inductive PublicGrantPollSequenceObservations
    (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr) :
    State → List (time.Instant × iface.PollResult) → State → Prop where
  | nil (s : State) : PublicGrantPollSequenceObservations driver tcp udp s [] s
  | cons {s mid out : State} {ts : time.Instant} {ans : iface.PollResult}
      {rest : List (time.Instant × iface.PollResult)}
      (head : PublicGrantPollStepObservation driver tcp udp s mid ts ans)
      (tail : PublicGrantPollSequenceObservations driver tcp udp mid rest out) :
      PublicGrantPollSequenceObservations driver tcp udp s ((ts, ans) :: rest) out

theorem public_grant_poll_sequence_observations_iff
    {start out : State} {calls : List (time.Instant × iface.PollResult)} :
    PollSequence driver tcp udp start calls out ↔
    PublicGrantPollSequenceObservations driver tcp udp start calls out := by
  constructor
  · intro seq
    induction seq with
    | nil s => exact .nil s
    | cons step _ ih => exact .cons (public_grant_poll_step_observation_iff.1 step) ih
  · intro obs
    induction obs with
    | nil s => exact .nil s
    | cons step _ ih => exact .cons (public_grant_poll_step_observation_iff.2 step) ih

theorem PublicGrantPollSequenceObservations.toGrantPollSequenceTraces
    {start out : State} {calls : List (time.Instant × iface.PollResult)}
    (obs : PublicGrantPollSequenceObservations driver tcp udp start calls out) :
    GrantPollSequenceTraces driver tcp udp start calls out := by
  induction obs with
  | nil s => exact .nil s
  | cons step _ ih => exact .cons step.toGrantPollStepTrace ih

theorem PublicGrantPollSequenceObservations.toPublicPollSequenceObservations
    {start out : State} {calls : List (time.Instant × iface.PollResult)}
    (obs : PublicGrantPollSequenceObservations driver tcp udp start calls out)
    (exactGrant : ∀ ts, ExactTxGrant driver ts) :
    PublicPollSequenceObservations driver tcp udp start calls out := by
  induction obs with
  | nil s => exact .nil s
  | cons step _ ih => exact .cons (step.toPublicPollStepObservation exactGrant) ih

#print axioms public_grant_poll_step_observation_iff
#print axioms PublicGrantPollStepObservation.toGrantPollStepTrace
#print axioms PublicGrantPollStepObservation.toPublicPollStepObservation
#print axioms public_grant_poll_sequence_observations_iff
#print axioms PublicGrantPollSequenceObservations.toGrantPollSequenceTraces
#print axioms PublicGrantPollSequenceObservations.toPublicPollSequenceObservations

end StackGlue.Poll
