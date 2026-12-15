import StackProofs.Top.Glue.PollUdpEgressSpec
import StackProofs.Top.Glue.PollUdpNothingReplay
import StackProofs.Top.Glue.PollUdpStartReplay

/-! Fire the UDP replay from the ready point selected by the native
scheduler, including skipped TCP and a zero-send TCP fallback. -/

open Aeneas Aeneas.Std Result fictionet_stack fictionet_core
open Machines.Calls Machines.Storage
open fictionet_interface_packets
open StackDriven.Prepare (chainPrepare)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D} {now : time.Instant}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Point" => EgressPoint R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Layers" => Joined R MB TM UM B G C O U P Rows Addr
local notation "Tcp" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "TcpRows" => tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

/-- A matched active UDP step from the supplied native writebacks. -/
abbrev UdpActiveMatch (isIp : Bool) (before : Point) : Prop :=
  ∀ {ready after : State} {went : iface.Went} {idleTcp : fictionet_layer_tcp.Tcp TM B G C O}
    {pending : layer.Pending (Frame U32)},
    UdpPrepareStart (tcp := tcp) before ready idleTcp pending → went ≠ .Nothing →
    iface.egress.InterfaceOf.udp_step isIp driver tcp udp ready.ifaceState now ready.dev ready.sockets =
      ok (went, after.toTuple) →
    ∃ control joined ops,
      TurnStepJoinedByRows driver tcp udp now before.concrete.ifaceState before.concrete.dev
        before.concrete.sockets before.control before.joined went ops
        after.ifaceState after.dev after.sockets control joined

/-- Keep the layer and scheduler invariant at the returned point of
each matched UDP step. -/
abbrev UdpMatchPreserves (before : Point) (inv : Point → Prop) : Prop :=
  ∀ {after : State} {went : iface.Went} {ops : List (FrameOp D)} {control joined},
    TurnStepJoinedByRows driver tcp udp now before.concrete.ifaceState before.concrete.dev
      before.concrete.sockets before.control before.joined went ops
      after.ifaceState after.dev after.sockets control joined →
    inv ⟨after, control, joined⟩

private theorem udp_lower_prepare_by_rows {before : Point} {ready : State}
    {pending : layer.Pending (Frame U32)}
    (related : RelatedByRows TcpRows before.concrete.ifaceState before.concrete.sockets
      before.control before.joined)
    (clock : ready.ifaceState.stack.last_now = before.concrete.ifaceState.stack.last_now)
    (read : chainPrepare R MB (joinedView before.concrete.ifaceState before.concrete.sockets before.control).lower
      ready.ifaceState.stack.last_now =
        ok (none, ⟨ready.ifaceState.stack.link, ready.ifaceState.stack.ip, pending⟩)) :
    chainPrepare R MB before.joined.lower before.concrete.ifaceState.stack.last_now =
      ok (none, ⟨ready.ifaceState.stack.link, ready.ifaceState.stack.ip, pending⟩) := by
  rw [congrArg (fun joined : Layers => joined.lower) related.2, ← clock]
  exact read

/-- When UDP is preferred, only its initial prepare is needed. If the
whole leg ends quietly, TCP must also have been skipped in this round. -/
theorem udp_step_replay_preferred
    {Q A : Type} {api : Api Layers Q A} {inv : Point → Prop}
    {isIp due : Bool} {before : Point} {ready : State} {pending : layer.Pending (Frame U32)}
    (rows : RowsLawful TcpRows)
    (related : RelatedByRows TcpRows before.concrete.ifaceState before.concrete.sockets
      before.control before.joined)
    (start : UdpLowerStart before ready pending)
    (preferred : ready.ifaceState.stack.turn = .Second)
    (quiet : due = false → before.concrete.sockets.tcp.host.prepared = .Nothing ∧
      TcpQuietReason Tcp before.concrete.sockets.tcp.host before.concrete.ifaceState.stack.last_now)
    (matchActive : UdpActiveMatch (driver := driver) (now := now) (tcp := tcp) (udp := udp) isIp before)
    (keep : UdpMatchPreserves (driver := driver) (now := now) (tcp := tcp) (udp := udp) before inv) :
    UdpStepReplay (driver := driver) (now := now) (tcp := tcp) (udp := udp) api inv isIp due before ready := by
  refine UdpStepReplay.of_matches (fun active ran => matchActive (start.preferred_udp preferred) active ran) ?_ keep
  intro after noDue returned
  obtain ⟨noReservation, quietTcp⟩ := quiet noDue
  exact udp_nothing_reaches_of_skipped_tcp rows related
    (udp_lower_prepare_by_rows related start.clock start.lower) start.turn start.clock start.device
    start.sockets noReservation quietTcp returned

/-- Match UDP after a skipped TCP-preferred turn. The synthetic quiet
TCP prepare is used only by the join and the actual native table is
restored by row agreement. -/
theorem udp_step_replay_skipped_tcp
    {Q A : Type} {api : Api Layers Q A} {inv : Point → Prop}
    {isIp : Bool} {before : Point} {ready : State} {pending : layer.Pending (Frame U32)}
    (rows : RowsLawful TcpRows)
    (related : RelatedByRows TcpRows before.concrete.ifaceState before.concrete.sockets
      before.control before.joined)
    (start : UdpLowerStart before ready pending)
    (first : ready.ifaceState.stack.turn = .First)
    (noReservation : before.concrete.sockets.tcp.host.prepared = .Nothing)
    (quiet : TcpQuietReason Tcp before.concrete.sockets.tcp.host before.concrete.ifaceState.stack.last_now)
    (matchActive : UdpActiveMatch (driver := driver) (now := now) (tcp := tcp) (udp := udp) isIp before)
    (keep : UdpMatchPreserves (driver := driver) (now := now) (tcp := tcp) (udp := udp) before inv) :
    UdpStepReplay (driver := driver) (now := now) (tcp := tcp) (udp := udp) api inv isIp false before ready := by
  obtain ⟨_, agrees, prepared⟩ := start.skipped_tcp first rows noReservation quiet
  refine UdpStepReplay.of_matches ?_ ?_ keep
  · intro after went active returned
    refine udp_active_step_with_skipped_tcp active agrees returned ?_
    intro replayed ran
    exact matchActive prepared active ran
  · intro after _ returned
    exact udp_nothing_reaches_of_skipped_tcp rows related
      (udp_lower_prepare_by_rows related start.clock start.lower) start.turn start.clock start.device
      start.sockets noReservation quiet returned

/-- Match UDP after an actual idle TCP prepare and egress writeback. -/
theorem udp_step_replay_idle_tcp
    {Q A : Type} {api : Api Layers Q A} {inv : Point → Prop}
    {isIp : Bool} {before : Point} {ready : State} {pending : layer.Pending (Frame U32)}
    {idleTcp : fictionet_layer_tcp.Tcp TM B G C O}
    (rows : RowsLawful TcpRows)
    (related : RelatedByRows TcpRows before.concrete.ifaceState before.concrete.sockets
      before.control before.joined)
    (start : UdpPrepareStart (tcp := tcp) before ready idleTcp pending)
    (first : ready.ifaceState.stack.turn = .First)
    (matchActive : UdpActiveMatch (driver := driver) (now := now) (tcp := tcp) (udp := udp) isIp before)
    (keep : UdpMatchPreserves (driver := driver) (now := now) (tcp := tcp) (udp := udp) before inv) :
    UdpStepReplay (driver := driver) (now := now) (tcp := tcp) (udp := udp) api inv isIp false before ready := by
  refine UdpStepReplay.of_matches (fun active ran => matchActive start active ran) ?_ keep
  intro after _ returned
  have loaded := start.tcpWritten
  simp only [first, tcp_after_preference] at loaded
  have prepared := start.tcpIdle first
  rw [start.clock] at prepared
  exact udp_nothing_reaches_after_idle_tcp rows related
    (udp_lower_prepare_by_rows related start.clock start.lower) start.turn start.clock start.device
    start.udpSame (by simpa only [loaded] using prepared) returned

/-- Read TCP's quiet prepare from its observed ineligibility and the
native cache. UDP eligibility is independent of this implication. -/
theorem tcp_quiet_of_not_due {ready : State} {due waits udpEmpty tcpIdle : Bool}
    (eligibility : EgressEligibility tcp udp ready udpEmpty tcpIdle due waits)
    (cached : TcpDueCacheOk tcp ready.sockets.tcp ready.ifaceState.stack.last_now)
    (skip : tcpIdle = true → ready.ifaceState.stack.last_now < ready.sockets.tcp.due_at)
    (notDue : due = false) :
    ready.sockets.tcp.host.prepared = .Nothing ∧
    TcpQuietReason Tcp ready.sockets.tcp.host ready.ifaceState.stack.last_now := by
  have future : ready.ifaceState.stack.last_now < ready.sockets.tcp.due_at := by
    cases tcpIdle with
    | true => exact skip rfl
    | false =>
      have run := eligibility.tcpDue
      simp only [Bool.false_eq_true, ↓reduceIte, notDue, sockets.tcp.TcpSockets.egress_due,
        ok.injEq, decide_eq_false_iff_not, not_le] at run
      exact run
  rcases cached with due | ⟨_, reservation, _, reason⟩
  · exact (not_lt_of_ge due future).elim
  · exact ⟨reservation, reason⟩

/-- Select the correct prepare pairing for a first UDP step. The native
TCP guard is evaluated on the ready point, whose socket state and clock
agree with the earlier reachable point. -/
theorem udp_step_replay_selected
    {Q A : Type} {api : Api Layers Q A} {inv : Point → Prop}
    {isIp due : Bool} {before : Point} {ready : State} {pending : layer.Pending (Frame U32)}
    (rows : RowsLawful TcpRows)
    (related : RelatedByRows TcpRows before.concrete.ifaceState before.concrete.sockets
      before.control before.joined)
    (start : UdpLowerStart before ready pending)
    (selected : ready.ifaceState.stack.turn = .Second ∨ due = false)
    (quiet : due = false → ready.sockets.tcp.host.prepared = .Nothing ∧
      TcpQuietReason Tcp ready.sockets.tcp.host ready.ifaceState.stack.last_now)
    (matchActive : UdpActiveMatch (driver := driver) (now := now) (tcp := tcp) (udp := udp) isIp before)
    (keep : UdpMatchPreserves (driver := driver) (now := now) (tcp := tcp) (udp := udp) before inv) :
    UdpStepReplay (driver := driver) (now := now) (tcp := tcp) (udp := udp) api inv isIp due before ready := by
  have quietBefore (notDue : due = false) : before.concrete.sockets.tcp.host.prepared = .Nothing ∧
      TcpQuietReason Tcp before.concrete.sockets.tcp.host before.concrete.ifaceState.stack.last_now := by
    simpa only [start.clock, start.sockets] using quiet notDue
  cases turn : ready.ifaceState.stack.turn with
  | Second =>
    intro after went eligible returned
    exact udp_step_replay_preferred (api := api) rows related start turn
      quietBefore matchActive keep eligible returned
  | First =>
    have notDue : due = false := selected.resolve_left (fun second => by rw [turn] at second; cases second)
    obtain ⟨noReservation, reason⟩ := quietBefore notDue
    subst due
    exact fun {after went} => udp_step_replay_skipped_tcp (api := api) rows related start turn
      noReservation reason matchActive keep (after := after) (went := went)

/-- Build a selected UDP start from either scheduler cursor using the
native TCP quiet guard only when the selected branch needs it. -/
theorem udp_turn_start_of_selected
    {Q A : Type} {api : Api Layers Q A} {initial : Layers} {inv : Point → Prop}
    {isIp due : Bool} {dev0 : D} {ready : State}
    (tcpSpec : TcpEgressTurnSpec driver now tcp udp isIp api initial inv)
    (cursor : EgressCursor driver now tcp udp api initial inv dev0 ready)
    (selected : ready.ifaceState.stack.turn = .Second ∨ due = false)
    (quiet : due = false → ready.sockets.tcp.host.prepared = .Nothing ∧
      TcpQuietReason Tcp ready.sockets.tcp.host ready.ifaceState.stack.last_now)
    (matchActive : ∀ before : Point, inv before →
      UdpActiveMatch (driver := driver) (now := now) (tcp := tcp) (udp := udp) isIp before)
    (keep : ∀ before : Point, inv before →
      UdpMatchPreserves (driver := driver) (now := now) (tcp := tcp) (udp := udp) before inv) :
    UdpTurnStart (driver := driver) (now := now) (tcp := tcp) (udp := udp)
      api initial inv isIp due dev0 ready := by
  apply udp_turn_start_of_cursor cursor
  · intro before same live
    subst ready
    obtain ⟨_, lower⟩ := tcpSpec.exactLowerQuiet before live
    exact udp_step_replay_selected tcpSpec.rowsLaw (tcpSpec.invRelated before live)
      (UdpLowerStart.of_exact lower) selected quiet (matchActive before live) (keep before live)
  · intro before post same live postLive idle socketsEq ifaceEq
    subst ready
    have related := tcpSpec.invRelated before live
    have lower := UdpLowerStart.of_idle related (tcpSpec.invRelated post postLive) idle socketsEq ifaceEq
    exact fun {after went} => udp_step_replay_selected (api := api) tcpSpec.rowsLaw related lower
      selected quiet (matchActive before live) (keep before live) (after := after) (went := went)

/-- Replay the UDP fallback at the exact point left by TCP, or consume
the idle TCP writeback together with UDP's first prepare. -/
theorem udp_turn_start_of_tcp_fallback
    {Q A : Type} {api : Api Layers Q A} {initial : Layers} {inv : Point → Prop}
    {isIp : Bool} {dev0 : D} {ready mid : State}
    (tcpSpec : TcpEgressTurnSpec driver now tcp udp isIp api initial inv)
    (first : ready.ifaceState.stack.turn = .First)
    (handoff : TcpFirstNothingFallback driver now tcp udp api initial inv dev0 ready mid)
    (afterSend : ∀ point : Point, inv point → point.concrete.ifaceState.stack.last_now < point.concrete.sockets.tcp.due_at →
      UdpStepReplay (driver := driver) (now := now) (tcp := tcp) (udp := udp)
        api inv isIp false point point.concrete)
    (matchActive : ∀ before : Point, inv before →
      UdpActiveMatch (driver := driver) (now := now) (tcp := tcp) (udp := udp) isIp before)
    (keep : ∀ before : Point, inv before →
      UdpMatchPreserves (driver := driver) (now := now) (tcp := tcp) (udp := udp) before inv) :
    UdpTurnStart (driver := driver) (now := now) (tcp := tcp) (udp := udp)
      api initial inv isIp false dev0 mid := by
  cases handoff with
  | @afterSent point ops same reach tx future live =>
    subst mid
    exact ⟨point, ops, rfl, reach, tx, afterSend point live future⟩
  | afterIdle cursor idleTcp done same =>
    subst mid
    cases cursor with
    | @exact point ops reach tx live =>
      obtain ⟨_, lower⟩ := tcpSpec.exactLowerQuiet point live
      have prepared := UdpPrepareStart.of_exact_idle_tcp first idleTcp done lower
      exact ⟨point, ops, rfl, reach, tx, udp_step_replay_idle_tcp tcpSpec.rowsLaw
        (tcpSpec.invRelated point live) prepared first (matchActive point live) (keep point live)⟩
    | @afterLowerIdle before post ops reach tx idle socketsEq ifaceEq live postLive =>
      have related := tcpSpec.invRelated before live
      have prepared := UdpPrepareStart.of_lower_idle_tcp related (tcpSpec.invRelated post postLive)
        idle socketsEq ifaceEq first idleTcp done
      exact ⟨before, ops, prepared.clock, reach, prepared.device ▸ tx, udp_step_replay_idle_tcp
        tcpSpec.rowsLaw related prepared first (matchActive before live) (keep before live)⟩

#print axioms udp_step_replay_preferred
#print axioms udp_step_replay_skipped_tcp
#print axioms udp_step_replay_idle_tcp
#print axioms tcp_quiet_of_not_due
#print axioms udp_turn_start_of_selected
#print axioms udp_turn_start_of_tcp_fallback

end StackGlue.Poll
