import StackProofs.Top.Glue.PollEgressReceipts
import StackProofs.Top.Glue.PollEntryPrefix
import StackProofs.Top.Glue.PollTcpPrepareRows

/-! Live socket and clock facts for the scheduler's quiet branch. -/

open Aeneas Aeneas.Std Result fictionet_stack
open Machines.Calls Machines.Storage
open StackGlue (tcpLayer udpLayer prepare_idle_transports_eq)
open StackDriven.Prepare (chainPrepare ifacePrepare)
open fictionet_core

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D} {now : time.Instant}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Point" => EgressPoint R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Layers" => Joined R MB TM UM B G C O U P Rows Addr
local notation "Tcp" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "Udp" => udp.fictionet_layer_udpmemoryMemoryInst
local notation "rowOps" => tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
local notation "udpRows" => udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst

/-- A native state and its representative in the join, with the concrete
invariants carried by the scheduler. -/
abbrev LiveEgressPoint
    (tcp : sockets.TcpMemory TM TE B G C O) (live : State → Prop) (point : Point) : Prop :=
  RelatedByRows tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
    point.concrete.ifaceState point.concrete.sockets point.control point.joined ∧ live point.concrete

/-- Facts used when a scheduler round skips both transport calls. The flags
come from the queue choice, and the two cache implications refer to this
round's concrete state. -/
structure EgressQuietFacts
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (udpEmpty tcpIdle : Bool) (state : State) : Prop where
  tcpCache : TcpDueCacheOk tcp state.sockets.tcp state.ifaceState.stack.last_now
  skippedTcp : tcpIdle = true → state.ifaceState.stack.last_now < state.sockets.tcp.due_at
  skippedUdp : udpEmpty = true →
    sockets.udp.UdpSockets.waiting udp state.sockets.udp = ok false
  udpCount : ∃ count, udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.count
    state.sockets.udp.udp.rows = ok count
  udpNoNamed : UdpNoNamedEmpty udp state.sockets.udp
  udpDeferred : state.sockets.udp.udp.deferred_at = core.num.U64.MAX ∨
    state.sockets.udp.udp.deferred_at = state.ifaceState.stack.last_now
  udpUnchosen : state.sockets.udp.udp.chosen = core.num.Usize.MAX

/-- The two skipped checks start out sound by the actual queue choice and
the UDP waiting result proved by the entry prefix. -/
theorem egress_entry_skipped_guards
    {input : PollEgressInput R MB D TM UM TE UE B G C O U P Rows Addr}
    {controlStart control : Control} {joined : Layers} {tcpIdle : Bool}
    {live : iface.InterfaceOf R MB →
      sockets.SocketSet TM UM TE B G C O UE U P Rows Addr → Control → Layers → Prop}
    (entry : EgressEntryInv tcp udp live controlStart input control joined)
    (choice : EgressQueueChoice tcp input.state input.udpEmpty tcpIdle) :
    (tcpIdle = true → input.state.ifaceState.stack.last_now < input.state.sockets.tcp.due_at) ∧
    (input.udpEmpty = true → sockets.udp.UdpSockets.waiting udp input.state.sockets.udp = ok false) :=
  ⟨fun idle => (egress_queue_choice_tcp_idle choice idle).2, fun empty => (entry.udpEmptySpec empty).2⟩

/-- Once the native eligibility tests are false, the live cache and
reservation facts give the exact two quiet prepares. -/
theorem egress_quiet_prepares {ready : State} {udpEmpty tcpIdle due waits : Bool}
    (udpRowsLaw : RowsLawful udpRows)
    (facts : EgressQuietFacts tcp udp udpEmpty tcpIdle ready)
    (eligibility : EgressEligibility tcp udp ready udpEmpty tcpIdle due waits)
    (quiet : (due || waits) = false) :
    ready.sockets.tcp.host.prepared = .Nothing ∧
    TcpQuietReason Tcp ready.sockets.tcp.host ready.ifaceState.stack.last_now ∧
    (udpLayer Udp).prepare ready.sockets.udp.udp ready.ifaceState.stack.last_now =
      ok (none, ready.sockets.udp.udp) := by
  obtain ⟨tcpGuard, udpGuard⟩ := egress_quiet_guards eligibility quiet
  have early := tcpGuard.elim facts.skippedTcp id
  have notMay := udpGuard.elim (fun empty => Or.inr (facts.skippedUdp empty)) id
  rcases facts.tcpCache with due | ⟨_, reservation, _, reason⟩
  · exact (not_lt_of_ge due early).elim
  obtain ⟨count, countRead⟩ := facts.udpCount
  have empty := udp_prepare_none_of_not_waits udp udpRowsLaw countRead
    facts.udpNoNamed facts.udpDeferred notMay
  have reset : { ready.sockets.udp.udp with chosen := core.num.Usize.MAX } =
      ready.sockets.udp.udp := by rw [← facts.udpUnchosen]
  exact ⟨reservation, reason, by rwa [reset] at empty⟩

/-- Close the quiet scheduler round using the actual cached guards. An
idle lower prepare already performed by native code is consumed together
with the two transport prepares. The device trace stays in order. -/
theorem egress_quiet_round_with_caches {Q A : Type} {api : Api Layers Q A}
    {initial : Layers} {live : State → Prop} {dev0 : D} {ready : State}
    {udpEmpty tcpIdle due waits : Bool}
    (rowsLaw : RowsLawful rowOps) (udpRowsLaw : RowsLawful udpRows)
    (quietFacts : ∀ state, live state → EgressQuietFacts tcp udp udpEmpty tcpIdle state)
    (cursor : EgressCursor driver now tcp udp api initial (LiveEgressPoint tcp live) dev0 ready)
    (eligibility : EgressEligibility tcp udp ready udpEmpty tcpIdle due waits)
    (quiet : (due || waits) = false) :
    ∃ pt ops,
      pt.concrete = ready ∧ PollReach tcp udp api initial pt.joined ∧
      TxDeviceTrace driver now dev0 ops ready.dev ∧ LiveEgressPoint tcp live pt := by
  cases cursor with
  | exact reach tx livePt => exact ⟨_, _, rfl, reach, tx, livePt⟩
  | @afterLowerIdle pre post ops reach tx idle socketsEq _ preLive postLive =>
    obtain ⟨reservation, tcpQuiet, udpQuiet⟩ :=
      egress_quiet_prepares udpRowsLaw (quietFacts _ postLive.2) eligibility quiet
    rw [socketsEq, idle.idle_keeps_last_now] at tcpQuiet udpQuiet
    rw [socketsEq] at reservation
    obtain ⟨joined, finished, related⟩ := egress_quiet_after_lower_idle rowsLaw reach idle socketsEq
      preLive.1 postLive.1 reservation tcpQuiet udpQuiet
    exact ⟨⟨post.concrete, { pre.control with
      networkPending := post.control.networkPending, transportPending := .Nothing }, joined⟩,
      ops, rfl, finished, tx, related, postLive.2⟩

/-- Complete an idle pair when either native turn performed an actual
prepare. The join retains each transport's complete writeback, with the
TCP prepare replayed on its own row table. -/
theorem egress_complete_idle_pair
    {before after : Point}
    (rowsLaw : RowsLawful rowOps)
    (related : RelatedByRows rowOps before.concrete.ifaceState before.concrete.sockets
      before.control before.joined)
    (lowerIdle : chainPrepare R MB before.joined.lower before.concrete.ifaceState.stack.last_now =
      ok (none, ⟨after.concrete.ifaceState.stack.link, after.concrete.ifaceState.stack.ip,
        after.control.networkPending⟩))
    (turn : after.concrete.ifaceState.stack.turn = before.concrete.ifaceState.stack.turn)
    (tcpIdle : (tcpLayer Tcp).prepare before.concrete.sockets.tcp.host
      before.concrete.ifaceState.stack.last_now = ok (none, after.concrete.sockets.tcp.host))
    (udpIdle : (udpLayer Udp).prepare before.concrete.sockets.udp.udp
      before.concrete.ifaceState.stack.last_now = ok (none, after.concrete.sockets.udp.udp)) :
    ∃ joined, ifacePrepare Tcp Udp R MB before.joined before.concrete.ifaceState.stack.last_now =
      ok (none, joined) ∧
      RelatedByRows rowOps after.concrete.ifaceState after.concrete.sockets
        { before.control with networkPending := after.control.networkPending, transportPending := .Nothing }
        joined := by
  obtain ⟨written, prepared, agrees⟩ := tcp_prepare_rows (tcp := Tcp) rowsLaw related.1 tcpIdle
  have lowerState : before.joined.lower = ⟨before.concrete.ifaceState.stack.link,
      before.concrete.ifaceState.stack.ip, before.control.networkPending⟩ :=
    congrArg (fun joined : Layers => joined.lower) related.2
  rw [lowerState] at lowerIdle
  have idle := (prepare_idle_transports_eq Tcp Udp before.concrete.ifaceState.stack
    { before.concrete.sockets.tcp.host with rows := before.joined.upper.first.rows }
    { after.concrete.sockets.tcp.host with rows := written }
    before.concrete.sockets.udp.udp after.concrete.sockets.udp.udp
    before.control.holder before.control.networkPending before.control.transportPending _
    lowerIdle prepared udpIdle).2.2.2.2
  refine ⟨_, (congrArg (fun joined => ifacePrepare Tcp Udp R MB joined
    before.concrete.ifaceState.stack.last_now) related.2).trans idle, agrees, ?_⟩
  simp only [withTcpRows, joinedView, turn]

/-- Two idle transport writebacks after a native idle lower step advance
the join once, including the earlier lower prepare and both writebacks. -/
theorem egress_idle_pair_after_lower {Q A : Type} {api : Api Layers Q A} {initial : Layers}
    {before lowerOut after : Point}
    (rowsLaw : RowsLawful rowOps)
    (reached : PollReach tcp udp api initial before.joined)
    (lower : LowerCall driver now Tcp Udp before .Nothing none lowerOut)
    (related : RelatedByRows rowOps before.concrete.ifaceState before.concrete.sockets
      before.control before.joined)
    (lowerRelated : RelatedByRows rowOps lowerOut.concrete.ifaceState lowerOut.concrete.sockets
      lowerOut.control lowerOut.joined)
    (ifaceEq : after.concrete.ifaceState = lowerOut.concrete.ifaceState)
    (pendingEq : after.control.networkPending = lowerOut.control.networkPending)
    (tcpIdle : (tcpLayer Tcp).prepare before.concrete.sockets.tcp.host
      before.concrete.ifaceState.stack.last_now = ok (none, after.concrete.sockets.tcp.host))
    (udpIdle : (udpLayer Udp).prepare before.concrete.sockets.udp.udp
      before.concrete.ifaceState.stack.last_now = ok (none, after.concrete.sockets.udp.udp)) :
    ∃ joined, PollReach tcp udp api initial joined ∧
      RelatedByRows rowOps after.concrete.ifaceState after.concrete.sockets
        { before.control with networkPending := after.control.networkPending, transportPending := .Nothing }
        joined := by
  cases lower with
  | idle _ prepared upper _ _ =>
    have lowerState : lowerOut.joined.lower = ⟨lowerOut.concrete.ifaceState.stack.link,
        lowerOut.concrete.ifaceState.stack.ip, lowerOut.control.networkPending⟩ :=
      congrArg (fun joined : Layers => joined.lower) lowerRelated.2
    rw [lowerState, ← ifaceEq, ← pendingEq] at prepared
    have oldTurn : before.joined.upper.turn = before.concrete.ifaceState.stack.turn :=
      congrArg (fun joined : Layers => joined.upper.turn) related.2
    have lowerTurn : lowerOut.joined.upper.turn = lowerOut.concrete.ifaceState.stack.turn :=
      congrArg (fun joined : Layers => joined.upper.turn) lowerRelated.2
    have turn := (congrArg (fun s : iface.InterfaceOf R MB => s.stack.turn) ifaceEq).trans
      (lowerTurn.symm.trans ((congrArg (fun pair => pair.turn) upper).trans oldTurn))
    obtain ⟨joined, prepare, kept⟩ := egress_complete_idle_pair (after := after)
      rowsLaw related prepared turn tcpIdle udpIdle
    exact ⟨joined, Reach.prepare reached prepare, kept⟩

#print axioms egress_entry_skipped_guards
#print axioms egress_quiet_prepares
#print axioms egress_quiet_round_with_caches
#print axioms egress_complete_idle_pair
#print axioms egress_idle_pair_after_lower

end StackGlue.Poll
