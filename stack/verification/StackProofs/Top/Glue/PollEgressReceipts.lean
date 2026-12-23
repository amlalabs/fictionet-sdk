import StackProofs.Top.Glue.PollCachedGuards
import StackProofs.Top.Glue.PollEntryPrefixPull
import StackProofs.Top.Glue.PollHistoryAssemblyCore

/-! Receipts for the native egress actions between transport turns. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines.Calls Machines.Storage
open StackDriven.Prepare (networkTakes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D} {now : time.Instant}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "Point" => EgressPoint R MB D TM UM TE UE B G C O U P Rows Addr
local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Layers" => Joined R MB TM UM B G C O U P Rows Addr
local notation "UdpSockets" => sockets.udp.UdpSockets UM UE U P Rows Addr
local notation "Tcp" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "Udp" => udp.fictionet_layer_udpmemoryMemoryInst
local notation "rowOps" => tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

private abbrev EgressRelated (point : Point) :=
  RelatedByRows rowOps point.concrete.ifaceState point.concrete.sockets point.control point.joined

/-- Writing the scheduler's TCP timestamp does not advance the layer's clock. -/
theorem set_tcp_now_keeps_related {point : Point} (related : EgressRelated (tcp := tcp) point) :
    EgressRelated (tcp := tcp)
      { point with concrete := { point.concrete with sockets := { point.concrete.sockets with
        tcp := { point.concrete.sockets.tcp with now := point.concrete.ifaceState.stack.last_now } } } } :=
  related

/-- A UDP retry drain advances only the UDP state and keeps the native
socket writeback. Neither the joined TCP table nor the lower reservation
changes while the earlier layers have no report to deliver. -/
theorem egress_udp_pull_all_reaches {Q A : Type} {api : Api Layers Q A}
    {point : Point} {nextUdp : UdpSockets}
    (related : EgressRelated (tcp := tcp) point)
    (networkIdle : (networkTakes R MB).pull point.joined.lower point.concrete.ifaceState.stack.last_now =
      ok (.Nothing, point.joined.lower))
    (tcpIdle : point.concrete.sockets.tcp.host.reports_owed = false)
    {handed : Bool} (pull : sockets.udp.UdpSockets.pull_all udp point.concrete.sockets.udp
      point.concrete.ifaceState.stack.last_now = ok (handed, nextUdp)) :
    let next : Point := ⟨{ point.concrete with sockets := { point.concrete.sockets with udp := nextUdp } },
      point.control, { point.joined with upper := { point.joined.upper with second := nextUdp.udp } }⟩
    PollReach tcp udp api point.joined next.joined ∧ EgressRelated (tcp := tcp) next := by
  obtain ⟨trace, _⟩ := udp_pull_all_to_run udp pull
  have udpEq : point.joined.upper.second = point.concrete.sockets.udp.udp :=
    congrArg (fun j : Layers => j.upper.second) related.2
  have reportsEq : point.joined.upper.first.reports_owed = point.concrete.sockets.tcp.host.reports_owed :=
    congrArg (fun j : Layers => j.upper.first.reports_owed) related.2
  rw [← udpEq] at trace
  refine ⟨udp_pull_run_reaches tcp udp .start networkIdle (reportsEq.trans tcpIdle) trace, related.1, ?_⟩
  exact congrArg (fun j : Layers => { j with upper := { j.upper with second := nextUdp.udp } }) related.2

/-- The UDP retry drain can be replayed before an idle lower prepare. The
lower prepare and the drain keep each other's writes. -/
theorem egress_udp_pull_after_idle {Q A : Type} {api : Api Layers Q A}
    {pre post : Point} {nextUdp : UdpSockets}
    (idle : LowerCall driver now Tcp Udp pre .Nothing none post)
    (socketsEq : post.concrete.sockets = pre.concrete.sockets)
    (preRelated : EgressRelated (tcp := tcp) pre)
    (postRelated : EgressRelated (tcp := tcp) post)
    (networkIdle : (networkTakes R MB).pull pre.joined.lower pre.concrete.ifaceState.stack.last_now =
      ok (.Nothing, pre.joined.lower))
    (tcpIdle : pre.concrete.sockets.tcp.host.reports_owed = false)
    {handed : Bool} (pull : sockets.udp.UdpSockets.pull_all udp post.concrete.sockets.udp
      post.concrete.ifaceState.stack.last_now = ok (handed, nextUdp)) :
    ∃ pre' post',
      PollReach tcp udp api pre.joined pre'.joined ∧
      LowerCall driver now Tcp Udp pre' .Nothing none post' ∧
      pre'.concrete = { pre.concrete with sockets := { pre.concrete.sockets with udp := nextUdp } } ∧
      post'.concrete = { post.concrete with sockets := { post.concrete.sockets with udp := nextUdp } } ∧
      post'.concrete.sockets = pre'.concrete.sockets ∧
      EgressRelated (tcp := tcp) pre' ∧ EgressRelated (tcp := tcp) post' := by
  have upperEq : post.joined.upper = pre.joined.upper := by
    cases idle with
    | idle _ _ upper _ _ => exact upper
  rw [socketsEq, idle.idle_keeps_last_now] at pull
  obtain ⟨reached, preKept⟩ := egress_udp_pull_all_reaches (api := api) preRelated networkIdle tcpIdle pull
  let keptUpper : TransportPair TM UM B G C O U P Rows Addr := { pre.joined.upper with second := nextUdp.udp }
  let pre' : Point := ⟨{ pre.concrete with sockets := { pre.concrete.sockets with udp := nextUdp } },
    pre.control, { pre.joined with upper := keptUpper }⟩
  let post' : Point := ⟨{ post.concrete with sockets := { post.concrete.sockets with udp := nextUdp } },
    post.control, { post.joined with upper := keptUpper }⟩
  have idle' : LowerCall driver now Tcp Udp pre' .Nothing none post' := by
    simpa only [pre', post', socketsEq] using
      idle.idle_mapUpper { pre.concrete.sockets with udp := nextUdp } keptUpper
  have postKept : EgressRelated (tcp := tcp) post' := by
    unfold EgressRelated RelatedByRows
    dsimp only [post', keptUpper]
    rw [← upperEq]
    exact ⟨postRelated.1,
      congrArg (fun joined : Layers =>
        (show Layers from { joined with upper := { joined.upper with second := nextUdp.udp } })) postRelated.2⟩
  exact ⟨pre', post', reached, idle', rfl, rfl, by simp only [pre', post', socketsEq], preKept, postKept⟩

/-- The quiet branch has both eligibility checks false. A skipped check
records its cache flag, while a performed check records its actual result. -/
theorem egress_quiet_guards {ready : State} {udpEmpty tcpIdle due waits : Bool}
    (eligibility : EgressEligibility tcp udp ready udpEmpty tcpIdle due waits)
    (quiet : (due || waits) = false) :
    (tcpIdle = true ∨ ready.ifaceState.stack.last_now < ready.sockets.tcp.due_at) ∧
    (udpEmpty = true ∨ ready.sockets.udp.udp.send_error.isSome = true ∨
      sockets.udp.UdpSockets.waiting udp ready.sockets.udp = ok false) := by
  have dueFalse : due = false := by cases due <;> simp_all only [Bool.true_or, Bool.true_eq_false]
  have waitsFalse : waits = false := by simpa only [dueFalse, Bool.false_or] using quiet
  constructor
  · cases tcpIdle with
    | true => exact .inl rfl
    | false =>
      have dueRun := eligibility.tcpDue
      simp only [Bool.false_eq_true, ↓reduceIte, dueFalse, sockets.tcp.TcpSockets.egress_due,
        ok.injEq, decide_eq_false_iff_not, not_le] at dueRun
      exact .inr dueRun
  · cases udpEmpty with
    | true => exact .inl rfl
    | false =>
      cases hErr : ready.sockets.udp.udp.send_error with
      | some _ => exact .inr (.inl (by simp only [Option.isSome_some]))
      | none =>
        have waitingRun := eligibility.udpWaiting
        simp only [Bool.false_eq_true, ↓reduceIte, waitsFalse, hErr, core.option.Option.is_none,
          Option.isNone_none] at waitingRun
        exact .inr (.inr waitingRun)

/-- Close a quiet round after an idle lower step by completing the joined
prepare. The UDP prepare's empty reservation is already in the native state. -/
theorem egress_quiet_after_lower_idle {Q A : Type} {api : Api Layers Q A} {initial : Layers}
    {pre post : Point}
    (rowsLaw : RowsLawful rowOps)
    (reached : PollReach tcp udp api initial pre.joined)
    (idle : LowerCall driver now Tcp Udp pre .Nothing none post)
    (socketsEq : post.concrete.sockets = pre.concrete.sockets)
    (preRelated : EgressRelated (tcp := tcp) pre)
    (postRelated : EgressRelated (tcp := tcp) post)
    (tcpReservation : pre.concrete.sockets.tcp.host.prepared = .Nothing)
    (tcpQuiet : TcpQuietReason Tcp pre.concrete.sockets.tcp.host pre.concrete.ifaceState.stack.last_now)
    (udpIdle : (udpLayer Udp).prepare pre.concrete.sockets.udp.udp pre.concrete.ifaceState.stack.last_now =
      ok (none, pre.concrete.sockets.udp.udp)) :
    ∃ joined,
      PollReach tcp udp api initial joined ∧
      RelatedByRows rowOps post.concrete.ifaceState post.concrete.sockets
        { pre.control with networkPending := post.control.networkPending, transportPending := .Nothing }
        joined := by
  cases idle with
  | idle _ prepared upper _ _ =>
    have nextLower := congrArg (fun state : Layers => state.lower) postRelated.2
    rw [nextLower] at prepared
    have turn := congrArg (fun pair => pair.turn) upper
    rw [congrArg (fun state : Layers => state.upper.turn) postRelated.2,
      congrArg (fun state : Layers => state.upper.turn) preRelated.2] at turn
    obtain ⟨joined, prepare, kept⟩ := prepare_after_quiet_tcp rowsLaw preRelated
      prepared turn tcpReservation tcpQuiet udpIdle
    refine ⟨joined, Reach.prepare reached prepare, ?_⟩
    rw [socketsEq]
    cases pre
    exact kept

#print axioms set_tcp_now_keeps_related
#print axioms egress_udp_pull_all_reaches
#print axioms egress_udp_pull_after_idle
#print axioms egress_quiet_guards
#print axioms egress_quiet_after_lower_idle

end StackGlue.Poll
