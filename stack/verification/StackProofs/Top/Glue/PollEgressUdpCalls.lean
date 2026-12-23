import StackProofs.Top.Glue.PollEgressReceipts
import UdpLayer.Top.Join.ReportPullReadback

/-! Native UDP retry pulls go to UDP without draining TCP's reports. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines.Calls UdpLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D} {now : time.Instant}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "Point" => EgressPoint R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Layers" => Joined R MB TM UM B G C O U P Rows Addr
local notation "UdpSockets" => sockets.udp.UdpSockets UM UE U P Rows Addr
local notation "TcpState" => fictionet_layer_tcp.Tcp TM B G C O
local notation "Tcp" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "Udp" => udp.fictionet_layer_udpmemoryMemoryInst
local notation "rowOps" => tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

/-- Address the retry pull to UDP's own report queue. The caller chooses
TCP's API independently, including the poll's two closing operations. -/
abbrev pollUdpCallsApi (udp : sockets.UdpMemory UM UE U P Rows Addr)
    {Q A : Type} (tcpApi : Api TcpState Q A) :
    Api Layers (layer.Either Q UdpPullCall) (layer.Either A UdpPullAnswer) :=
  let mem := udp.fictionet_layer_udpmemoryMemoryInst
  chainApi (pairApi tcpApi (udpApiWithPull mem (StackDriven.udpApi mem)))

/-- Replaying an addressed UDP pull changes only the UDP half of the join. -/
theorem udp_report_pull_reaches_joined {Q A : Type} {tcpApi : Api TcpState Q A}
    {joined : Layers} {tick : U64} {next : fictionet_layer_udp.Udp UM U P Rows Addr} {report : _}
    (pulled : (udpLayerTakes Udp).pull joined.upper.second tick = ok (report, next)) :
    PollReach tcp udp (pollUdpCallsApi udp tcpApi) joined
      { joined with upper := { joined.upper with second := next } } := by
  refine Reach.call (now := tick) (q := .Second (.inr ())) (x := .Second (.inr report))
    Reach.start trivial ?_
  dsimp only [udpLayerTakes] at pulled
  simp [pollUdpCallsApi, chainApi, pairApi, pulled]

/-- All successful native UDP report pulls replay on the same UDP state.
TCP and the network are untouched, regardless of their owed reports. -/
theorem udp_report_pulls_reach_joined {Q A : Type} {tcpApi : Api TcpState Q A}
    {joined : Layers} {tick : U64} {next : fictionet_layer_udp.Udp UM U P Rows Addr}
    (steps : UdpPullRun Udp tick joined.upper.second next) :
    PollReach tcp udp (pollUdpCallsApi udp tcpApi) joined
      { joined with upper := { joined.upper with second := next } } := by
  generalize origin : joined.upper.second = start at steps
  induction steps generalizing joined with
  | nil pulled =>
    cases origin
    exact udp_report_pull_reaches_joined pulled
  | single pulled =>
    cases origin
    exact udp_report_pull_reaches_joined pulled
  | @cons _ mid _ _ pulled _ ih =>
    cases origin
    let middle : Layers := { joined with upper := { joined.upper with second := mid } }
    exact PollReach.append (udp_report_pull_reaches_joined pulled) (ih (joined := middle) rfl)

/-- A native UDP retry drain has the complete native UDP writeback, with
the exact previous TCP row table and pending reservations. -/
theorem egress_udp_pull_all_reaches_addressed {Q A : Type} {tcpApi : Api TcpState Q A}
    {point : Point} {nextUdp : UdpSockets}
    (related : RelatedByRows rowOps point.concrete.ifaceState point.concrete.sockets point.control point.joined)
    {handed : Bool} (pulled : sockets.udp.UdpSockets.pull_all udp point.concrete.sockets.udp
      point.concrete.ifaceState.stack.last_now = ok (handed, nextUdp)) :
    let next : Point := ⟨{ point.concrete with sockets := { point.concrete.sockets with udp := nextUdp } },
      point.control, { point.joined with upper := { point.joined.upper with second := nextUdp.udp } }⟩
    PollReach tcp udp (pollUdpCallsApi udp tcpApi) point.joined next.joined ∧
      RelatedByRows rowOps next.concrete.ifaceState next.concrete.sockets next.control next.joined := by
  obtain ⟨steps, _⟩ := udp_pull_all_to_run udp pulled
  have same : point.joined.upper.second = point.concrete.sockets.udp.udp :=
    congrArg (fun joined : Layers => joined.upper.second) related.2
  rw [← same] at steps
  refine ⟨udp_report_pulls_reach_joined steps, related.1, ?_⟩
  exact congrArg (fun joined : Layers => { joined with upper := { joined.upper with second := nextUdp.udp } })
    related.2

/-- Commute the addressed UDP drain with the already performed idle
lower prepare, retaining both actual native points and joined writebacks. -/
theorem egress_udp_pull_after_idle_addressed {Q A : Type} {tcpApi : Api TcpState Q A}
    {pre post : Point} {nextUdp : UdpSockets}
    (idle : LowerCall driver now Tcp Udp pre .Nothing none post)
    (socketsEq : post.concrete.sockets = pre.concrete.sockets)
    (preRelated : RelatedByRows rowOps pre.concrete.ifaceState pre.concrete.sockets pre.control pre.joined)
    (postRelated : RelatedByRows rowOps post.concrete.ifaceState post.concrete.sockets post.control post.joined)
    {handed : Bool} (pull : sockets.udp.UdpSockets.pull_all udp post.concrete.sockets.udp
      post.concrete.ifaceState.stack.last_now = ok (handed, nextUdp)) :
    ∃ pre' post',
      PollReach tcp udp (pollUdpCallsApi udp tcpApi) pre.joined pre'.joined ∧
      LowerCall driver now Tcp Udp pre' .Nothing none post' ∧
      pre'.concrete = { pre.concrete with sockets := { pre.concrete.sockets with udp := nextUdp } } ∧
      post'.concrete = { post.concrete with sockets := { post.concrete.sockets with udp := nextUdp } } ∧
      post'.concrete.sockets = pre'.concrete.sockets ∧
      RelatedByRows rowOps pre'.concrete.ifaceState pre'.concrete.sockets pre'.control pre'.joined ∧
      RelatedByRows rowOps post'.concrete.ifaceState post'.concrete.sockets post'.control post'.joined ∧
      pre'.joined.lower = pre.joined.lower ∧ post'.joined.lower = post.joined.lower := by
  have upperEq : post.joined.upper = pre.joined.upper := by
    cases idle with
    | idle _ _ upper _ _ => exact upper
  rw [socketsEq, idle.idle_keeps_last_now] at pull
  obtain ⟨reached, preKept⟩ := egress_udp_pull_all_reaches_addressed (tcpApi := tcpApi)
    preRelated pull
  let keptUpper : TransportPair TM UM B G C O U P Rows Addr := { pre.joined.upper with second := nextUdp.udp }
  let pre' : Point := ⟨{ pre.concrete with sockets := { pre.concrete.sockets with udp := nextUdp } },
    pre.control, { pre.joined with upper := keptUpper }⟩
  let post' : Point := ⟨{ post.concrete with sockets := { post.concrete.sockets with udp := nextUdp } },
    post.control, { post.joined with upper := keptUpper }⟩
  have idle' : LowerCall driver now Tcp Udp pre' .Nothing none post' := by
    simpa only [pre', post', socketsEq] using
      idle.idle_mapUpper { pre.concrete.sockets with udp := nextUdp } keptUpper
  have postKept : RelatedByRows rowOps post'.concrete.ifaceState post'.concrete.sockets post'.control post'.joined := by
    unfold RelatedByRows
    dsimp only [post', keptUpper]
    rw [← upperEq]
    exact ⟨postRelated.1, congrArg (fun joined : Layers =>
      (show Layers from { joined with upper := { joined.upper with second := nextUdp.udp } })) postRelated.2⟩
  exact ⟨pre', post', reached, idle', rfl, rfl, by simp only [pre', post', socketsEq], preKept, postKept, rfl, rfl⟩

#print axioms udp_report_pull_reaches_joined
#print axioms udp_report_pulls_reach_joined
#print axioms egress_udp_pull_all_reaches_addressed
#print axioms egress_udp_pull_after_idle_addressed

end StackGlue.Poll
