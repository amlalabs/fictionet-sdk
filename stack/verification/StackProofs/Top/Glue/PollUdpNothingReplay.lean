import StackProofs.Top.Glue.PollTurnIdleFrame
import StackProofs.Top.Glue.PollCachedGuards
import StackProofs.Top.Glue.PollTcpFallbackPrep

/-! The UDP prepare in a native idle step may write its selection even
when the preceding cached guard skipped TCP. -/

open Aeneas Aeneas.Std Result fictionet_stack
open Machines.Calls Machines.Storage
open StackDriven.Prepare (chainPrepare)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D} {now : time.Instant}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "Point" => EgressPoint R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Layers" => Joined R MB TM UM B G C O U P Rows Addr
local notation "Tcp" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "Udp" => udp.fictionet_layer_udpmemoryMemoryInst
local notation "TcpRows" => tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

/-- Consume an idle lower prepare and an actual idle UDP prepare while
keeping the skipped TCP state by rows. -/
theorem udp_nothing_after_idle_lower_with_skipped_tcp
    (isIp : Bool) {before ready : Point} {next : fictionet_layer_udp.Udp UM U P Rows Addr}
    (rows : RowsLawful TcpRows)
    (beforeRelated : RelatedByRows TcpRows before.concrete.ifaceState before.concrete.sockets
      before.control before.joined)
    (readyRelated : RelatedByRows TcpRows ready.concrete.ifaceState ready.concrete.sockets
      ready.control ready.joined)
    (idle : LowerCall driver now Tcp Udp before .Nothing none ready)
    (socketsEq : ready.concrete.sockets = before.concrete.sockets)
    (noReservation : before.concrete.sockets.tcp.host.prepared = .Nothing)
    (tcpQuiet : TcpQuietReason Tcp before.concrete.sockets.tcp.host before.concrete.ifaceState.stack.last_now)
    (udpIdle : (udpLayer Udp).prepare ready.concrete.sockets.udp.udp
      ready.concrete.ifaceState.stack.last_now = ok (none, next)) :
    let after := { ready.concrete with
      sockets := { ready.concrete.sockets with udp := { ready.concrete.sockets.udp with udp := next } } }
    iface.egress.InterfaceOf.udp_step isIp driver tcp udp ready.concrete.ifaceState now
      ready.concrete.dev ready.concrete.sockets = ok (.Nothing, after.toTuple) ∧
    ∃ control joined,
      TurnStepJoinedByRows driver tcp udp now before.concrete.ifaceState before.concrete.dev
        before.concrete.sockets before.control before.joined .Nothing []
        after.ifaceState after.dev after.sockets control joined := by
  obtain ⟨turn, clock, device, prepared⟩ := idle_lower_prepare_receipts beforeRelated readyRelated idle
  have lower : chainPrepare R MB before.joined.lower before.concrete.ifaceState.stack.last_now =
      ok (none, ⟨ready.concrete.ifaceState.stack.link, ready.concrete.ifaceState.stack.ip,
        ready.control.networkPending⟩) := by
    rw [congrArg (fun state : Layers => state.lower) beforeRelated.2, ← clock]
    exact prepared
  have udpBefore := udpIdle
  rw [socketsEq, clock] at udpBefore
  obtain ⟨joined, prep, kept⟩ :=
    prepare_after_quiet_tcp rows beforeRelated lower turn noReservation tcpQuiet udpBefore
  refine ⟨udp_step_nothing_eq driver tcp udp isIp _ _ now _ next udpIdle,
    { before.control with networkPending := ready.control.networkPending, transportPending := .Nothing },
    joined, ?_⟩
  rw [device]
  exact .nothingJoined beforeRelated prep (by simpa only [socketsEq] using kept) rfl

/-- Finish an actual idle UDP step when TCP was skipped. The lower
prepare may be the one native egress ran before scheduling the turn. -/
theorem udp_nothing_reaches_of_skipped_tcp
    {Q A : Type} {api : Api Layers Q A}
    {isIp : Bool} {before : Point}
    {ready after : EgressState R MB D TM UM TE UE B G C O U P Rows Addr}
    {pending : fictionet_core.layer.Pending (fictionet_interface_packets.Frame U32)}
    (rows : RowsLawful TcpRows)
    (related : RelatedByRows TcpRows before.concrete.ifaceState before.concrete.sockets
      before.control before.joined)
    (lower : chainPrepare R MB before.joined.lower before.concrete.ifaceState.stack.last_now =
      ok (none, ⟨ready.ifaceState.stack.link, ready.ifaceState.stack.ip, pending⟩))
    (turn : ready.ifaceState.stack.turn = before.concrete.ifaceState.stack.turn)
    (clock : ready.ifaceState.stack.last_now = before.concrete.ifaceState.stack.last_now)
    (device : ready.dev = before.concrete.dev)
    (socketsEq : ready.sockets = before.concrete.sockets)
    (noReservation : before.concrete.sockets.tcp.host.prepared = .Nothing)
    (quiet : TcpQuietReason Tcp before.concrete.sockets.tcp.host before.concrete.ifaceState.stack.last_now)
    (ran : iface.egress.InterfaceOf.udp_step isIp driver tcp udp ready.ifaceState
      now ready.dev ready.sockets = ok (.Nothing, after.toTuple)) :
    ∃ control joined,
      PollReach tcp udp api before.joined joined ∧
      TurnStepJoinedByRows driver tcp udp now before.concrete.ifaceState before.concrete.dev
        before.concrete.sockets before.control before.joined .Nothing []
        after.ifaceState after.dev after.sockets control joined := by
  obtain ⟨s, dev, next, idle, written⟩ := udp_step_nothing_inv ran
  rw [clock, socketsEq] at idle
  obtain ⟨joined, prepared, kept⟩ :=
    prepare_after_quiet_tcp rows related lower turn noReservation quiet idle
  rw [s, written, socketsEq, dev, device]
  exact ⟨_, joined, Reach.prepare Reach.start prepared,
    .nothingJoined related prepared kept rfl⟩

/-- When TCP actually ran its idle prepare, keep that writeback together
with the actual terminal UDP writeback in the joined prepare. -/
theorem udp_nothing_reaches_after_idle_tcp
    {Q A : Type} {api : Api Layers Q A}
    {isIp : Bool} {before : Point}
    {ready after : EgressState R MB D TM UM TE UE B G C O U P Rows Addr}
    {pending : fictionet_core.layer.Pending (fictionet_interface_packets.Frame U32)}
    (rows : RowsLawful TcpRows)
    (related : RelatedByRows TcpRows before.concrete.ifaceState before.concrete.sockets
      before.control before.joined)
    (lower : chainPrepare R MB before.joined.lower before.concrete.ifaceState.stack.last_now =
      ok (none, ⟨ready.ifaceState.stack.link, ready.ifaceState.stack.ip, pending⟩))
    (turn : ready.ifaceState.stack.turn = before.concrete.ifaceState.stack.turn)
    (clock : ready.ifaceState.stack.last_now = before.concrete.ifaceState.stack.last_now)
    (device : ready.dev = before.concrete.dev)
    (udpSame : ready.sockets.udp.udp = before.concrete.sockets.udp.udp)
    (tcpIdle : (tcpLayer Tcp).prepare before.concrete.sockets.tcp.host
      before.concrete.ifaceState.stack.last_now = ok (none, ready.sockets.tcp.host))
    (ran : iface.egress.InterfaceOf.udp_step isIp driver tcp udp ready.ifaceState
      now ready.dev ready.sockets = ok (.Nothing, after.toTuple)) :
    ∃ control joined,
      PollReach tcp udp api before.joined joined ∧
      TurnStepJoinedByRows driver tcp udp now before.concrete.ifaceState before.concrete.dev
        before.concrete.sockets before.control before.joined .Nothing []
        after.ifaceState after.dev after.sockets control joined := by
  obtain ⟨s, dev, next, idle, written⟩ := udp_step_nothing_inv ran
  let out : Point := ⟨after, { before.control with networkPending := pending }, before.joined⟩
  have outLower : chainPrepare R MB before.joined.lower before.concrete.ifaceState.stack.last_now =
      ok (none, ⟨out.concrete.ifaceState.stack.link, out.concrete.ifaceState.stack.ip,
        out.control.networkPending⟩) := by simpa only [out, s] using lower
  have outTurn : out.concrete.ifaceState.stack.turn = before.concrete.ifaceState.stack.turn := by
    simpa only [out, s] using turn
  have outTcp : (tcpLayer Tcp).prepare before.concrete.sockets.tcp.host
      before.concrete.ifaceState.stack.last_now = ok (none, out.concrete.sockets.tcp.host) := by
    simpa only [out, written] using tcpIdle
  have outUdp : (udpLayer Udp).prepare before.concrete.sockets.udp.udp
      before.concrete.ifaceState.stack.last_now = ok (none, out.concrete.sockets.udp.udp) := by
    simpa only [out, written, udpSame, clock] using idle
  obtain ⟨joined, prepared, kept⟩ :=
    egress_complete_idle_pair rows related outLower outTurn outTcp outUdp
  rw [dev, device]
  exact ⟨_, joined, Reach.prepare Reach.start prepared,
    .nothingJoined related prepared kept rfl⟩

#print axioms udp_nothing_after_idle_lower_with_skipped_tcp
#print axioms udp_nothing_reaches_of_skipped_tcp
#print axioms udp_nothing_reaches_after_idle_tcp

end StackGlue.Poll
