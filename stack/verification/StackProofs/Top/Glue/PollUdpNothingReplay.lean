import StackProofs.Top.Glue.PollTurnIdleFrame
import StackProofs.Top.Glue.PollCachedGuards
import StackProofs.Top.Glue.PollUdpTurn

/-! The UDP prepare in a native idle step may write its selection even
when the preceding cached guard skipped TCP. -/

open Aeneas Aeneas.Std Result fictionet_stack
open Machines.Storage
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

#print axioms udp_nothing_after_idle_lower_with_skipped_tcp

end StackGlue.Poll
