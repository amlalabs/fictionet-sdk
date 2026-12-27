import StackProofs.Top.Glue.PollRelation
import StackProofs.Top.Glue.PollTurnDispatch
import StackProofs.Top.Glue.TransportIdle
import TcpLayer.Top.Calls.QuietPrepare

/-! Join the quiet network and transport prepares when the native poll
skips TCP before its cached row wake. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

open StackDriven.Prepare (chainPrepare ifacePrepare)

variable {R MB : Usize} {TM UM TE UE B G C O U P Rows Addr : Type}

local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "JoinedState" => Joined R MB TM UM B G C O U P Rows Addr

/-- The joined prepare retains all writebacks. On the native side TCP
stays untouched, and its table agrees with the joined table by rows. -/
theorem prepare_after_skipped_tcp
    {tcp : fictionet_layer_tcp.memory.Memory TM B G C O}
    {udp : fictionet_layer_udp.memory.Memory UM U P Rows Addr}
    {before after : iface.InterfaceOf R MB} {sockets : Sockets}
    {control : Control} {joined : JoinedState}
    {wake : U64}
    {nextUdp : fictionet_layer_udp.Udp UM U P Rows Addr}
    {networkPending : layer.Pending (fictionet_interface_packets.Frame U32)}
    (rowsLaw : Machines.Storage.RowsLawful tcp.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (related : RelatedByRows tcp.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst before sockets control joined)
    (lowerIdle : chainPrepare R MB joined.lower before.stack.last_now =
      ok (none, ⟨after.stack.link, after.stack.ip, networkPending⟩))
    (turn : after.stack.turn = before.stack.turn)
    (fast : fictionet_layer_tcp.Tcp.single_row_idle_wake tcp sockets.tcp.host = ok wake)
    (nonzero : wake ≠ 0#u64) (early : before.stack.last_now < wake)
    (hostEarly : sockets.tcp.host.clock < wake) (noReservation : sockets.tcp.host.prepared = .Nothing)
    (udpIdle : (udpLayer udp).prepare sockets.udp.udp before.stack.last_now = ok (none, nextUdp)) :
    ∃ next, ifacePrepare tcp udp R MB joined before.stack.last_now = ok (none, next) ∧
      RelatedByRows tcp.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst after
        { sockets with udp := { sockets.udp with udp := nextUdp } }
        { control with networkPending, transportPending := .Nothing } next := by
  let host : fictionet_layer_tcp.Tcp TM B G C O := { sockets.tcp.host with rows := joined.upper.first.rows }
  have fastJoined : fictionet_layer_tcp.Tcp.single_row_idle_wake tcp host = ok wake := by
    unfold fictionet_layer_tcp.Tcp.single_row_idle_wake at fast ⊢
    simpa only [host, ← related.1.count, ← related.1.row] using fast
  obtain ⟨writtenRows, tcpIdle, same⟩ :=
    TcpTop.single_row_idle_wake_prepare_none tcp rowsLaw host _ _ fastJoined nonzero early hostEarly
  have preserved : ({ host with rows := writtenRows, prepared := .Nothing } : fictionet_layer_tcp.Tcp TM B G C O) =
      { sockets.tcp.host with rows := writtenRows } := by
    simp only [host, noReservation]
  rw [preserved] at tcpIdle
  have lowerState : joined.lower = ⟨before.stack.link, before.stack.ip, control.networkPending⟩ :=
    congrArg (fun state : JoinedState => state.lower) related.2
  rw [lowerState] at lowerIdle
  have idle := (prepare_idle_transports_eq tcp udp before.stack
    { sockets.tcp.host with rows := joined.upper.first.rows } { sockets.tcp.host with rows := writtenRows }
    sockets.udp.udp nextUdp control.holder control.networkPending control.transportPending _
    lowerIdle tcpIdle udpIdle).2.2.2.2
  let next : JoinedState := ⟨⟨after.stack.link, after.stack.ip, networkPending⟩,
    ⟨{ sockets.tcp.host with rows := writtenRows }, fictionet_layer_tcp.PROTOCOL,
      nextUdp, fictionet_layer_udp.PROTOCOL, before.stack.turn, control.holder⟩, .Nothing⟩
  refine ⟨next, ?_, ⟨related.1.trans same, ?_⟩⟩
  · exact (congrArg (fun state => ifacePrepare tcp udp R MB state before.stack.last_now) related.2).trans idle
  · simp only [next, withTcpRows, joinedView, turn]

#print axioms prepare_after_skipped_tcp

end StackGlue.Poll
