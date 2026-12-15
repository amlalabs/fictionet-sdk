import StackProofs.Top.Glue.PollRelation
import StackProofs.Top.Glue.PollPrepareQuiet
import StackProofs.Top.Glue.TransportIdle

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
    {row : fictionet_layer_tcp.conn.Conn B G}
    {nextUdp : fictionet_layer_udp.Udp UM U P Rows Addr}
    {networkPending : layer.Pending (fictionet_interface_packets.Frame U32)}
    (rowsLaw : Machines.Storage.RowsLawful tcp.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (related : RelatedByRows tcp.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst before sockets control joined)
    (lowerIdle : chainPrepare R MB joined.lower before.stack.last_now =
      ok (none, ⟨after.stack.link, after.stack.ip, networkPending⟩))
    (turn : after.stack.turn = before.stack.turn)
    (count : tcp.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count sockets.tcp.host.rows = ok 1#usize)
    (read : tcp.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row sockets.tcp.host.rows 0#usize =
      ok (some row))
    (quiet : row.owes = false)
    (early : TcpLayerStepClock.clockAt before.stack.last_now < row.incarnation.timers.wake)
    (hostEarly : sockets.tcp.host.clock < row.incarnation.timers.wake)
    (owed : sockets.tcp.host.owed_len = 0#usize) (deferred : sockets.tcp.host.deferred_mask = 0#u8)
    (noReservation : sockets.tcp.host.prepared = .Nothing)
    (udpIdle : (udpLayer udp).prepare sockets.udp.udp before.stack.last_now = ok (none, nextUdp)) :
    ∃ next, ifacePrepare tcp udp R MB joined before.stack.last_now = ok (none, next) ∧
      RelatedByRows tcp.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst after
        { sockets with udp := { sockets.udp with udp := nextUdp } }
        { control with networkPending, transportPending := .Nothing } next := by
  obtain ⟨writtenRows, tcpIdle, same⟩ := tcp_prepare_before_single_row_wake_related tcp rowsLaw
    related.1 count read quiet early hostEarly owed deferred noReservation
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
  refine ⟨next, ?_, ⟨same, ?_⟩⟩
  · exact (congrArg (fun state => ifacePrepare tcp udp R MB state before.stack.last_now) related.2).trans idle
  · simp only [next, withTcpRows, joinedView, turn]

#print axioms prepare_after_skipped_tcp

end StackGlue.Poll
