import TcpWork.Calls.TcpHostCall
import TcpWork.Calls.TcpNew
import TcpWork.Calls.TcpSeat
import TcpWork.Calls.SeatSynIss
import TcpWork.Calls.StreamTcpReadRecvAt
import TcpWork.Calls.StreamTcpWriteSendAt
import FictionetLayerTcpCounted.Tcp_unseat
import FictionetLayerTcpCounted.Tcp_set_cookie_key
import FictionetLayerTcpCounted.stream_Tcp_send_room
import FictionetLayerTcpCounted.user_Conn_readable
import FictionetLayerTcpCounted.stream_Tcp_close_at
import FictionetLayerTcpCounted.stream_Tcp_abort_at
import FictionetLayerTcpCounted.stream_Tcp_status
import FictionetLayerTcpCounted.stream_Tcp_row_ready
import FictionetLayerTcpCounted.stream_Tcp_row_state
import FictionetLayerTcpCounted.stream_Tcp_row_may_send
import FictionetLayerTcpCounted.stream_Tcp_row_may_recv
import FictionetLayerTcpCounted.stream_Tcp_row_can_send

/-! Temporary: prints the bounds the work lemmas give, costs as numerals. -/

open Lean Meta Elab Command

elab "probe_bound " id:ident : command => liftTermElabM do
  let n ← realizeGlobalConstNoOverloadWithInfo id
  let info ← getConstInfo n
  let isCost : Name → Bool := fun m => match m with | .str _ "cost" => true | _ => false
  if isCost n then
    let v ← Counted.evalCost (mkConst n)
    logInfo m!"{n} = {v}"
    return
  forallTelescope info.type fun _ b => do
    let K := b.getArg! 2
    let K' ← deltaExpand K isCost
    let K'' ← Meta.reduce K' (skipTypes := true) (skipProofs := true)
    logInfo m!"{n} : {K'}\n  reduced: {K''}"

probe_bound fictionet_core.Counted.endpoints.isn_hash.work
probe_bound fictionet_layer_tcp.Counted.isn.work
probe_bound fictionet_layer_tcp.Counted.ts_offset.work
probe_bound fictionet_layer_tcp.Counted.user.Conn.seat_iss.work
probe_bound fictionet_layer_tcp.Counted.seat_syn_iss.work
probe_bound fictionet_layer_tcp.Counted.user.Conn.start_sending.work
probe_bound fictionet_layer_tcp.Counted.ring.Ring.write.work
probe_bound fictionet_layer_tcp.Counted.Tcp.new.work
probe_bound fictionet_layer_tcp.Counted.Tcp.seat.work
probe_bound fictionet_layer_tcp.Counted.Tcp.host_open_active.work
probe_bound fictionet_layer_tcp.Counted.Tcp.host_set.work
probe_bound fictionet_layer_tcp.Counted.Tcp.host_call_with_mtu.work
probe_bound fictionet_layer_tcp.Counted.Tcp.host_call.work
probe_bound fictionet_layer_tcp.Counted.stream.Tcp.read_recv_at.work
probe_bound fictionet_layer_tcp.Counted.stream.Tcp.write_send_at.work
probe_bound fictionet_layer_tcp.Counted.Tcp.unseat.cost
probe_bound fictionet_layer_tcp.Counted.Tcp.set_cookie_key.cost
probe_bound fictionet_layer_tcp.Counted.stream.Tcp.send_room.cost
probe_bound fictionet_layer_tcp.Counted.stream.Tcp.readable.cost
probe_bound fictionet_layer_tcp.Counted.stream.Tcp.close_at.cost
probe_bound fictionet_layer_tcp.Counted.stream.Tcp.abort_at.cost
probe_bound fictionet_layer_tcp.Counted.stream.Tcp.status.cost
probe_bound fictionet_layer_tcp.Counted.stream.Tcp.row_ready.cost
probe_bound fictionet_layer_tcp.Counted.stream.Tcp.row_state.cost
probe_bound fictionet_layer_tcp.Counted.stream.Tcp.row_may_send.cost
probe_bound fictionet_layer_tcp.Counted.stream.Tcp.row_may_recv.cost
probe_bound fictionet_layer_tcp.Counted.stream.Tcp.row_can_send.cost
