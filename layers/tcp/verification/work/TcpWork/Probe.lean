import TcpWork.Calls.TcpHostSet
import TcpWork.Calls.TcpHostOpenActive
import TcpWork.Calls.MemoryBuffersFit
import TcpWork.Calls.MemoryResetRows
import TcpWork.Calls.TcpConnectConflicts
import TcpWork.Calls.TcpOwedMatchesEnds
import TcpWork.Calls.TcpNew
import TcpWork.Calls.TcpSeat
import TcpWork.Calls.SeatSynIss
import TcpWork.Calls.StreamTcpReadRecvAt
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
probe_bound fictionet_layer_tcp.Counted.Tcp.new.work
probe_bound fictionet_layer_tcp.Counted.memory.buffers_fit.work
probe_bound fictionet_layer_tcp.Counted.memory.reset_rows.work
probe_bound fictionet_layer_tcp.Counted.Tcp.connect_conflicts.work
probe_bound fictionet_layer_tcp.Counted.Tcp.owed_matches_ends.work
probe_bound fictionet_layer_tcp.Counted.Tcp.seat.work
probe_bound fictionet_layer_tcp.Counted.user.Conn.open_active_on_device.work
probe_bound fictionet_layer_tcp.Counted.network_of.cost
probe_bound fictionet_layer_tcp.Counted.same_ends.cost
probe_bound fictionet_layer_tcp.Counted.after.cost
probe_bound fictionet_layer_tcp.Counted.user.Conn.open_active_refusal.cost
probe_bound fictionet_layer_tcp.Counted.Tcp.row_reusable.cost
probe_bound fictionet_layer_tcp.Counted.Tcp.flush_row_reset.cost
probe_bound fictionet_layer_tcp.Counted.tcp_error_of.cost
probe_bound fictionet_layer_tcp.Counted.Tcp.step_clock.cost
probe_bound fictionet_layer_tcp.Counted.ring.wrap.cost
probe_bound fictionet_layer_tcp.Counted.Tcp.host_set.work
probe_bound fictionet_layer_tcp.Counted.stream.Tcp.read_recv_at.work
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
probe_bound fictionet_layer_tcp.Counted.ring.Ring.capacity.cost
probe_bound fictionet_layer_tcp.Counted.memory.MAX_HALF.cost
probe_bound fictionet_layer_tcp.Counted.assemble.Runs.capacity.cost
probe_bound fictionet_layer_tcp.Counted.congestion.Congestion.new.cost
probe_bound fictionet_layer_tcp.Counted.ring.Ring.clear.cost
probe_bound fictionet_layer_tcp.Counted.assemble.Runs.clear.cost
probe_bound fictionet_layer_tcp.Counted.flight.Flight.clear.cost
probe_bound fictionet_layer_tcp.Counted.stream.ready_of.cost
probe_bound fictionet_layer_tcp.Counted.user.Conn.consume_nonempty.cost
probe_bound fictionet_layer_tcp.Counted.stream.read_empty_at.cost
probe_bound fictionet_layer_tcp.Counted.user.Conn.send_refusal.cost
probe_bound fictionet_layer_tcp.Counted.user.Conn.send_past_limit.cost
probe_bound fictionet_layer_tcp.Counted.Tcp.host_open_passive.cost
probe_bound fictionet_layer_tcp.Counted.Tcp.host_send.cost
probe_bound fictionet_layer_tcp.Counted.Tcp.host_receive.cost
probe_bound fictionet_layer_tcp.Counted.Tcp.host_close.cost
probe_bound fictionet_layer_tcp.Counted.Tcp.host_release.cost
probe_bound fictionet_layer_tcp.Counted.Tcp.host_abort.cost
probe_bound fictionet_layer_tcp.Counted.Tcp.host_status.cost
probe_bound fictionet_layer_tcp.Counted.memory.layout.cost
probe_bound fictionet_core.Counted.rtt.Tcp.new.cost
