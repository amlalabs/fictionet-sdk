import TcpWork.Calls.UserConnOpenActiveOnDevice
import TcpWork.Calls.UserConnStartSending
import FictionetLayerTcpCounted.network_of
import FictionetLayerTcpCounted.Tcp_row_reusable
import FictionetLayerTcpCounted.user_Conn_send_refusal
import FictionetLayerTcpCounted.user_Conn_send_past_limit
import FictionetLayerTcpCounted.bound_of
import FictionetLayerTcpCounted.ring_Ring_commit
import FictionetLayerTcpCounted.user_Receive
import FictionetLayerTcpCounted.Tcp_host_close
import FictionetLayerTcpCounted.seq_clock_at
import FictionetLayerTcpCounted.Tcp_flush_row_reset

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

probe_bound fictionet_layer_tcp.Counted.user.Conn.open_active_on_device.work
probe_bound fictionet_layer_tcp.Counted.user.Conn.start_sending.work
probe_bound fictionet_layer_tcp.Counted.network_of.cost
probe_bound fictionet_layer_tcp.Counted.user.Conn.open_active_refusal.cost
probe_bound fictionet_layer_tcp.Counted.Tcp.row_reusable.cost
probe_bound fictionet_layer_tcp.Counted.user.Conn.send_refusal.cost
probe_bound fictionet_layer_tcp.Counted.user.Conn.send_past_limit.cost
probe_bound fictionet_layer_tcp.Counted.Tcp.host_open_passive.cost
probe_bound fictionet_layer_tcp.Counted.Tcp.host_send.cost
probe_bound fictionet_layer_tcp.Counted.Tcp.host_receive.cost
probe_bound fictionet_layer_tcp.Counted.Tcp.host_close.cost
probe_bound fictionet_layer_tcp.Counted.Tcp.host_release.cost
probe_bound fictionet_layer_tcp.Counted.Tcp.host_abort.cost
probe_bound fictionet_layer_tcp.Counted.Tcp.host_status.cost
probe_bound fictionet_layer_tcp.Counted.Tcp.step_clock.cost
probe_bound fictionet_layer_tcp.Counted.Tcp.flush_row_reset.cost
probe_bound fictionet_layer_tcp.Counted.tcp_error_of.cost
