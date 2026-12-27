import FictionetStack.Groups.sockets_tcp_TcpSockets_rows
import TcpLayer.Top.Calls.WaitsBelow
import FictionetLayerTcp.Groups.Tcp_Insts_Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal_wake
import FictionetStack.Groups.sockets_tcp_TcpSockets_quiet_wake

/-! # `TcpSockets::quiet_wake`, the one place proofs read it

When the stack next asks a TCP layer that had nothing to send. -/

open Aeneas Aeneas.Std Result
open fictionet_stack

set_option autoImplicit false

namespace StackEffect

/-- A layer of at most one row that waits for nothing below is asked again at
its own wake; any other at every poll. -/
theorem tcp_quiet_wake_eq
    {TM Entries Buffer Runs Rows Owed : Type _}
    (tcp : sockets.TcpMemory TM Entries Buffer Runs Rows Owed)
    (ts : sockets.tcp.TcpSockets TM Entries Buffer Runs Rows Owed) :
    sockets.tcp.TcpSockets.quiet_wake tcp ts = (do
      let count ← tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count
        ts.host.rows
      if count ≤ 1#usize ∧ ts.host.deferred_mask = 0#u8 then
        fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.wake
          tcp.fictionet_layer_tcpmemoryMemoryInst ts.host
      else ok 0#u64) := by
  unfold sockets.tcp.TcpSockets.quiet_wake sockets.tcp.TcpSockets.rows
    fictionet_layer_tcp.Tcp.memory
  simp [TcpEffect.Tcp.waits_below_eq]

end StackEffect
