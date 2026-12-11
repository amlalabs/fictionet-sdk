module

public import FictionetStack.Groups.tx_Stack_emit_tcp_ip

@[expose] public section

/-! The translated transport operation `emit_tcp_ip` has the exact result
characterized by `emit_tcp_ip_eq`. This equation is its defining proof. -/

open Aeneas Aeneas.Std Result ControlFlow Error
open fictionet_stack

set_option autoImplicit false

namespace StackEffect.Tx

variable {R MB : Usize}

theorem emit_tcp_ip_eq
  {M : Type _} {Clause0_Buffer : Type _} {Clause0_Runs : Type _} {Clause0_Rows
  : Type _} {Clause0_Owed : Type _} (fictionet_layer_tcpmemoryMemoryInst :
  fictionet_layer_tcp.memory.Memory M Clause0_Buffer Clause0_Runs Clause0_Rows
  Clause0_Owed) (self : Stack R MB)
  (tcp : fictionet_layer_tcp.Tcp M Clause0_Buffer Clause0_Runs Clause0_Rows
  Clause0_Owed) (plan : tx.IpPlan) (out : Slice Std.U8) :
    tx.Stack.emit_tcp_ip fictionet_layer_tcpmemoryMemoryInst self tcp plan out =
  (do
      let i := Slice.len out
      if (plan.hdr_len <= plan.total) && (plan.total <= i)
      then
        let (s, index_mut_back) ←
          core.slice.index.Slice.index_mut
            (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) out
            { start := plan.hdr_len, «end» := plan.total }
        let (tcp1, s1) ←
          fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.emit
            fictionet_layer_tcpmemoryMemoryInst tcp self.last_now s
        let out1 := index_mut_back s1
        let (s2, index_mut_back1) ←
          core.slice.index.Slice.index_mut
            (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) out1
            { «end» := plan.total }
        let (i1, s3) ←
          fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wrap
            (IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU8RArrayMessage2ArrayU8MBArrayPathMtu461ArrayPmtu661 R MB)
            self.ip self.last_now plan.request s2
        let out2 := index_mut_back1 s3
        ok ({ self with ip := i1 }, tcp1, out2)
      else ok (self, tcp, out)) := by
  rfl

end StackEffect.Tx
