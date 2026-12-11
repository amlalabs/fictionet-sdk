import FictionetStack.Groups.tx_Stack_emit_tcp_eth

/-! The translated transport operation `emit_tcp_eth` has the exact result
characterized by `emit_tcp_eth_eq`. This equation is its defining proof. -/

open Aeneas Aeneas.Std Result ControlFlow Error
open fictionet_stack

set_option autoImplicit false

namespace StackEffect.Tx

variable {R MB : Usize}

theorem emit_tcp_eth_eq
  {M : Type _} {Clause0_Buffer : Type _} {Clause0_Runs : Type _} {Clause0_Rows
  : Type _} {Clause0_Owed : Type _} (fictionet_layer_tcpmemoryMemoryInst :
  fictionet_layer_tcp.memory.Memory M Clause0_Buffer Clause0_Runs Clause0_Rows
  Clause0_Owed) (self : Stack R MB)
  (tcp : fictionet_layer_tcp.Tcp M Clause0_Buffer Clause0_Runs Clause0_Rows
  Clause0_Owed) (plan : tx.EthPlan) (out : Slice Std.U8) :
    tx.Stack.emit_tcp_eth fictionet_layer_tcpmemoryMemoryInst self tcp plan out =
  (do
      let i := Slice.len out
      if (((fictionet_layer_link.HEADER <= plan.hdr_len) && (plan.hdr_len <=
        plan.total)) && (plan.total <= plan.frame_len)) && (plan.frame_len <= i)
      then
        let (out1, index_mut_back) ←
          core.slice.index.Slice.index_mut
            (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) out
            { «end» := plan.frame_len }
        let (s, index_mut_back1) ←
          core.slice.index.Slice.index_mut
            (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) out1
            { start := plan.hdr_len, «end» := plan.total }
        let (tcp1, s1) ←
          fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.emit
            fictionet_layer_tcpmemoryMemoryInst tcp self.last_now s
        let out2 := index_mut_back1 s1
        let (s2, index_mut_back2) ←
          core.slice.index.Slice.index_mut
            (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) out2
            { start := fictionet_layer_link.HEADER, «end» := plan.total }
        let (i1, s3) ←
          fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wrap
            (IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU8RArrayMessage2ArrayU8MBArrayPathMtu461ArrayPmtu661 R MB)
            self.ip self.last_now plan.ip_request s2
        let (self1, out3) ←
          match plan.link_request.next_hop with
          | fictionet_core.addresses.Address.V4 _ =>
            do
            let out4 := index_mut_back2 s3
            let (s4, index_mut_back3) ←
              core.slice.index.Slice.index_mut
                (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) out4
                { start := 0#usize, «end» := 6#usize }
            let s5 ← lift (Array.to_slice plan.mac)
            let s6 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s4 s5
            let out5 := index_mut_back3 s6
            let (s7, index_mut_back4) ←
              core.slice.index.Slice.index_mut
                (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) out5
                { start := 6#usize, «end» := 12#usize }
            let s8 ← lift (Array.to_slice self.link.address)
            let s9 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s7 s8
            let out6 := index_mut_back4 s9
            let (s10, index_mut_back5) ←
              core.slice.index.Slice.index_mut
                (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) out6
                { start := 12#usize, «end» := 14#usize }
            let s11 ← lift (Array.to_slice (Array.make 2#usize [ 8#u8, 0#u8 ]))
            let s12 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s10 s11
            let out7 := index_mut_back5 s12
            ok ({ self with ip := i1 }, out7)
          | fictionet_core.addresses.Address.V6 _ =>
            do
            let out4 := index_mut_back2 s3
            let (s4, index_mut_back3) ←
              core.slice.index.Slice.index_mut
                (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) out4
                { «end» := plan.total }
            let (l, s5) ←
              fictionet_layer_link.Link.wrap_resolved
                fictionet_layer_link.memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32
                self.link self.last_now plan.link_request plan.mac s4
            let self2 ← Stack.sync_link_due { self with link := l, ip := i1 }
            let out5 := index_mut_back3 s5
            ok (self2, out5)
        let i2 := Slice.len out3
        if plan.total < i2
        then
          let (s4, index_mut_back3) ←
            core.slice.index.Slice.index_mut
              (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) out3
              { start := plan.total }
          let s5 ← core.slice.Slice.fill core.clone.CloneU8 s4 0#u8
          let out4 := index_mut_back3 s5
          let out5 := index_mut_back out4
          ok (self1, tcp1, out5)
        else let out4 := index_mut_back out3
             ok (self1, tcp1, out4)
      else ok (self, tcp, out)) := by
  rfl

end StackEffect.Tx
