import FictionetStack.Groups.tx_Stack_emit_udp_eth

/-! The translated transport operation `emit_udp_eth` has the exact result
characterized by `emit_udp_eth_eq`. This equation is its defining proof. -/

open Aeneas Aeneas.Std Result ControlFlow Error
open fictionet_stack

set_option autoImplicit false

namespace StackEffect.Tx

theorem emit_udp_eth_eq
  {M : Type _} {Clause0_Meta : Type _} {Clause0_Payload : Type _} {Clause0_Rows
  : Type _} {Clause0_Addresses : Type _} {R MB : Usize}
  (fictionet_layer_udpmemoryMemoryInst :
  fictionet_layer_udp.memory.Memory M Clause0_Meta Clause0_Payload Clause0_Rows
  Clause0_Addresses) (self : Stack R MB)
  (udp : fictionet_layer_udp.Udp M Clause0_Meta Clause0_Payload Clause0_Rows
  Clause0_Addresses) (plan : tx.EthPlan) (out : Slice Std.U8) :
    tx.Stack.emit_udp_eth fictionet_layer_udpmemoryMemoryInst self udp plan out =
  (do
      let i := Slice.len out
      if (((fictionet_layer_link.HEADER <= plan.hdr_len) && (plan.hdr_len <=
        plan.total)) && (plan.total <= plan.frame_len)) && (plan.frame_len <= i)
      then
        let (s, index_mut_back) ←
          core.slice.index.Slice.index_mut
            (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) out
            { start := plan.hdr_len, «end» := plan.total }
        let (udp1, s1) ←
          fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.emit
            fictionet_layer_udpmemoryMemoryInst udp self.last_now s
        let out1 := index_mut_back s1
        let (s2, index_mut_back1) ←
          core.slice.index.Slice.index_mut
            (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) out1
            { start := fictionet_layer_link.HEADER, «end» := plan.total }
        let (i1, s3) ←
          fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wrap
            (IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU8RArrayMessage2ArrayU8MBArrayPathMtu461ArrayPmtu661 R MB)
            self.ip self.last_now plan.ip_request s2
        let out2 := index_mut_back1 s3
        let (s4, index_mut_back2) ←
          core.slice.index.Slice.index_mut
            (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) out2
            { «end» := plan.total }
        let (l, s5) ←
          fictionet_layer_link.Link.wrap_resolved
            fictionet_layer_link.memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32
            self.link self.last_now plan.link_request plan.mac s4
        let (out3, b) ←
          match plan.link_request.next_hop with
          | fictionet_core.addresses.Address.V4 _ =>
            let out4 := index_mut_back2 s5
            ok (out4, false)
          | fictionet_core.addresses.Address.V6 _ =>
            let out4 := index_mut_back2 s5
            ok (out4, true)
        let self1 ←
          if b
          then Stack.sync_link_due { self with link := l, ip := i1 }
          else ok { self with link := l, ip := i1 }
        if plan.total < plan.frame_len
        then
          let (s6, index_mut_back3) ←
            core.slice.index.Slice.index_mut
              (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) out3
              { start := plan.total, «end» := plan.frame_len }
          let s7 ← core.slice.Slice.fill core.clone.CloneU8 s6 0#u8
          let out4 := index_mut_back3 s7
          ok (self1, udp1, out4)
        else ok (self1, udp1, out3)
      else ok (self, udp, out)) := by
  rfl

end StackEffect.Tx
