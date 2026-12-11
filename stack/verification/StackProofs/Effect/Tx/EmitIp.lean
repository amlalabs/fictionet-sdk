module

public import FictionetStack.Groups.tx_Stack_emit_ip

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_stack

set_option autoImplicit false

namespace StackEffect.Tx

variable {R MB : Usize}

theorem emit_ip_eq
  (self : Stack R MB) (plan : tx.IpOnlyPlan) (out : Slice Std.U8) :
    tx.Stack.emit_ip self plan out = (do
  let i := Slice.len out
  if ((plan.link_len <= plan.total) && (plan.total <= plan.frame_len)) &&
    (plan.frame_len <= i)
  then
    let (s, index_mut_back) ←
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) out
        { start := plan.link_len, «end» := plan.total }
    let (i1, s1) ←
      fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.emit
        (IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU8RArrayMessage2ArrayU8MBArrayPathMtu461ArrayPmtu661 R MB)
        self.ip self.last_now s
    let out1 := index_mut_back s1
    let (s2, index_mut_back1) ←
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) out1
        { «end» := plan.total }
    let (l, s3) ←
      fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap
        fictionet_layer_link.memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32
        self.link self.last_now plan.request s2
    let out2 ←
      if plan.total < plan.frame_len
      then
        do
        let out3 := index_mut_back1 s3
        let (s4, index_mut_back2) ←
          core.slice.index.Slice.index_mut
            (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) out3
            { start := plan.total, «end» := plan.frame_len }
        let s5 ← core.slice.Slice.fill core.clone.CloneU8 s4 0#u8
        ok (index_mut_back2 s5)
      else ok (index_mut_back1 s3)
    let self1 ← Stack.sync_link_due { self with link := l, ip := i1 }
    ok (self1, out2)
  else ok (self, out)
  ) := by
  rfl

end StackEffect.Tx
