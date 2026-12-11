module

public import FictionetStack.Groups.tx_Stack_emit_link

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_stack

set_option autoImplicit false

namespace StackEffect.Tx

theorem emit_link_eq {R MB : Usize}
  (self : Stack R MB) (plan : tx.LinkPlan) (out : Slice Std.U8) :
    tx.Stack.emit_link self plan out = (do
  let i := Slice.len out
  if (plan.len <= plan.frame_len) && (plan.frame_len <= i)
  then
    let (s, index_mut_back) ←
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) out
        { «end» := plan.len }
    let (l, s1) ←
      fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit
        fictionet_layer_link.memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32
        self.link self.last_now s
    let out1 ←
      if plan.len < plan.frame_len
      then
        do
        let out2 := index_mut_back s1
        let (s2, index_mut_back1) ←
          core.slice.index.Slice.index_mut
            (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) out2
            { start := plan.len, «end» := plan.frame_len }
        let s3 ← core.slice.Slice.fill core.clone.CloneU8 s2 0#u8
        ok (index_mut_back1 s3)
      else ok (index_mut_back s1)
    let self1 ← Stack.sync_link_due { self with link := l }
    ok (self1, out1)
  else ok (self, out)
  ) := by
  rfl

end StackEffect.Tx
