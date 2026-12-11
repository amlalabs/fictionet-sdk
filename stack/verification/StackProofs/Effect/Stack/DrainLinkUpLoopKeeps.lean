import StackProofs.Lemmas.StackMemory
import FictionetStack.Groups.Stack_drain_link_up_loop
import CoreProofs.Lemmas.Loop.Admissible
import Library

/-! # `Stack::drain_link_up`'s loop, by what it calls on the link

The loop of `Stack::drain_link_up` changes the link by `pull` alone (what it
hands up goes to IP). So a property of the link that each `pull` keeps holds
of the link the loop answers. -/

open Aeneas Aeneas.Std Result
open fictionet_stack

set_option autoImplicit false

namespace StackEffect

/-- A property of the link that every `pull(now)` keeps holds of the link
`drain_link_up_loop` answers. -/
theorem drain_link_up_loop_keeps {R MB : Usize} (now : U64)
    (P : fictionet_layer_link.Link fictionet_layer_link.memory.Arrays (Array U32 4#usize)
      (Array fictionet_layer_link.Neighbour 8#usize) (Array fictionet_layer_link.nd.Own 4#usize)
      (Array fictionet_layer_link.nd.Neighbour6 8#usize) (Array fictionet_layer_link.nd.Router6 2#usize)
      (Array fictionet_layer_link.nd.Dest6 8#usize) (Array fictionet_layer_link.Owed 8#usize)
      (Array fictionet_layer_link.OwedUp 32#usize) → Prop)
    (step : ∀ l p l', P l →
      fictionet_layer_link.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull
        fictionet_layer_link.memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32
        l now = ok (p, l') → P l') :
    ∀ l (i : StackIp R MB) b done (res : _ × StackIp R MB × Bool), Stack.drain_link_up_loop l i b now done = ok res →
      P l → P res.1 := by
  apply Stack.drain_link_up_loop.fixpoint_induct (R := R) (MB := MB)
    (motive := fun f => ∀ l (i : StackIp R MB) b done (res : _ × StackIp R MB × Bool), f l i b done = ok res → P l → P res.1)
  · exact Loop.answers_admissible4 (fun l _ _ _ (res : _ × StackIp R MB × Bool) => P l → P res.1)
  · intro f ih l i b done res run held
    dsimp only at run
    split at run
    · cases Library.ok_inj run
      exact held
    · obtain ⟨⟨p, l1⟩, pulled, run⟩ := Library.bind_ok_inv run
      try simp only [Std.uncurry_apply_pair] at run
      have held1 := step l p l1 held pulled
      split at run
      · obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
        obtain ⟨⟨_, _⟩, -, run⟩ := Library.bind_ok_inv run
        try simp only [Std.uncurry_apply_pair] at run
        obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
        exact ih _ _ _ _ res run held1
      · exact ih _ _ _ _ res run held1
      · exact ih _ _ _ _ res run held1

end StackEffect
