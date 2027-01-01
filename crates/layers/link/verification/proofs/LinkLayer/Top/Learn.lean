import LinkLayer.Effect.Learn
import LinkLayer.Step.Arp.Learned
import LinkLayer.Step.Called

/-! # A link that calls lead to takes a taught ARP pair as `LinkLearn.Learned` says -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link
open LinkLayerState

set_option autoImplicit false

namespace LinkLayerTop

variable {lm : _root_.Link.Calls.LinkMemory}

/-- The call returns at every clock, and does what `Learned` says at the time the call runs at. -/
theorem LinkCalled.learned {config : memory.Config} {defers : Prop} {s : lm.State}
    (called : LinkCalled config defers s) (t : U64) (address : U32)
    (mac : Std.Array U8 6#usize) :
    ∃ merged s', Link.learn lm.mem s address mac t .Yes .Told = ok (merged, s') ∧
      LinkLearn.Learned s (Machines.callNow t) address mac s' := by
  rw [LinkEffect.learn_eq]
  exact LinkLearn.learned_of_table called.ready.2.1 _ address mac

end LinkLayerTop
