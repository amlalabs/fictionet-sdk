import LinkLayer.Effect.MergeSame
import LinkLayer.Lemmas.Arp.Place

/-! # `Link.merge` does not read the link's clock

It works at the clock it is given, which can be later than the link's own. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_layer_link
open LinkEffect LinkLayerState

set_option autoImplicit false

namespace LinkLayerArp

variable {lm : _root_.Link.Calls.LinkMemory}

/-- `merge` does not read the Link's clock, and keeps it. -/
theorem merge_at_clock {link out : lm.State} {address : U32} {mac : Std.Array U8 6#usize} {now : U64}
    {insert : Insert} {announced : Announced} {merged : Bool} (clock : U64)
    (ran : Link.merge lm.mem link address mac now insert announced = ok (merged, out)) :
    Link.merge lm.mem { link with now := clock } address mac now insert announced =
      ok (merged, { out with now := clock }) := by
  have frame := ((merge_effect lm.mem link address mac now insert announced merged out).mp ran).frame
  have moved := merge_same (s := link) (t := { link with now := clock }) rfl rfl rfl rfl rfl rfl rfl rfl ran
  exact moved.trans (congrArg (fun l : lm.State => ok (merged, { l with now := clock })) frame).symm

end LinkLayerArp
