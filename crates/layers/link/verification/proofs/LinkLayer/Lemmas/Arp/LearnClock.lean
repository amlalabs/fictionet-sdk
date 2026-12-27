import LinkLayer.Effect.LearnSame
import LinkLayer.Lemmas.Arp.Place

/-! # `Link.learn` does not read the link's clock

It works at the clock it is given, which can be later than the link's own. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_layer_link
open LinkEffect LinkLayerState

set_option autoImplicit false

namespace LinkLayerArp

/-- `learn` does not read the Link's clock, and keeps it. -/
theorem learn_at_clock {link out : ArrayLink} {address : U32} {mac : Std.Array U8 6#usize} {now : U64}
    {insert : Insert} {announced : Announced} {merged : Bool} (clock : U64)
    (ran : Link.learn Mem link address mac now insert announced = ok (merged, out)) :
    Link.learn Mem { link with now := clock } address mac now insert announced =
      ok (merged, { out with now := clock }) := by
  have frame := ((learn_effect Mem link address mac now insert announced merged out).mp ran).frame
  have moved := learn_same (s := link) (t := { link with now := clock }) rfl rfl rfl rfl rfl rfl rfl rfl ran
  exact moved.trans (congrArg (fun l : ArrayLink => ok (merged, { l with now := clock })) frame).symm

end LinkLayerArp
