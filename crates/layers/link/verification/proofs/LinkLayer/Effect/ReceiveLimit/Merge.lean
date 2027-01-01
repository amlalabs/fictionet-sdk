import LinkLayer.Effect.PlaceToAdd
import LinkLayer.Effect.PlaceToTeach
import LinkLayer.Effect.ReceiveLimit.EgressArp
import LinkLayer.Effect.ReceiveLimit.TimersBase

/-! # A taught ARP pair: no read of the receive limit

See `TimersBase.lean`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link LinkEffect LinkMarkFree

set_option autoImplicit false

namespace LinkReceiveLimit

open LinkLayerTop (limited)
unseal limited

/-- `Link.merge` does not read the receive limit and returns the one it got. -/
theorem merge_limited {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (limit : Usize)
    (s : Link M A N O N6 R6 D6 Ow OU) (address : U32) (mac : Std.Array U8 6#usize) (now : U64) (insert : Insert)
    (heard : Heard) :
    Link.merge mem (limited limit s) address mac now insert heard =
      Link.merge mem s address mac now insert heard >>= fun r => ok (limitSnd limit r) := by
  have forgets : Link.forget_failure mem (limited limit s) address =
      Link.forget_failure mem s address >>= fun r => ok (limited limit r) := by
    limit_free_lite [Link.forget_failure, nextArp_limit]
  have offered (t : Link M A N O N6 R6 D6 Ow OU) :=
    place_to_add_same mem (s := t) (t := limited limit t) rfl rfl rfl address now
  have taught (t : Link M A N O N6 R6 D6 Ow OU) := place_to_teach_same mem (s := t) (t := limited limit t) rfl now
  unfold limited at forgets offered taught
  limit_free_lite [Link.merge, Link.arp_group4, Link.broadcast4, Link.neighbours_len, Link.place_of, Link.held,
    Link.just_failed, Link.failed4, Link.remember_neighbour, forgets, offered, taught]

end LinkReceiveLimit
