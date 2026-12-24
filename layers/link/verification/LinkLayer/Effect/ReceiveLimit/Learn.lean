import LinkLayer.Effect.PlaceFor
import LinkLayer.Effect.PlaceToTeach
import LinkLayer.Effect.ReceiveLimit.TimersBase

/-! # A taught ARP pair: no read of the receive limit

See `TimersBase.lean`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link LinkEffect LinkMarkFree

set_option autoImplicit false

namespace LinkReceiveLimit

/-- `Link.learn` does not read the receive limit and returns the one it got. -/
theorem learn_withLimit {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (limit : Usize)
    (s : Link M A N O N6 R6 D6 Ow OU) (address : U32) (mac : Std.Array U8 6#usize) (now : U64) (insert : Insert)
    (announced : Announced) :
    Link.learn mem (withLimit limit s) address mac now insert announced =
      Link.learn mem s address mac now insert announced >>= fun r => ok (limitSnd limit r) := by
  have offered := place_for_same mem (s := s) (t := withLimit limit s) rfl now .Peer
  have taught := place_to_teach_same mem (s := s) (t := withLimit limit s) rfl now
  unfold withLimit at offered taught
  limit_free_lite [Link.learn, Link.arp_group4, Link.broadcast4, Link.neighbours_len, Link.place_of, Link.held,
    Link.remember_neighbour, offered, taught]

end LinkReceiveLimit
