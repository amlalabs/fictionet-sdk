import LinkLayer.Lemmas.PlaceBounds
import LinkLayer.Effect.Resolve4
import LinkLayer.Inv.State.Ring
import LinkLayer.Lemmas.Arp.Place

/-! # A lookup refused for want of a place for its notice

The row that an IPv4 lookup would take looks no address up. So the notices of the lookups under way leave a place, and
one that is refused finds the ring with a notice in it. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkEffect

set_option autoImplicit false

namespace LinkLayerArp

variable {lm : _root_.Link.Calls.LinkMemory}

/-- **A lookup is refused only while Link owes IP a notice.** -/
theorem refused_lookup_owes {s : lm.State} {now : U64} {at_ p : Usize} {rows : Slice Neighbour} {before : Neighbour}
    (width : s.owed_up_len.val ≤ s.owed_up.val.length) (room : EnoughPlaces s)
    (spot : Resolve4Spot lm.mem s now at_ s.neighbours.to_slice.len p)
    (asRef : lm.mem.coreconvertAsRefSelf_NeighboursSliceNeighbourInst.as_ref s.neighbours = ok rows)
    (read : Slice.index_usize rows p = ok before) (settled : pendingAt at_ s.neighbours.to_slice.len before = false)
    (denied : Link.has_resolution_credit lm.mem s false = ok false) : 0 < s.owed_up_len.val := by
  obtain rfl := Library.ok_inj ((mem_nb_ref _).symm.trans asRef)
  obtain ⟨inside, here⟩ := nb_index_bounds s.neighbours p before read
  refine denied_resolution_has_upward_work width room (.inl ⟨before, List.mem_of_getElem? here, ?_⟩) denied
  cases spot with
  | own has _ => rwa [pendingAt, ite_eq_right has] at settled
  | fresh _ offered _ =>
    obtain ⟨_, offer⟩ := place_for_spec s now .Ours
    obtain rfl := Library.ok_inj (offer.run.symm.trans offered)
    obtain ⟨n, there, takes⟩ := offer.found inside
    obtain rfl := Option.some.inj (there.symm.trans here)
    rcases takes with free | gives | ⟨-, gives⟩
    · exact free.not_pending
    all_goals simp [isPendingArp, isPending, (givesWay_true gives).resolved]

end LinkLayerArp
