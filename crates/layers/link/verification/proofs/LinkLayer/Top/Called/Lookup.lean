import LinkLayer.Lemmas.Arp.Hint.Coherent
import LinkLayer.Step.Called

/-! # What a link that calls lead to knows when its ARP table is empty -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link
open LinkLayerState LinkLayerArp

set_option autoImplicit false

namespace LinkLayerTop

variable {lm : _root_.Link.Calls.LinkMemory}

/-- With every row of the table empty, the link knows the hardware address of no neighbour. -/
theorem LinkCalled.knows_none {config : memory.Config} {defers : Prop} {s : lm.State} (called : LinkCalled config defers s)
    (empty : ∀ row ∈ s.neighbours.val, row.kept = .Empty) (address : U32) (t : U64) :
    Link.lookup lm.mem s address t = ok none := by
  have table := called.ready.2.1
  obtain ⟨at_, place⟩ := neighbour_place table address
  have hint : s.neighbour_hint.until = 0#u64 := by
    by_contra set_
    obtain ⟨_, row, at_, kept, _⟩ := table.1.hint_valid set_
    rw [slice_getElem_eq_array] at at_
    rw [empty row (List.mem_of_getElem? at_)] at kept
    cases kept
  have cached : Link.cached_link lm.mem s address t = ok none := by
    rw [LinkEffect.cached_link_eq, hint]
    exact congrArg ok (ite_eq_right fun both => absurd (show t.val < 0 from both.2) (Nat.not_lt_zero _))
  have slot : Link.lookup_slot lm.mem s address t = ok none := by
    unfold Link.lookup_slot
    rw [place.run, Std.bind_ok, held_eq_spec]
    rcases there : s.neighbours.val[at_.val]? with _ | row
    · simp
    · simp [empty row (List.mem_of_getElem? there)]
  unfold Link.lookup
  rw [cached, Std.bind_ok]
  dsimp only
  rw [slot, Std.bind_ok]

end LinkLayerTop
