import FictionetLayerLink
import Library

/-! # `Link::neighbours_mut`: what it changes

`neighbours_mut` lends the ARP table out: every row counts as used and the
hint is cleared, whatever the caller writes. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link

set_option autoImplicit false

namespace LinkEffect

variable {M A N O N6 R6 D6 Ow OU : Type}

/-- **What `neighbours_mut` gives back**: the link with the rows the caller
wrote, every row in use and no hint. -/
theorem neighbours_mut_effect (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    {s : Link M A N O N6 R6 D6 Ow OU} {rows : Slice Neighbour}
    {back : Slice Neighbour → Link M A N O N6 R6 D6 Ow OU}
    (run : Link.neighbours_mut mem s = ok (rows, back)) :
    ∃ count asBack, Link.neighbours_len mem s = ok count ∧
      mem.coreconvertAsMutSelf_NeighboursSliceNeighbourInst.as_mut s.neighbours = ok (rows, asBack) ∧
      ∀ r, back r =
        { s with neighbours := asBack r, neighbours_used := count, neighbour_hint := NeighbourHint.EMPTY } := by
  unfold Link.neighbours_mut at run
  obtain ⟨count, len, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨rows', asBack⟩, asMut, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  obtain ⟨e1, e2⟩ := Prod.mk.inj (Library.ok_inj run)
  subst e1 e2
  exact Exists.intro count (Exists.intro asBack ⟨len, asMut, fun _ => rfl⟩)

end LinkEffect
