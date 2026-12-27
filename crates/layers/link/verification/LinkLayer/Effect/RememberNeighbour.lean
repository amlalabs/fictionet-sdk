import FictionetLayerLink
import Library

/-! # `Link::remember_neighbour`, the one place proofs read it

Records the neighbour row at `at_` into `self.neighbour_hint`, leaving every
other field unchanged. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link

set_option autoImplicit false

namespace LinkEffect

variable {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU)

/-- The hint built from slot `at_` holding row `n`. -/
def hintOf (at_ : Usize) (n : Neighbour) : NeighbourHint :=
  { «at» := at_, address := n.address, link := n.link, «until» := n.until }

/-- The effect relation of `Link::remember_neighbour`. -/
inductive RememberNeighbourRun (s : Link M A N O N6 R6 D6 Ow OU) (at_ : Usize) :
    Link M A N O N6 R6 D6 Ow OU → Prop
  | ok {rows : Slice Neighbour} {n : Neighbour}
      (asRef : mem.coreconvertAsRefSelf_NeighboursSliceNeighbourInst.as_ref s.neighbours = ok rows)
      (read : Slice.index_usize rows at_ = ok n) :
      RememberNeighbourRun s at_ { s with neighbour_hint := hintOf at_ n }

theorem remember_neighbour_effect (s s' : Link M A N O N6 R6 D6 Ow OU) (at_ : Usize) :
    Link.remember_neighbour mem s at_ = ok s' ↔ RememberNeighbourRun mem s at_ s' := by
  constructor
  · intro h
    unfold Link.remember_neighbour at h
    obtain ⟨rows, asRef, h⟩ := Library.bind_ok_inv h
    obtain ⟨n, read, h⟩ := Library.bind_ok_inv h
    cases Result.ok_injective h
    exact .ok asRef read
  · rintro ⟨asRef, read⟩
    unfold Link.remember_neighbour hintOf
    rw [asRef, Std.bind_ok, read, Std.bind_ok]

theorem RememberNeighbourRun.frame {s s' : Link M A N O N6 R6 D6 Ow OU} {at_ : Usize}
    (run : RememberNeighbourRun mem s at_ s') :
    s' = { s with neighbour_hint := s'.neighbour_hint } := by
  cases run
  rfl

end LinkEffect
