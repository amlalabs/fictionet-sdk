import LinkWork.Loops.Ring
import FictionetLayerLinkCounted.after

/-! # Work of removing an entry from the ring -/

open Aeneas Aeneas.Std Result Counted

counted_work fictionet_layer_link.Counted.shift_owed
counted_work fictionet_layer_link.Counted.Link.pop_owed

set_option autoImplicit false

namespace fictionet_layer_link.Counted

/-- Entry, ring lookup and the possible finite shift. -/
def popBound (N : Nat) : Nat :=
  6 + 3 * N

theorem Link.pop_owed_bounded
  {M : Type _} {Clause0_Addresses : Type _} {Clause0_Neighbours : Type _}
  {Clause0_Own : Type _} {Clause0_Neighbours6 : Type _} {Clause0_Routers6 :
  Type _} {Clause0_Destinations6 : Type _} {Clause0_Owed : Type _}
  {Clause0_OwedUp : Type _} (memoryMemoryInst : memory.Memory M
  Clause0_Addresses Clause0_Neighbours Clause0_Own Clause0_Neighbours6
  Clause0_Routers6 Clause0_Destinations6 Clause0_Owed Clause0_OwedUp)
  (self : Link M Clause0_Addresses Clause0_Neighbours Clause0_Own
  Clause0_Neighbours6 Clause0_Routers6 Clause0_Destinations6 Clause0_Owed
  Clause0_OwedUp) (offset : Std.Usize) {N : Nat} (hN : self.owed_len.val ≤ N) :
    Bounded (Link.pop_owed memoryMemoryInst self offset) (popBound N) := by
  refine (Link.pop_owed.work memoryMemoryInst self offset).mono ?_
  unfold popBound
  bound_le

/-- A successful removal shortens the ring by one place. -/
theorem Link.pop_owed_len
  {M : Type _} {Clause0_Addresses : Type _} {Clause0_Neighbours : Type _}
  {Clause0_Own : Type _} {Clause0_Neighbours6 : Type _} {Clause0_Routers6 :
  Type _} {Clause0_Destinations6 : Type _} {Clause0_Owed : Type _}
  {Clause0_OwedUp : Type _} (memoryMemoryInst : memory.Memory M
  Clause0_Addresses Clause0_Neighbours Clause0_Own Clause0_Neighbours6
  Clause0_Routers6 Clause0_Destinations6 Clause0_Owed Clause0_OwedUp)
  (self : Link M Clause0_Addresses Clause0_Neighbours Clause0_Own
  Clause0_Neighbours6 Clause0_Routers6 Clause0_Destinations6 Clause0_Owed
  Clause0_OwedUp) (offset : Std.Usize) {item : Owed}
    {s' : Link M Clause0_Addresses Clause0_Neighbours Clause0_Own
      Clause0_Neighbours6 Clause0_Routers6 Clause0_Destinations6 Clause0_Owed Clause0_OwedUp}
    {cost : Nat} (h : (Link.pop_owed memoryMemoryInst self offset).run = ok ((item, s'), cost)) :
    s'.owed_len.val + 1 = self.owed_len.val := by
  unfold Link.pop_owed at h
  obtain ⟨_, _, _, -, h, -⟩ := Counted.run_bind_inv_explicit h
  obtain ⟨_, _, _, -, h, -⟩ := Counted.run_bind_inv_explicit h
  obtain ⟨_, _, _, -, h, -⟩ := Counted.run_bind_inv_explicit h
  obtain ⟨_, _, _, -, h, -⟩ := Counted.run_bind_inv_explicit h
  by_cases zero : offset = 0#usize
  · simp only [zero, ↓reduceIte] at h
    obtain ⟨_, _, _, -, h, -⟩ := Counted.run_bind_inv_explicit h
    obtain ⟨⟨_, _⟩, _, _, -, h, -⟩ := Counted.run_bind_inv_explicit h
    obtain ⟨count, _, _, hcount, h, -⟩ := Counted.run_bind_inv_explicit h
    have hv := Counted.uscalar_sub_ok (Counted.run_lift_ok hcount)
    have heq := (Counted.run_pure_value_ok h).1
    simp only [Prod.mk.injEq] at heq
    rw [heq.2]
    dsimp only
    scalar_tac
  · simp only [zero, ↓reduceIte] at h
    obtain ⟨⟨_, _⟩, _, _, -, h, -⟩ := Counted.run_bind_inv_explicit h
    obtain ⟨_, _, _, -, h, -⟩ := Counted.run_bind_inv_explicit h
    obtain ⟨⟨_, _⟩, _, _, -, h, -⟩ := Counted.run_bind_inv_explicit h
    obtain ⟨count, _, _, hcount, h, -⟩ := Counted.run_bind_inv_explicit h
    have hv := Counted.uscalar_sub_ok (Counted.run_lift_ok hcount)
    have heq := (Counted.run_pure_value_ok h).1
    simp only [Prod.mk.injEq] at heq
    rw [heq.2]
    dsimp only
    scalar_tac

end fictionet_layer_link.Counted
