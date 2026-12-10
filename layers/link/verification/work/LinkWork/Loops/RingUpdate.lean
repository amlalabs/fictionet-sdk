import FictionetLayerLinkCounted.discovery_Link_resolve_owed_na_loop
import LinkWork.Ring
import CoreProofs.Lemmas.Loop.For

/-! # Bounds of a ring scan with updates

A write retains the count. A removal decreases it. In both cases the
remaining length is smaller after the recursive step. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_link.Counted

theorem discovery.Link.resolve_owed_na_loop_rounds_le
  {M : Type _} {Clause0_Addresses : Type _} {Clause0_Neighbours : Type _}
  {Clause0_Own : Type _} {Clause0_Neighbours6 : Type _} {Clause0_Routers6 :
  Type _} {Clause0_Destinations6 : Type _} {Clause0_Owed : Type _}
  {Clause0_OwedUp : Type _} (memoryMemoryInst : memory.Memory M
  Clause0_Addresses Clause0_Neighbours Clause0_Own Clause0_Neighbours6
  Clause0_Routers6 Clause0_Destinations6 Clause0_Owed Clause0_OwedUp)
  (self : Link M Clause0_Addresses Clause0_Neighbours Clause0_Own
  Clause0_Neighbours6 Clause0_Routers6 Clause0_Destinations6 Clause0_Owed
  Clause0_OwedUp) (now : Std.U64) (destination : Std.U128)
  (link : Array Std.U8 6#usize) (size : Std.Usize) (k : Std.Usize) {N : Nat} (hN : self.owed_len.val ≤ N) :
    Bounded (discovery.Link.resolve_owed_na_loop memoryMemoryInst self now destination link size k)
      ((self.owed_len.val - k.val) * (12 + 3 * N)) := by
  generalize hk : self.owed_len.val - k.val = m
  induction m using Nat.strong_induction_on generalizing self k with
  | _ m ih =>
    subst hk
    rw [discovery.Link.resolve_owed_na_loop]
    bound_ite
    · rename_i h
      obtain ⟨next, hn, hv⟩ := Loop.loopIndex_next k self.owed_len (by scalar_tac)
      have left : self.owed_len.val - next.val = self.owed_len.val - k.val - 1 := by scalar_tac
      have IHadvance : Bounded (discovery.Link.resolve_owed_na_loop memoryMemoryInst self now destination link size next) ((self.owed_len.val - k.val - 1) * (12 + 3 * N)) := by
        have rest := ih _ (by scalar_tac) self next hN rfl
        rw [left] at rest
        exact rest
      have IHkeep : ∀ owed, Bounded (discovery.Link.resolve_owed_na_loop memoryMemoryInst
          { self with owed := owed } now destination link size next) ((self.owed_len.val - k.val - 1) * (12 + 3 * N)) := by
        intro owed
        have rest := ih _ (by scalar_tac) { self with owed := owed } next hN rfl
        dsimp only at rest
        rw [left] at rest
        exact rest
      have IHpop : ∀ item s' c,
          (Link.pop_owed memoryMemoryInst self k).run = ok ((item, s'), c) →
          Bounded (discovery.Link.resolve_owed_na_loop memoryMemoryInst s' now destination link size k) ((self.owed_len.val - k.val - 1) * (12 + 3 * N)) := by
        intro item s' c run
        have reduced := Link.pop_owed_len memoryMemoryInst self k run
        have hN' : s'.owed_len.val ≤ N := by omega
        have less : s'.owed_len.val - k.val < self.owed_len.val - k.val := by scalar_tac
        have rest := ih _ less s' k hN' rfl
        have eq : s'.owed_len.val - k.val = self.owed_len.val - k.val - 1 := by omega
        rw [eq] at rest
        exact rest
      have pop := Link.pop_owed_bounded memoryMemoryInst self k hN
      have step := Counted.mul_step (n := self.owed_len.val) (12 + 3 * N) hv (by scalar_tac)
      rw [left] at step
      rw [step]
      clear ih
      bound_done
    · bound_done

end fictionet_layer_link.Counted
