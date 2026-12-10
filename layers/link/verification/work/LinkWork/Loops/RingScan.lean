import FictionetLayerLinkCounted.discovery_Link_drop_owed_na_loop
import FictionetLayerLinkCounted.discovery_Link_drop_owed_na_to_loop
import FictionetLayerLinkCounted.elapsed
import LinkWork.Ring
import CoreProofs.Lemmas.Loop.For

/-! # Bounds of scans that can remove an entry

The remaining length decreases either by advancing the index or by removing
one place. The initial length bounds the work of every removal. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_link.Counted

theorem discovery.Link.drop_owed_na_loop_rounds_le
  {M : Type _} {Clause0_Addresses : Type _} {Clause0_Neighbours : Type _}
  {Clause0_Own : Type _} {Clause0_Neighbours6 : Type _} {Clause0_Routers6 :
  Type _} {Clause0_Destinations6 : Type _} {Clause0_Owed : Type _}
  {Clause0_OwedUp : Type _} (memoryMemoryInst : memory.Memory M
  Clause0_Addresses Clause0_Neighbours Clause0_Own Clause0_Neighbours6
  Clause0_Routers6 Clause0_Destinations6 Clause0_Owed Clause0_OwedUp)
  (self : Link M Clause0_Addresses Clause0_Neighbours Clause0_Own
  Clause0_Neighbours6 Clause0_Routers6 Clause0_Destinations6 Clause0_Owed
  Clause0_OwedUp) (address : Std.U128) (size : Std.Usize) (k : Std.Usize) {N : Nat} (hN : self.owed_len.val ≤ N) :
    Bounded (discovery.Link.drop_owed_na_loop memoryMemoryInst self address size k)
      ((self.owed_len.val - k.val) * (9 + 3 * N)) := by
  generalize hk : self.owed_len.val - k.val = m
  induction m using Nat.strong_induction_on generalizing self k with
  | _ m ih =>
    subst hk
    rw [discovery.Link.drop_owed_na_loop]
    bound_ite
    · rename_i h
      obtain ⟨next, hn, hv⟩ := Loop.loopIndex_next k self.owed_len (by scalar_tac)
      have left : self.owed_len.val - next.val = self.owed_len.val - k.val - 1 := by scalar_tac
      have IHadvance : Bounded (discovery.Link.drop_owed_na_loop memoryMemoryInst self address size next)
          ((self.owed_len.val - k.val - 1) * (9 + 3 * N)) := by
        have rest := ih _ (by scalar_tac) self next hN rfl
        rw [left] at rest
        exact rest
      have IHpop : ∀ item s' c,
          (Link.pop_owed memoryMemoryInst self k).run = ok ((item, s'), c) →
          Bounded (discovery.Link.drop_owed_na_loop memoryMemoryInst s' address size k)
            ((self.owed_len.val - k.val - 1) * (9 + 3 * N)) := by
        intro item s' c run
        have reduced := Link.pop_owed_len memoryMemoryInst self k run
        have hN' : s'.owed_len.val ≤ N := by omega
        have less : s'.owed_len.val - k.val < self.owed_len.val - k.val := by scalar_tac
        have rest := ih _ less s' k hN' rfl
        have eq : s'.owed_len.val - k.val = self.owed_len.val - k.val - 1 := by omega
        rw [eq] at rest
        exact rest
      have pop := Link.pop_owed_bounded memoryMemoryInst self k hN
      have step := Counted.mul_step (n := self.owed_len.val) (9 + 3 * N) hv (by scalar_tac)
      rw [left] at step
      rw [step]
      clear ih
      bound_done
    · bound_done

theorem discovery.Link.drop_owed_na_to_loop_rounds_le
  {M : Type _} {Clause0_Addresses : Type _} {Clause0_Neighbours : Type _}
  {Clause0_Own : Type _} {Clause0_Neighbours6 : Type _} {Clause0_Routers6 :
  Type _} {Clause0_Destinations6 : Type _} {Clause0_Owed : Type _}
  {Clause0_OwedUp : Type _} (memoryMemoryInst : memory.Memory M
  Clause0_Addresses Clause0_Neighbours Clause0_Own Clause0_Neighbours6
  Clause0_Routers6 Clause0_Destinations6 Clause0_Owed Clause0_OwedUp)
  (self : Link M Clause0_Addresses Clause0_Neighbours Clause0_Own
  Clause0_Neighbours6 Clause0_Routers6 Clause0_Destinations6 Clause0_Owed
  Clause0_OwedUp) (destination : Std.U128) (size : Std.Usize) (k : Std.Usize) {N : Nat} (hN : self.owed_len.val ≤ N) :
    Bounded (discovery.Link.drop_owed_na_to_loop memoryMemoryInst self destination size k)
      ((self.owed_len.val - k.val) * (9 + 3 * N)) := by
  generalize hk : self.owed_len.val - k.val = m
  induction m using Nat.strong_induction_on generalizing self k with
  | _ m ih =>
    subst hk
    rw [discovery.Link.drop_owed_na_to_loop]
    bound_ite
    · rename_i h
      obtain ⟨next, hn, hv⟩ := Loop.loopIndex_next k self.owed_len (by scalar_tac)
      have left : self.owed_len.val - next.val = self.owed_len.val - k.val - 1 := by scalar_tac
      have IHadvance : Bounded (discovery.Link.drop_owed_na_to_loop memoryMemoryInst self destination size next)
          ((self.owed_len.val - k.val - 1) * (9 + 3 * N)) := by
        have rest := ih _ (by scalar_tac) self next hN rfl
        rw [left] at rest
        exact rest
      have IHpop : ∀ item s' c,
          (Link.pop_owed memoryMemoryInst self k).run = ok ((item, s'), c) →
          Bounded (discovery.Link.drop_owed_na_to_loop memoryMemoryInst s' destination size k)
            ((self.owed_len.val - k.val - 1) * (9 + 3 * N)) := by
        intro item s' c run
        have reduced := Link.pop_owed_len memoryMemoryInst self k run
        have hN' : s'.owed_len.val ≤ N := by omega
        have less : s'.owed_len.val - k.val < self.owed_len.val - k.val := by scalar_tac
        have rest := ih _ less s' k hN' rfl
        have eq : s'.owed_len.val - k.val = self.owed_len.val - k.val - 1 := by omega
        rw [eq] at rest
        exact rest
      have pop := Link.pop_owed_bounded memoryMemoryInst self k hN
      have step := Counted.mul_step (n := self.owed_len.val) (9 + 3 * N) hv (by scalar_tac)
      rw [left] at step
      rw [step]
      clear ih
      bound_done
    · bound_done

theorem discovery.Link.expire_anycast_owed_loop_rounds_le
  {M : Type _} {Clause0_Addresses : Type _} {Clause0_Neighbours : Type _}
  {Clause0_Own : Type _} {Clause0_Neighbours6 : Type _} {Clause0_Routers6 :
  Type _} {Clause0_Destinations6 : Type _} {Clause0_Owed : Type _}
  {Clause0_OwedUp : Type _} (memoryMemoryInst : memory.Memory M
  Clause0_Addresses Clause0_Neighbours Clause0_Own Clause0_Neighbours6
  Clause0_Routers6 Clause0_Destinations6 Clause0_Owed Clause0_OwedUp)
  (self : Link M Clause0_Addresses Clause0_Neighbours Clause0_Own
  Clause0_Neighbours6 Clause0_Routers6 Clause0_Destinations6 Clause0_Owed
  Clause0_OwedUp) (now : Std.U64) (size : Std.Usize) (k : Std.Usize) {N : Nat} (hN : self.owed_len.val ≤ N) :
    Bounded (discovery.Link.expire_anycast_owed_loop memoryMemoryInst self now size k)
      ((self.owed_len.val - k.val) * (11 + 3 * N)) := by
  generalize hk : self.owed_len.val - k.val = m
  induction m using Nat.strong_induction_on generalizing self k with
  | _ m ih =>
    subst hk
    rw [discovery.Link.expire_anycast_owed_loop]
    bound_ite
    · rename_i h
      obtain ⟨next, hn, hv⟩ := Loop.loopIndex_next k self.owed_len (by scalar_tac)
      have left : self.owed_len.val - next.val = self.owed_len.val - k.val - 1 := by scalar_tac
      have IHadvance : Bounded (discovery.Link.expire_anycast_owed_loop memoryMemoryInst self now size next)
          ((self.owed_len.val - k.val - 1) * (11 + 3 * N)) := by
        have rest := ih _ (by scalar_tac) self next hN rfl
        rw [left] at rest
        exact rest
      have IHpop : ∀ item s' c,
          (Link.pop_owed memoryMemoryInst self k).run = ok ((item, s'), c) →
          Bounded (discovery.Link.expire_anycast_owed_loop memoryMemoryInst s' now size k)
            ((self.owed_len.val - k.val - 1) * (11 + 3 * N)) := by
        intro item s' c run
        have reduced := Link.pop_owed_len memoryMemoryInst self k run
        have hN' : s'.owed_len.val ≤ N := by omega
        have less : s'.owed_len.val - k.val < self.owed_len.val - k.val := by scalar_tac
        have rest := ih _ less s' k hN' rfl
        have eq : s'.owed_len.val - k.val = self.owed_len.val - k.val - 1 := by omega
        rw [eq] at rest
        exact rest
      have pop := Link.pop_owed_bounded memoryMemoryInst self k hN
      have step := Counted.mul_step (n := self.owed_len.val) (11 + 3 * N) hv (by scalar_tac)
      rw [left] at step
      rw [step]
      clear ih
      bound_done
    · bound_done

end fictionet_layer_link.Counted
