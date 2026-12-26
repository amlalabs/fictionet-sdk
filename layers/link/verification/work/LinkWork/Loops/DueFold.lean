import FictionetLayerLinkCounted.discovery_Link_next_due_loop0
import CoreProofs.Lemmas.Loop.For

/-! # Deadline folds

Each fold advances its table index once a round. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_link.Counted

theorem discovery.Link.next_due_loop0_rounds_le
  (due : Std.U64) (owned : Slice nd.Own) («at» : Std.Usize) :
    Bounded (discovery.Link.next_due_loop0 due owned «at»)
      ((Slice.len owned).val - «at».val) := by
  generalize hk : (Slice.len owned).val - «at».val = k
  induction k using Nat.strong_induction_on generalizing due «at» with
  | _ k ih =>
    subst hk
    rw [discovery.Link.next_due_loop0]
    bound_ite
    · rename_i h
      obtain ⟨next, hn, hv⟩ := Loop.loopIndex_next «at» (Slice.len owned) (by scalar_tac)
      have IH : ∀ due, Bounded (discovery.Link.next_due_loop0 due owned next)
          ((Slice.len owned).val - next.val) := fun due => ih _ (by scalar_tac) due next rfl
      clear ih
      bound_done
    · bound_done

theorem discovery.Link.next_due_loop1_rounds_le
  {M : Type _} {Clause0_Addresses : Type _} {Clause0_Neighbours : Type _}
  {Clause0_Own : Type _} {Clause0_Neighbours6 : Type _} {Clause0_Routers6 :
  Type _} {Clause0_Destinations6 : Type _} {Clause0_Owed : Type _}
  {Clause0_OwedUp : Type _} (memoryMemoryInst : memory.Memory M
  Clause0_Addresses Clause0_Neighbours Clause0_Own Clause0_Neighbours6
  Clause0_Routers6 Clause0_Destinations6 Clause0_Owed Clause0_OwedUp)
  (m : Medium) (i : Std.Usize) (i1 : Std.U32) (a : Array Std.U8 6#usize)
  (t : Clause0_Addresses) (i2 : Std.Usize) (t1 : Clause0_Addresses)
  (i3 : Std.Usize) (i4 : Std.Usize) (t2 : Clause0_Neighbours) (i5 : Std.Usize)
  (nh : NeighbourHint) (i6 : Std.U64) (i7 : Std.U64) (serial : Std.U64) (t3 : Clause0_Own)
  (i8 : Std.Usize) (t4 : Clause0_Neighbours6) (t5 : Clause0_Routers6)
  (i9 : Std.U64) (i10 : Std.U64) (i11 : Std.U64) (i12 : Std.U8) (i13 : Std.U32)
  (i14 : Std.U8) (i15 : Std.U8) (i16 : Std.U64)
  (s : fictionet_core.entropy.Stream fictionet_core.entropy.ChaCha20)
  (s1 : fictionet_core.entropy.Stream fictionet_core.entropy.ChaCha20)
  (i17 : Std.U64) (routerTold : Std.U128) (routerNext : Std.Usize) (t6 : Clause0_Destinations6) (e : nd.Enabled) (i18 : Std.U64)
  (i19 : Std.U64) (w : When) (w1 : unheld.Unheld) (i20 : Std.Usize) (t7 : Clause0_Owed)
  (i21 : Std.Usize) (i22 : Std.Usize) (t8 : Clause0_OwedUp) (i23 : Std.Usize)
  (i24 : Std.Usize) (i25 : Std.Usize) (i26 : Std.U64) (i27 : Std.U64)
  (i28 : Std.U64) (w2 : When) (w3 : When) (w4 : When) (due : Std.U64) (cache : Slice nd.Neighbour6)
  (place : Std.Usize) {D : Nat}
  (nsDueCost : ∀ (l : Link M Clause0_Addresses Clause0_Neighbours Clause0_Own Clause0_Neighbours6
    Clause0_Routers6 Clause0_Destinations6 Clause0_Owed Clause0_OwedUp) (n : nd.Neighbour6),
    l.nd = nd.Nd.mk t3 i8 t4 t5 i9 i10 i11 i12 i13 i14 i15 i16 s s1 i17 routerTold routerNext
      t6 e i18 i19 w w1 i20 →
    Bounded (discovery.Link.ns_due memoryMemoryInst l n) D) :
    Bounded (discovery.Link.next_due_loop1 memoryMemoryInst m i i1 a t i2 t1 i3 i4 t2 i5 nh i6 i7 serial t3 i8 t4 t5 i9 i10 i11 i12 i13 i14 i15 i16 s s1 i17 routerTold routerNext t6 e i18 i19 w w1 i20 t7 i21 i22 t8 i23 i24 i25 i26 i27 i28 w2 w3 w4 due cache place)
      (((Slice.len cache).val - place.val) * (1 + D)) := by
  have hns : ∀ n, Bounded (discovery.Link.ns_due memoryMemoryInst
      (Link.mk m i i1 a t i2 t1 i3 i4 t2 i5 nh i6 i7 serial
        (nd.Nd.mk t3 i8 t4 t5 i9 i10 i11 i12 i13 i14 i15 i16 s s1 i17 routerTold routerNext
          t6 e i18 i19 w w1 i20)
        t7 i21 i22 t8 i23 i24 i25 i26 i27 i28 w2 w3 w4) n) D :=
    fun n => nsDueCost _ n rfl
  generalize hk : (Slice.len cache).val - place.val = k
  induction k using Nat.strong_induction_on generalizing due place with
  | _ k ih =>
    subst hk
    rw [discovery.Link.next_due_loop1]
    bound_ite
    · rename_i h
      obtain ⟨next, hn, hv⟩ := Loop.loopIndex_next place (Slice.len cache) (by scalar_tac)
      have IH : ∀ due, Bounded (discovery.Link.next_due_loop1 memoryMemoryInst m i i1 a t i2 t1 i3 i4 t2 i5 nh i6 i7 serial t3 i8 t4 t5 i9 i10 i11 i12 i13 i14 i15 i16 s s1 i17 routerTold routerNext t6 e i18 i19 w w1 i20 t7 i21 i22 t8 i23 i24 i25 i26 i27 i28 w2 w3 w4 due cache next)
          (((Slice.len cache).val - next.val) * (1 + D)) := fun due => ih _ (by scalar_tac) due next rfl
      have remaining : (Slice.len cache).val - place.val = ((Slice.len cache).val - next.val) + 1 := by scalar_tac
      rw [remaining, Nat.add_mul, Nat.one_mul]
      clear ih nsDueCost
      bound_done
    · bound_done

theorem discovery.Link.next_due_loop2_rounds_le
  (due : Std.U64) (routers : Slice nd.Router6) (r : Std.Usize) :
    Bounded (discovery.Link.next_due_loop2 due routers r)
      ((Slice.len routers).val - r.val) := by
  generalize hk : (Slice.len routers).val - r.val = k
  induction k using Nat.strong_induction_on generalizing due r with
  | _ k ih =>
    subst hk
    rw [discovery.Link.next_due_loop2]
    bound_ite
    · rename_i h
      obtain ⟨next, hn, hv⟩ := Loop.loopIndex_next r (Slice.len routers) (by scalar_tac)
      have IH : ∀ due, Bounded (discovery.Link.next_due_loop2 due routers next)
          ((Slice.len routers).val - next.val) := fun due => ih _ (by scalar_tac) due next rfl
      clear ih
      bound_done
    · bound_done

end fictionet_layer_link.Counted
