import FictionetLayerLinkCounted.discovery_Link_ready_dad_loop
import FictionetLayerLinkCounted.discovery_Link_ready_ns_loop
import FictionetLayerLinkCounted.Link_wanted_loop
import CoreProofs.Lemmas.Loop.For

/-! # Rounds of selection scans -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_link.Counted

theorem discovery.Link.ready_dad_loop_rounds_le
  (now : Std.U64) (transmits : Std.U32) (retrans_ms : Std.U64)
  (owned : Slice nd.Own) («at» : Std.Usize) :
    Bounded (discovery.Link.ready_dad_loop now transmits retrans_ms owned «at»)
      (((Slice.len owned).val - «at».val) * (1 + elapsed.cost + when_elapsed.cost)) := by
  generalize hk : (Slice.len owned).val - «at».val = k
  induction k using Nat.strong_induction_on generalizing «at» with
  | _ k ih =>
    subst hk
    rw [discovery.Link.ready_dad_loop]
    bound_ite
    · rename_i h
      obtain ⟨next, hn, hv⟩ := Loop.loopIndex_next «at» (Slice.len owned) (by scalar_tac)
      have IH : Bounded (discovery.Link.ready_dad_loop now transmits retrans_ms owned next)
          (((Slice.len owned).val - next.val) * (1 + elapsed.cost + when_elapsed.cost)) := ih _ (by scalar_tac) next rfl
      clear ih
      bound_done
    · bound_done

theorem discovery.Link.ready_ns_loop_rounds_le
  {M : Type _} {Clause0_Addresses : Type _} {Clause0_Neighbours : Type _}
  {Clause0_Own : Type _} {Clause0_Neighbours6 : Type _} {Clause0_Routers6 :
  Type _} {Clause0_Destinations6 : Type _} {Clause0_Owed : Type _}
  {Clause0_OwedUp : Type _} (memoryMemoryInst : memory.Memory M
  Clause0_Addresses Clause0_Neighbours Clause0_Own Clause0_Neighbours6
  Clause0_Routers6 Clause0_Destinations6 Clause0_Owed Clause0_OwedUp)
  (m : Medium) (i : Std.Usize) (i1 : Std.U32) (a : Array Std.U8 6#usize)
  (t : Clause0_Addresses) (i2 : Std.Usize) (t1 : Clause0_Addresses)
  (i3 : Std.Usize) (i4 : Std.Usize) (t2 : Clause0_Neighbours) (i5 : Std.Usize)
  (nh : NeighbourHint) (i6 : Std.U64) (i7 : Std.U64) (t3 : Clause0_Own)
  (i8 : Std.Usize) (t4 : Clause0_Neighbours6) (t5 : Clause0_Routers6)
  (i9 : Std.U64) (i10 : Std.U64) (i11 : Std.U64) (i12 : Std.U8) (i13 : Std.U32)
  (i14 : Std.U8) (i15 : Std.U8) (i16 : Std.U64)
  (s : fictionet_core.entropy.Stream fictionet_core.entropy.ChaCha20)
  (s1 : fictionet_core.entropy.Stream fictionet_core.entropy.ChaCha20)
  (i17 : Std.U64) (routerTold : Std.U128) (routerNext : Std.Usize) (t6 : Clause0_Destinations6) (e : nd.Enabled) (i18 : Std.U64)
  (i19 : Std.U64) (w : When) (w1 : unheld.Unheld) (i20 : Std.Usize) (t7 : Clause0_Owed)
  (i21 : Std.Usize) (i22 : Std.Usize) (t8 : Clause0_OwedUp) (i23 : Std.Usize)
  (i24 : Std.Usize) (i25 : Std.Usize) (i26 : Std.U64) (i27 : Std.U64)
  (i28 : Std.U64) (w2 : When) (w3 : When) (w4 : When) (now : Std.U64) (count : Std.Usize)
  (cache : Slice nd.Neighbour6) (next : Std.Usize) (next_at : Std.U64) (place : Std.Usize) :
    Bounded (discovery.Link.ready_ns_loop memoryMemoryInst m i i1 a t i2 t1 i3 i4 t2 i5 nh i6 i7 t3 i8 t4 t5 i9 i10 i11 i12 i13 i14 i15 i16 s s1 i17 routerTold routerNext t6 e i18 i19 w w1 i20 t7 i21 i22 t8 i23 i24 i25 i26 i27 i28 w2 w3 w4 now count cache next next_at place)
      ((count.val - place.val) * (1 + discovery.Link.ns_ready.cost + discovery.Link.ns_ready_at.cost)) := by
  generalize hk : count.val - place.val = k
  induction k using Nat.strong_induction_on generalizing next next_at place with
  | _ k ih =>
    subst hk
    rw [discovery.Link.ready_ns_loop]
    bound_ite
    · rename_i h
      obtain ⟨place1, hn, hv⟩ := Loop.loopIndex_next place count (by scalar_tac)
      have IH : ∀ next next_at, Bounded (discovery.Link.ready_ns_loop memoryMemoryInst m i i1 a t i2 t1 i3 i4 t2 i5 nh i6 i7 t3 i8 t4 t5 i9 i10 i11 i12 i13 i14 i15 i16 s s1 i17 routerTold routerNext t6 e i18 i19 w w1 i20 t7 i21 i22 t8 i23 i24 i25 i26 i27 i28 w2 w3 w4 now count cache next next_at place1)
          ((count.val - place1.val) * (1 + discovery.Link.ns_ready.cost + discovery.Link.ns_ready_at.cost)) := fun _ _ => ih _ (by scalar_tac) _ _ place1 rfl
      clear ih
      bound_done
    · bound_done

theorem Link.wanted_loop_rounds_le
  {M : Type _} {Clause0_Addresses : Type _} {Clause0_Neighbours : Type _}
  {Clause0_Own : Type _} {Clause0_Neighbours6 : Type _} {Clause0_Routers6 :
  Type _} {Clause0_Destinations6 : Type _} {Clause0_Owed : Type _}
  {Clause0_OwedUp : Type _} (memoryMemoryInst : memory.Memory M
  Clause0_Addresses Clause0_Neighbours Clause0_Own Clause0_Neighbours6
  Clause0_Routers6 Clause0_Destinations6 Clause0_Owed Clause0_OwedUp)
  (m : Medium) (i : Std.Usize) (i1 : Std.U32) (a : Array Std.U8 6#usize)
  (t : Clause0_Addresses) (i2 : Std.Usize) (t1 : Clause0_Addresses)
  (i3 : Std.Usize) (i4 : Std.Usize) (t2 : Clause0_Neighbours) (i5 : Std.Usize)
  (nh : NeighbourHint) (i6 : Std.U64) (i7 : Std.U64)
  (n : nd.Nd M Clause0_Addresses Clause0_Neighbours Clause0_Own
  Clause0_Neighbours6 Clause0_Routers6 Clause0_Destinations6 Clause0_Owed
  Clause0_OwedUp) (t3 : Clause0_Owed) (i8 : Std.Usize) (i9 : Std.Usize)
  (t4 : Clause0_OwedUp) (i10 : Std.Usize) (i11 : Std.Usize) (i12 : Std.Usize)
  (i13 : Std.U64) (i14 : Std.U64) (i15 : Std.U64) (w : When) (w1 : When)
  (w2 : When) (now : Std.U64) (count : Std.Usize) (next : Std.Usize)
  («at» : Std.Usize) :
    Bounded (Link.wanted_loop memoryMemoryInst m i i1 a t i2 t1 i3 i4 t2 i5 nh i6 i7 n t3 i8 i9 t4 i10 i11 i12 i13 i14 i15 w w1 w2 now count next «at»)
      ((count.val - «at».val) * (2 + pending.cost + spaced.cost + 2 * Link.ready_at.cost)) := by
  generalize hk : count.val - «at».val = k
  induction k using Nat.strong_induction_on generalizing next «at» with
  | _ k ih =>
    subst hk
    rw [Link.wanted_loop]
    bound_ite
    · rename_i h
      obtain ⟨at1, hn, hv⟩ := Loop.loopIndex_next «at» count (by scalar_tac)
      have IH : ∀ next, Bounded (Link.wanted_loop memoryMemoryInst m i i1 a t i2 t1 i3 i4 t2 i5 nh i6 i7 n t3 i8 i9 t4 i10 i11 i12 i13 i14 i15 w w1 w2 now count next at1)
          ((count.val - at1.val) * (2 + pending.cost + spaced.cost + 2 * Link.ready_at.cost)) := fun _ => ih _ (by scalar_tac) _ at1 rfl
      clear ih
      bound_done
    · bound_done

end fictionet_layer_link.Counted
