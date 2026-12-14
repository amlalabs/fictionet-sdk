import FictionetLayerLinkCounted.Link_next_arp_loop
import CoreProofs.Lemmas.Loop.For

/-! # Work of reading the next address table deadline -/

open Aeneas Aeneas.Std Result Counted
set_option autoImplicit false

namespace fictionet_layer_link.Counted

theorem Link.next_arp_loop_rounds_le
  {M : Type _} {Clause0_Addresses : Type _} {Clause0_Neighbours : Type _}
  {Clause0_Own : Type _} {Clause0_Neighbours6 : Type _} {Clause0_Routers6 :
  Type _} {Clause0_Destinations6 : Type _} {Clause0_Owed : Type _}
  {Clause0_OwedUp : Type _} (memoryMemoryInst : memory.Memory M
  Clause0_Addresses Clause0_Neighbours Clause0_Own Clause0_Neighbours6
  Clause0_Routers6 Clause0_Destinations6 Clause0_Owed Clause0_OwedUp)
  (m : Medium) (i : Std.Usize) (i1 : Std.U32) (a : Array Std.U8 6#usize)
  (t : Clause0_Addresses) (i2 : Std.Usize) (t1 : Clause0_Addresses)
  (i3 : Std.Usize) (i4 : Std.Usize) (t2 : Clause0_Neighbours) (i5 : Std.Usize)
  (nh : NeighbourHint) (i6 : Std.U64) (i7 : Std.U64) (serial : Std.U64)
  (n : nd.Nd M Clause0_Addresses Clause0_Neighbours Clause0_Own
  Clause0_Neighbours6 Clause0_Routers6 Clause0_Destinations6 Clause0_Owed
  Clause0_OwedUp) (t3 : Clause0_Owed) (i8 : Std.Usize) (i9 : Std.Usize)
  (t4 : Clause0_OwedUp) (i10 : Std.Usize) (i11 : Std.Usize) (i12 : Std.Usize)
  (i13 : Std.U64) (i14 : Std.U64) (i15 : Std.U64) (w : When) (w1 : When) (w2 : When) (count : Std.Usize)
  (due : Std.U64) («at» : Std.Usize) :
    Bounded (Link.next_arp_loop memoryMemoryInst m i i1 a t i2 t1 i3 i4 t2 i5 nh i6 i7 serial n t3 i8 i9 t4 i10 i11 i12 i13 i14 i15 w w1 w2 count due «at»)
      ((count.val - «at».val) * (2 + spaced_from.cost + Link.ready_at.cost)) := by
  generalize hk : count.val - «at».val = k
  induction k using Nat.strong_induction_on generalizing due «at» with
  | _ k ih =>
    subst hk
    rw [Link.next_arp_loop]
    bound_ite
    · rename_i h
      obtain ⟨next, hn, hv⟩ := Loop.loopIndex_next «at» count (by scalar_tac)
      have IH : ∀ due, Bounded (Link.next_arp_loop memoryMemoryInst m i i1 a t i2 t1 i3 i4 t2 i5 nh i6 i7 serial n t3 i8 i9 t4 i10 i11 i12 i13 i14 i15 w w1 w2 count due next)
          ((count.val - next.val) * (2 + spaced_from.cost + Link.ready_at.cost)) := fun due => ih _ (by scalar_tac) due next rfl
      clear ih
      bound_done
    · bound_done

theorem Link.next_arp.work
  {M : Type _} {Clause0_Addresses : Type _} {Clause0_Neighbours : Type _}
  {Clause0_Own : Type _} {Clause0_Neighbours6 : Type _} {Clause0_Routers6 :
  Type _} {Clause0_Destinations6 : Type _} {Clause0_Owed : Type _}
  {Clause0_OwedUp : Type _} (memoryMemoryInst : memory.Memory M
  Clause0_Addresses Clause0_Neighbours Clause0_Own Clause0_Neighbours6
  Clause0_Routers6 Clause0_Destinations6 Clause0_Owed Clause0_OwedUp)
  (self : Link M Clause0_Addresses Clause0_Neighbours Clause0_Own
  Clause0_Neighbours6 Clause0_Routers6 Clause0_Destinations6 Clause0_Owed
  Clause0_OwedUp) {N : Nat}
    (hN : ∀ count, fictionet_layer_link.Link.neighbours_len memoryMemoryInst self =
      ok count → count.val ≤ N) :
    Bounded (Link.next_arp memoryMemoryInst self) (1 + (Link.neighbours_len.cost + N * (2 + spaced_from.cost + Link.ready_at.cost))) := by
  unfold Link.next_arp
  apply Bounded.bind_tick
  split
  · exact Bounded.pure_le _ _
  · apply Bounded.bind_dep (Link.neighbours_len.bounded memoryMemoryInst self)
    intro count w hrun
    have native := (Link.neighbours_len.erase memoryMemoryInst self count).mpr ⟨w, hrun⟩
    have hcount := hN count native
    bound_done

end fictionet_layer_link.Counted
