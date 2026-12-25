import LinkWork.Loops.BroadcastCopy
import LinkWork.Tables
import LinkLayer.Effect.ForgetNeighbourHint
import CoreProofs.Lemmas.Loop.For

/-! # Bounds of visiting a configured neighbour table

The counted helper changes only the hint, and writing one arena keeps the
loop's configured count. The lookup's size stays fixed across the round. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_link.Counted

theorem Link.set_ipv4_broadcasts_loop1_rounds_le
  {M : Type _} {Clause0_Addresses : Type _} {Clause0_Neighbours : Type _}
  {Clause0_Own : Type _} {Clause0_Neighbours6 : Type _} {Clause0_Routers6 :
  Type _} {Clause0_Destinations6 : Type _} {Clause0_Owed : Type _}
  {Clause0_OwedUp : Type _} (memoryMemoryInst : memory.Memory M
  Clause0_Addresses Clause0_Neighbours Clause0_Own Clause0_Neighbours6
  Clause0_Routers6 Clause0_Destinations6 Clause0_Owed Clause0_OwedUp)
  (m : Medium) (i : Std.Usize) (i1 : Std.U32) (a : Array Std.U8 6#usize)
  (t : Clause0_Addresses) (i2 : Std.Usize) (t1 : Clause0_Addresses)
  (i3 : Std.Usize) («at» : Std.Usize) (t2 : Clause0_Neighbours)
  (i4 : Std.Usize) (nh : NeighbourHint) (i5 : Std.U64) (i6 : Std.U64) (serial : Std.U64)
  (n : nd.Nd M Clause0_Addresses Clause0_Neighbours Clause0_Own
  Clause0_Neighbours6 Clause0_Routers6 Clause0_Destinations6 Clause0_Owed
  Clause0_OwedUp) (t3 : Clause0_Owed) (i7 : Std.Usize) (i8 : Std.Usize)
  (t4 : Clause0_OwedUp) (i9 : Std.Usize) (i10 : Std.Usize) (i11 : Std.Usize)
  (i12 : Std.U64) (i13 : Std.U64) (i14 : Std.U64) (w : When) (w1 : When) (w2 : When) (at1 : Std.Usize) :
    Bounded (Link.set_ipv4_broadcasts_loop1 memoryMemoryInst m i i1 a t i2 t1 i3 «at» t2 i4 nh i5 i6 serial n t3 i7 i8 t4 i9 i10 i11 i12 i13 i14 w w1 w2 at1)
      ((i4.val - at1.val) * (12 + spaced.cost + emptied.cost + 2 * «at».val)) := by
  generalize hk : i4.val - at1.val = k
  induction k using Nat.strong_induction_on generalizing t2 nh at1 with
  | _ k ih =>
    subst hk
    rw [Link.set_ipv4_broadcasts_loop1]
    bound_ite
    · rename_i h
      obtain ⟨next, hn, hv⟩ := Loop.loopIndex_next at1 i4 (by scalar_tac)
      have IH : ∀ t2 nh, Bounded (Link.set_ipv4_broadcasts_loop1 memoryMemoryInst m i i1 a t i2 t1 i3 «at» t2 i4 nh i5 i6 serial n t3 i7 i8 t4 i9 i10 i11 i12 i13 i14 w w1 w2 next)
          ((i4.val - next.val) * (12 + spaced.cost + emptied.cost + 2 * «at».val)) :=
        fun t2 nh => ih _ (by scalar_tac) t2 nh next rfl
      let base (rows : Clause0_Neighbours) : Link M Clause0_Addresses Clause0_Neighbours Clause0_Own
          Clause0_Neighbours6 Clause0_Routers6 Clause0_Destinations6 Clause0_Owed Clause0_OwedUp :=
        {
            medium := m,
            receive_limit := i,
            device_mtu := i1,
            address := a,
            addresses := t,
            addresses_len := i2,
            ipv4_broadcasts := t1,
            broadcasts_capacity := i3,
            broadcasts_len := «at»,
            neighbours := rows,
            neighbours_used := i4,
            neighbour_hint := nh,
            keep_ms := i5,
            unreachable_ms := i6,
            resolution_serial := serial,
            nd := n,
            owed := t3,
            owed_start := i7,
            owed_len := i8,
            owed_up := t4,
            owed_up_start := i9,
            owed_up_len := i10,
            upward_notices := i11,
            now := i12,
            due := i13,
            arp_due := i14,
            deferred := w,
            last_deferral := w1,
            prior_deferral := w2
          }
      have IHforgot : ∀ rows s' c,
          (Link.forget_neighbour_hint memoryMemoryInst (base rows) at1).run = ok (s', c) →
          ∀ t5, Bounded (Link.set_ipv4_broadcasts_loop1 memoryMemoryInst s'.medium s'.receive_limit s'.device_mtu s'.address s'.addresses s'.addresses_len s'.ipv4_broadcasts s'.broadcasts_capacity s'.broadcasts_len t5 s'.neighbours_used s'.neighbour_hint s'.keep_ms s'.unreachable_ms s'.resolution_serial s'.nd s'.owed s'.owed_start s'.owed_len s'.owed_up s'.owed_up_start s'.owed_up_len s'.upward_notices s'.now s'.due s'.arp_due s'.deferred s'.last_deferral s'.prior_deferral next)
            ((i4.val - next.val) * (12 + spaced.cost + emptied.cost + 2 * «at».val)) := by
        intro rows s' c run t5
        have native := (Link.forget_neighbour_hint.erase memoryMemoryInst (base rows) at1 s').mpr ⟨c, run⟩
        rw [LinkEffect.forget_neighbour_hint_eq] at native
        simp only [ok.injEq] at native
        rw [← native]
        dsimp only [base, LinkEffect.forgottenHintLink]
        exact IH t5 _
      rw [Counted.mul_step (n := i4.val) (12 + spaced.cost + emptied.cost + 2 * «at».val) hv (by scalar_tac)]
      clear ih
      bound_done
    · bound_done

end fictionet_layer_link.Counted
