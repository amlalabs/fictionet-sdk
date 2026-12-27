import FictionetLayerLinkCounted.nd_Nd_victim_loop
import LinkWork.Tables
import CoreProofs.Lemmas.Loop.For

/-! # Bounds of the ranked table search -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_link.Counted

theorem nd.Nd.victim_loop_rounds_le
  {M : Type _} {Clause0_Addresses : Type _} {Clause0_Neighbours : Type _}
  {Clause0_Own : Type _} {Clause0_Neighbours6 : Type _} {Clause0_Routers6 :
  Type _} {Clause0_Destinations6 : Type _} {Clause0_Owed : Type _}
  {Clause0_OwedUp : Type _} (memoryMemoryInst : memory.Memory M
  Clause0_Addresses Clause0_Neighbours Clause0_Own Clause0_Neighbours6
  Clause0_Routers6 Clause0_Destinations6 Clause0_Owed Clause0_OwedUp)
  (t : Clause0_Own) (i : Std.Usize) (t1 : Clause0_Neighbours6)
  (t2 : Clause0_Routers6) (i1 : Std.U64) (i2 : Std.U64) (i3 : Std.U64)
  (i4 : Std.U8) (i5 : Std.U32) (i6 : Std.U8) (i7 : Std.U8) (i8 : Std.U64)
  (s : fictionet_core.entropy.Stream fictionet_core.entropy.ChaCha20)
  (s1 : fictionet_core.entropy.Stream fictionet_core.entropy.ChaCha20)
  (i9 : Std.U64) (routerTold : Std.U128) (routerNext : Std.Usize) (t3 : Clause0_Destinations6) (e : nd.Enabled) (i10 : Std.U64)
  (i11 : Std.U64) (w : When) (w1 : unheld.Unheld) (i12 : Std.Usize) (claim : nd.Claim) (count : Std.Usize)
  (cache : Slice nd.Neighbour6) (best : Std.Usize)
  (best_rank : Std.U8) (best_age : Std.U64) («at» : Std.Usize) {R : Nat}
    (hR : ∀ routers, memoryMemoryInst.coreconvertAsRefSelf_Routers6SliceRouter6Inst.as_ref
      t2 = ok routers → (Slice.len routers).val ≤ R) :
    Bounded (nd.Nd.victim_loop memoryMemoryInst t i t1 t2 i1 i2 i3 i4 i5 i6 i7 i8 s s1 i9 routerTold routerNext t3 e i10 i11 w w1 i12 claim count cache best best_rank best_age «at»)
      ((count.val - «at».val) * (3 + nd.place_rank.cost + nd.place_age.cost + nd.may_take.cost + R)) := by
  generalize hk : count.val - «at».val = k
  induction k using Nat.strong_induction_on generalizing best best_rank best_age «at» with
  | _ k ih =>
    subst hk
    rw [nd.Nd.victim_loop]
    bound_ite
    · rename_i h
      obtain ⟨next, hn, hv⟩ := Loop.loopIndex_next «at» count (by scalar_tac)
      have IH : ∀ best best_rank best_age, Bounded
          (nd.Nd.victim_loop memoryMemoryInst t i t1 t2 i1 i2 i3 i4 i5 i6 i7 i8 s s1 i9 routerTold routerNext t3 e i10 i11 w w1 i12 claim count cache best best_rank best_age next)
          ((count.val - next.val) * (3 + nd.place_rank.cost + nd.place_age.cost + nd.may_take.cost + R)) :=
        fun best best_rank best_age => ih _ (by scalar_tac) best best_rank best_age next rfl
      rw [Counted.mul_step (n := count.val) (3 + nd.place_rank.cost + nd.place_age.cost + nd.may_take.cost + R) hv (by scalar_tac)]
      clear ih
      bound_done
    · bound_done

end fictionet_layer_link.Counted
