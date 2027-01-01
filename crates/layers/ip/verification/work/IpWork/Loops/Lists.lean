import FictionetLayerIpCounted.Configured6_is_duplicate_loop
import FictionetLayerIpCounted.Configured6_on_link_loop
import FictionetLayerIpCounted.Host_holds4_loop
import FictionetLayerIpCounted.Host_holds6_loop
import FictionetLayerIpCounted.Host_on_prefix6_loop
import FictionetLayerIpCounted.Host_testing6_loop
import FictionetLayerIpCounted.multicast_has_group4_loop
import FictionetLayerIpCounted.multicast_has_group6_loop
import FictionetLayerIpCounted.routes_earliest_expiry4_loop
import FictionetLayerIpCounted.routes_earliest_expiry6_loop
import CoreProofs.Lemmas.CountedBound
import CoreProofs.Lemmas.Loop.For

/-! # Bounds for simple address and route list walks -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_ip.Counted

theorem Host.holds4_loop_rounds_le (n : Usize) (addr : U32)
    (addrs : Slice Cidr4) (j : Usize) :
    Bounded (Host.holds4_loop n addr addrs j) (n.val - j.val) := by
  generalize hk : n.val - j.val = k
  induction k using Nat.strong_induction_on generalizing addr addrs j with
  | _ k ih =>
    subst hk
    rw [Host.holds4_loop]
    bound_ite
    · rename_i h
      obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next j n (by scalar_tac)
      have IH : ∀ a addrs, Bounded (Host.holds4_loop n a addrs nxt) (n.val - nxt.val) :=
        fun a addrs => ih _ (by scalar_tac) a addrs nxt rfl
      clear ih
      bound_done
    · bound_done

theorem Host.holds6_loop_rounds_le (n : Usize) (addr : U128)
    (addrs : Slice Cidr6) (j : Usize) :
    Bounded (Host.holds6_loop n addr addrs j) (n.val - j.val) := by
  generalize hk : n.val - j.val = k
  induction k using Nat.strong_induction_on generalizing addr addrs j with
  | _ k ih =>
    subst hk
    rw [Host.holds6_loop]
    bound_ite
    · rename_i h
      obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next j n (by scalar_tac)
      have IH : ∀ a addrs, Bounded (Host.holds6_loop n a addrs nxt) (n.val - nxt.val) :=
        fun a addrs => ih _ (by scalar_tac) a addrs nxt rfl
      clear ih
      bound_done
    · bound_done

theorem Host.on_prefix6_loop_rounds_le (n : Usize) (addr : U128)
    (addrs : Slice Cidr6) (j : Usize) (hit : Bool) :
    Bounded (Host.on_prefix6_loop n addr addrs j hit) ((n.val - j.val) * 2) := by
  generalize hk : n.val - j.val = k
  induction k using Nat.strong_induction_on generalizing j hit with
  | _ k ih =>
    subst hk
    rw [Host.on_prefix6_loop]
    bound_ite
    · rename_i h
      obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next j n (by scalar_tac)
      have IH : ∀ b, Bounded (Host.on_prefix6_loop n addr addrs nxt b) ((n.val - nxt.val) * 2) :=
        fun b => ih _ (by scalar_tac) nxt b rfl
      clear ih
      bound_done
    · bound_done

/-- `Configured6::is_duplicate` reads each configured address once. -/
theorem Configured6.is_duplicate_loop_rounds_le (six : Configured6) (address : U128) (j : Usize) :
    Bounded (Configured6.is_duplicate_loop six address j) (1 + 2 * (8 - j.val)) := by
  have places : 2#usize * ADDRESSES = ok 8#usize := by
    unfold ADDRESSES
    obtain ⟨_, run, value⟩ := Library.ok_of_spec (Usize.mul_spec (x := 2#usize) (y := 4#usize) (by scalar_tac))
    rw [run]; exact congrArg ok (UScalar.eq_of_val_eq value)
  generalize hk : 8 - j.val = k
  induction k using Nat.strong_induction_on generalizing j with
  | _ k ih =>
    subst hk
    rw [Configured6.is_duplicate_loop]
    unfold CONFIGURED6
    simp only [Counted.c_bind_assoc]
    bound_bind
    bound_bind
    bound_ite
    · rename_i h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next j 8#usize (by scalar_tac)
      have IH := ih _ (by scalar_tac) nxt rfl
      clear ih
      bound_done
    · bound_done
    · omega

/-- `Configured6::on_link` reads each configured address once. -/
theorem Configured6.on_link_loop_rounds_le (six : Configured6) (destination : U128) (j : Usize) :
    Bounded (Configured6.on_link_loop six destination j) (1 + 3 * (8 - j.val)) := by
  have places : 2#usize * ADDRESSES = ok 8#usize := by
    unfold ADDRESSES
    obtain ⟨_, run, value⟩ := Library.ok_of_spec (Usize.mul_spec (x := 2#usize) (y := 4#usize) (by scalar_tac))
    rw [run]; exact congrArg ok (UScalar.eq_of_val_eq value)
  generalize hk : 8 - j.val = k
  induction k using Nat.strong_induction_on generalizing j with
  | _ k ih =>
    subst hk
    rw [Configured6.on_link_loop]
    unfold CONFIGURED6
    simp only [Counted.c_bind_assoc]
    bound_bind
    bound_bind
    bound_ite
    · rename_i h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next j 8#usize (by scalar_tac)
      have IH := ih _ (by scalar_tac) nxt rfl
      clear ih
      bound_done
    · bound_done
    · omega

theorem Host.testing6_loop_rounds_le (addr : U128) (six : Configured6) (j : Usize) :
    Bounded (Host.testing6_loop addr six j) (1 + 2 * (8 - j.val)) := by
  have places : 2#usize * ADDRESSES = ok 8#usize := by
    unfold ADDRESSES
    obtain ⟨_, run, value⟩ := Library.ok_of_spec (Usize.mul_spec (x := 2#usize) (y := 4#usize) (by scalar_tac))
    rw [run]; exact congrArg ok (UScalar.eq_of_val_eq value)
  generalize hk : 8 - j.val = k
  induction k using Nat.strong_induction_on generalizing j with
  | _ k ih =>
    subst hk
    rw [Host.testing6_loop]
    unfold CONFIGURED6
    simp only [Counted.c_bind_assoc]
    bound_bind
    bound_bind
    bound_ite
    · rename_i h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next j 8#usize (by scalar_tac)
      have IH := ih _ (by scalar_tac) nxt rfl
      clear ih
      bound_done
    · bound_done
    · omega

theorem multicast.has_group4_loop_rounds_le (groups : Slice U32) (n : Usize)
    (group : U32) (j : Usize) (found : Bool) :
    Bounded (multicast.has_group4_loop groups n group j found) (n.val - j.val) := by
  generalize hk : n.val - j.val = k
  induction k using Nat.strong_induction_on generalizing found j with
  | _ k ih =>
    subst hk
    rw [multicast.has_group4_loop]
    bound_ite
    · rename_i h
      obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next j n (by scalar_tac)
      have IH : ∀ found, Bounded (multicast.has_group4_loop groups n group nxt found)
          (n.val - nxt.val) := fun found => ih _ (by scalar_tac) nxt found rfl
      clear ih
      bound_done
    · bound_done

theorem multicast.has_group6_loop_rounds_le (groups : Slice U128) (n : Usize)
    (group : U128) (j : Usize) (found : Bool) :
    Bounded (multicast.has_group6_loop groups n group j found) (n.val - j.val) := by
  generalize hk : n.val - j.val = k
  induction k using Nat.strong_induction_on generalizing found j with
  | _ k ih =>
    subst hk
    rw [multicast.has_group6_loop]
    bound_ite
    · rename_i h
      obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next j n (by scalar_tac)
      have IH : ∀ found, Bounded (multicast.has_group6_loop groups n group nxt found)
          (n.val - nxt.val) := fun found => ih _ (by scalar_tac) nxt found rfl
      clear ih
      bound_done
    · bound_done

theorem routes.earliest_expiry4_loop_rounds_le (table : Slice routes.Route4)
    (now : U64) (n : Usize) (earliest : U64) (j : Usize) :
    Bounded (routes.earliest_expiry4_loop table now n earliest j) (n.val - j.val) := by
  generalize hk : n.val - j.val = k
  induction k using Nat.strong_induction_on generalizing earliest j with
  | _ k ih =>
    subst hk
    rw [routes.earliest_expiry4_loop]
    bound_ite
    · rename_i h
      obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next j n (by scalar_tac)
      have IH : ∀ e, Bounded (routes.earliest_expiry4_loop table now n e nxt)
          (n.val - nxt.val) := fun e => ih _ (by scalar_tac) e nxt rfl
      clear ih
      bound_done
    · bound_done

theorem routes.earliest_expiry6_loop_rounds_le (table : Slice routes.Route6)
    (now : U64) (n : Usize) (earliest : U64) (j : Usize) :
    Bounded (routes.earliest_expiry6_loop table now n earliest j) (n.val - j.val) := by
  generalize hk : n.val - j.val = k
  induction k using Nat.strong_induction_on generalizing earliest j with
  | _ k ih =>
    subst hk
    rw [routes.earliest_expiry6_loop]
    bound_ite
    · rename_i h
      obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next j n (by scalar_tac)
      have IH : ∀ e, Bounded (routes.earliest_expiry6_loop table now n e nxt)
          (n.val - nxt.val) := fun e => ih _ (by scalar_tac) e nxt rfl
      clear ih
      bound_done
    · bound_done

end fictionet_layer_ip.Counted
