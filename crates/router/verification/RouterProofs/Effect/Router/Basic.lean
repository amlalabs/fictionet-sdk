import FictionetRouter.Groups.router_refused
import FictionetRouter.Groups.router_leaves_by
import FictionetRouter.Groups.router_is_same
import FictionetRouter.Groups.router_is_to_one
import FictionetRouter.Groups.router_fits
import FictionetRouter.Groups.router_all_fit_loop
import CoreProofs.Lemmas.Loop.For

/-! # Pure helpers of `router/src/router.rs`

Exact specifications for `refused`, `leaves_by`, `is_same`, `is_to_one`,
`fits`, and `all_fit`. -/

open Aeneas Aeneas.Std Result fictionet_router

set_option autoImplicit false

namespace RouterProofs.Effect.Router

theorem refused_ok (r : rules.Refusal) :
    router.refused r = ok (match r with
      | .Drop => table.Fate.Drop table.End.Refused
      | .Reject => table.Fate.Tell table.End.Refused message.Report.Refused) := by
  cases r <;> rfl

theorem leaves_by_ok (hop : rules.Hop) (port : Usize) :
    router.leaves_by hop port = ok (match hop with
      | .Host => false
      | .Port by_ _ => decide (by_ = port)) := by
  cases hop <;> rfl

theorem is_same_ok (a b : rules.Origin) :
    router.is_same a b = ok (match a, b with
      | .Host, .Host => true
      | .Port a1, .Port b1 => decide (a1 = b1)
      | _, _ => false) := by
  cases a <;> cases b <;> rfl

theorem is_to_one_ok (link : fictionet_interface_packets.LinkCast) :
    router.is_to_one link = ok (match link with
      | .Unicast => true
      | .Multicast | .Broadcast => false) := by
  cases link <;> rfl

theorem fits_ok {D : Type} (port : interface.Port D) (len : Usize) :
    router.fits port len = ok (match port.used with
      | none => true
      | some used => decide (used.device_mtu <= len)) := by
  unfold router.fits
  cases port.used with
  | none => rfl
  | some used => simp [interface.Used.impl.device_mtu]

theorem fits_true_iff {D : Type} (port : interface.Port D) (len : Usize) :
    router.fits port len = ok true ↔
      ∀ used, port.used = some used → used.device_mtu.val ≤ len.val := by
  rw [fits_ok]
  cases h : port.used with
  | none => simp
  | some used =>
    simp only [ok.injEq, decide_eq_true_eq, Option.some.injEq, forall_eq']
    rfl

theorem all_fit_loop_ok {D : Type} (ports : Slice (interface.Port D)) (len «at» : Usize) :
    ∃ b, router.all_fit_loop ports len «at» = ok b ∧
      (b = true ↔ ∀ (k : Nat) p used, «at».val ≤ k → k < ports.length →
        ports.val[k]? = some p → p.used = some used → used.device_mtu.val ≤ len.val) := by
  generalize hk : ports.length - «at».val = k
  induction k using Nat.strong_induction_on generalizing «at» with
  | _ k ih =>
    subst hk
    rw [router.all_fit_loop.eq_def]
    by_cases hlt : «at» < Slice.len ports
    · rw [ite_eq_left hlt]
      have hatLt : «at».val < ports.length := by
        have h1 : «at».val < (Slice.len ports).val := hlt
        have h2 : (Slice.len ports).val = ports.length := by simp [Slice.len]
        omega
      obtain ⟨p, hp, hpeq⟩ := Library.ok_of_spec (Slice.index_usize_spec ports «at» hatLt)
      rw [hp, Std.bind_ok, fits_ok, Std.bind_ok]
      cases hfit : (match p.used with | none => true | some used => decide (used.device_mtu <= len)) with
      | false =>
        refine ⟨false, by simp, ⟨fun h => Bool.noConfusion h, fun hall => ?_⟩⟩
        cases hu : p.used with
        | none => rw [hu] at hfit; cases hfit
        | some used =>
          rw [hu] at hfit
          have hle := hall «at».val p used (Nat.le_refl _) hatLt
            (by rw [List.getElem?_eq_getElem hatLt, ← hpeq]) hu
          have hgt : ¬ used.device_mtu.val ≤ len.val := by
            simpa [decide_eq_false_iff_not] using hfit
          exact (hgt hle).elim
      | true =>
        obtain ⟨at1, hat1, hat1v⟩ := Loop.loopIndex_next «at» (Slice.len ports) hlt
        simp only [↓reduceIte, hat1, Std.bind_ok]
        obtain ⟨b, hloop, hiff⟩ := ih (ports.length - at1.val) (by omega) at1 rfl
        refine ⟨b, hloop, hiff.trans ⟨fun hrest k' p' used hge hk' hget hu => ?_,
          fun hall k' p' used hge hk' hget hu => hall k' p' used (by omega) hk' hget hu⟩⟩
        by_cases heq : k' = «at».val
        · subst heq
          rw [List.getElem?_eq_getElem hatLt, ← hpeq] at hget
          obtain rfl := Option.some.inj hget
          rw [hu] at hfit
          simpa [decide_eq_true_eq] using hfit
        · exact hrest k' p' used (by omega) hk' hget hu
    · rw [ite_eq_right hlt]
      have hge : ports.length ≤ «at».val := by
        have h1 : ¬ «at».val < (Slice.len ports).val := hlt
        have h2 : (Slice.len ports).val = ports.length := by simp [Slice.len]
        omega
      exact ⟨true, rfl, ⟨fun _ k' _ _ h1 h2 => by omega, fun _ => rfl⟩⟩

theorem all_fit_ok {D : Type} (ports : Slice (interface.Port D)) (len : Usize) :
    ∃ b, router.all_fit ports len = ok b ∧
      (b = true ↔ ∀ p ∈ ports.val, ∀ used, p.used = some used → used.device_mtu.val ≤ len.val) := by
  unfold router.all_fit
  obtain ⟨b, hloop, hiff⟩ := all_fit_loop_ok ports len 0#usize
  refine ⟨b, hloop, hiff.trans ⟨fun hall p hp used hu => ?_, fun hall k p used _ hk hget hu => ?_⟩⟩
  · obtain ⟨k, hget⟩ := List.mem_iff_getElem?.mp hp
    exact hall k p used (Nat.zero_le _) (List.getElem?_eq_some_iff.mp hget).1 hget hu
  · exact hall p (List.mem_of_getElem? hget) used hu

end RouterProofs.Effect.Router
