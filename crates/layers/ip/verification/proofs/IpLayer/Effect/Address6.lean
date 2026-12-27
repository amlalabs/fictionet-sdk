import IpLayer.Effect.Deprecate6
import FictionetLayerIp.Groups.Ip_address6_loop0

/-! # `Ip::address6`'s scans

Each scan of `address6` (one per kind of report) returns the table with only its marks changed
(`address6_loopN_ok`); when it reports no change it changed no mark, and every configured place
of the reported address already had the mark the report gives (`address6_loopN_unchanged`). A
report that marks every place of its address as it is leaves `rfc/ip`'s configured addresses as
they are (`configuredOf_mark_same`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerSend

set_option autoImplicit false

namespace IpLayerSix

/-- `address6`'s scan that marks `address` assigned: when it reports no change, it changed no
mark, and every configured place of `address` from `at` on was already assigned. -/
theorem address6_loop0_unchanged (address : U128) :
    ∀ (fuel : Nat) (six : Configured6) (changed : Bool) («at» : Usize), (small : six.len.val ≤ 8) →
      six.len.val - «at».val = fuel →
      ∀ A L asg D G R C, Ip.address6_loop0 address six changed «at» = ok (A, L, asg, D, G, R, C, false) →
        changed = false ∧ asg = six.assigned ∧
        ∀ j (hj : j < six.len.val), «at».val ≤ j →
          (six.addresses.val[j]'(by have h8 := six.addresses.property; rw [show (8#usize : Usize).val = 8 from rfl] at h8; omega)).address = address →
          six.assigned.val[j]'(by have h8 := six.assigned.property; rw [show (8#usize : Usize).val = 8 from rfl] at h8; omega) = true := by
  intro fuel
  induction fuel with
  | zero =>
    intro six changed i small rest A L asg D G R C h
    rw [Ip.address6_loop0, ite_eq_right (by scalar_tac)] at h
    simp only [Result.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, -, rfl, -, -, -, -, rfl⟩ := h
    exact ⟨rfl, rfl, fun j hj hij => by omega⟩
  | succ fuel ih =>
    intro six changed i small rest A L asg D G R C h
    rw [Ip.address6_loop0, ite_eq_left (by scalar_tac)] at h
    obtain ⟨c, hc, hcv⟩ := ok_of_spec (Array.index_usize_spec six.addresses i (by scalar_tac))
    obtain ⟨b, hb, hbv⟩ := ok_of_spec (Array.index_usize_spec six.assigned i (by scalar_tac))
    obtain ⟨next, hnext, hnextv⟩ := ok_of_spec (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    rw [hc, bind_ok, hb, bind_ok] at h
    split at h
    · rename_i hcond
      obtain ⟨upd, hupd, -⟩ := ok_of_spec (Array.update_spec six.assigned i true (by scalar_tac))
      rw [hupd, bind_ok, hnext, bind_ok] at h
      have := (ih { six with assigned := upd } true next small (by change six.len.val - next.val = fuel; scalar_tac)
        A L asg D G R C h).1
      cases this
    · rename_i hcond
      rw [hnext, bind_ok] at h
      obtain ⟨h1, h2, h3⟩ := ih six changed next small (by scalar_tac) A L asg D G R C h
      refine ⟨h1, h2, fun j hj hij haddr => ?_⟩
      by_cases hji : j = i.val
      · subst hji
        simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, not_and, Decidable.not_not] at hcond
        have hc' : c = six.addresses.val[i.val]'(by have h8 := six.addresses.property; rw [show (8#usize : Usize).val = 8 from rfl] at h8; omega) := by
          rw [hcv]
        have hb' : b = six.assigned.val[i.val]'(by have h8 := six.assigned.property; rw [show (8#usize : Usize).val = 8 from rfl] at h8; omega) := by
          rw [hbv]
        rw [← hb']
        exact hcond (by rw [hc']; exact haddr)
      · exact h3 j hj (by scalar_tac) haddr

/-- `address6`'s scan that marks `address` assigned returns, keeping every part of the table
but the marks. -/
theorem address6_loop0_ok (address : U128) :
    ∀ (fuel : Nat) (six : Configured6) (changed : Bool) («at» : Usize), six.len.val ≤ 8 →
      six.len.val - «at».val = fuel →
      ∃ asg ch, Ip.address6_loop0 address six changed «at» =
        ok (six.addresses, six.len, asg, six.deprecated, six.gateway, six.router, six.changes, ch) := by
  intro fuel
  induction fuel with
  | zero =>
    intro six changed i _ rest
    rw [Ip.address6_loop0, ite_eq_right (by scalar_tac)]
    exact ⟨six.assigned, changed, rfl⟩
  | succ fuel ih =>
    intro six changed i small rest
    rw [Ip.address6_loop0, ite_eq_left (by scalar_tac)]
    obtain ⟨c, hc, -⟩ := ok_of_spec (Array.index_usize_spec six.addresses i (by scalar_tac))
    obtain ⟨b, hb, -⟩ := ok_of_spec (Array.index_usize_spec six.assigned i (by scalar_tac))
    obtain ⟨next, hnext, hnextv⟩ := ok_of_spec (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    rw [hc, bind_ok, hb, bind_ok]
    split
    · obtain ⟨upd, hupd, -⟩ := ok_of_spec (Array.update_spec six.assigned i true (by scalar_tac))
      rw [hupd, bind_ok, hnext, bind_ok]
      exact ih { six with assigned := upd } true next small (by change six.len.val - next.val = fuel; scalar_tac)
    · rw [hnext, bind_ok]
      exact ih six changed next small (by scalar_tac)

/-- `address6`'s scan that marks `address` a duplicate: when it reports no change, it changed no
mark, and every configured place of `address` from `at` on was already assigned. -/
theorem address6_loop1_unchanged (address : U128) :
    ∀ (fuel : Nat) (six : Configured6) (changed : Bool) («at» : Usize), (small : six.len.val ≤ 8) →
      six.len.val - «at».val = fuel →
      ∀ A L asg D G R C, Ip.address6_loop1 address six changed «at» = ok (A, L, asg, D, G, R, C, false) →
        changed = false ∧ asg = six.assigned ∧
        ∀ j (hj : j < six.len.val), «at».val ≤ j →
          (six.addresses.val[j]'(by have h8 := six.addresses.property; rw [show (8#usize : Usize).val = 8 from rfl] at h8; omega)).address = address →
          six.assigned.val[j]'(by have h8 := six.assigned.property; rw [show (8#usize : Usize).val = 8 from rfl] at h8; omega) = false := by
  intro fuel
  induction fuel with
  | zero =>
    intro six changed i small rest A L asg D G R C h
    rw [Ip.address6_loop1, ite_eq_right (by scalar_tac)] at h
    simp only [Result.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, -, rfl, -, -, -, -, rfl⟩ := h
    exact ⟨rfl, rfl, fun j hj hij => by omega⟩
  | succ fuel ih =>
    intro six changed i small rest A L asg D G R C h
    rw [Ip.address6_loop1, ite_eq_left (by scalar_tac)] at h
    obtain ⟨c, hc, hcv⟩ := ok_of_spec (Array.index_usize_spec six.addresses i (by scalar_tac))
    obtain ⟨b, hb, hbv⟩ := ok_of_spec (Array.index_usize_spec six.assigned i (by scalar_tac))
    obtain ⟨next, hnext, hnextv⟩ := ok_of_spec (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    rw [hc, bind_ok, hb, bind_ok] at h
    split at h
    · rename_i hcond
      obtain ⟨upd, hupd, -⟩ := ok_of_spec (Array.update_spec six.assigned i false (by scalar_tac))
      rw [hupd, bind_ok, hnext, bind_ok] at h
      have := (ih { six with assigned := upd } true next small (by change six.len.val - next.val = fuel; scalar_tac)
        A L asg D G R C h).1
      cases this
    · rename_i hcond
      rw [hnext, bind_ok] at h
      obtain ⟨h1, h2, h3⟩ := ih six changed next small (by scalar_tac) A L asg D G R C h
      refine ⟨h1, h2, fun j hj hij haddr => ?_⟩
      by_cases hji : j = i.val
      · subst hji
        simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, not_and, Decidable.not_not] at hcond
        have hc' : c = six.addresses.val[i.val]'(by have h8 := six.addresses.property; rw [show (8#usize : Usize).val = 8 from rfl] at h8; omega) := by
          rw [hcv]
        have hb' : b = six.assigned.val[i.val]'(by have h8 := six.assigned.property; rw [show (8#usize : Usize).val = 8 from rfl] at h8; omega) := by
          rw [hbv]
        rw [← hb']
        exact hcond (by rw [hc']; exact haddr)
      · exact h3 j hj (by scalar_tac) haddr

/-- `address6`'s scan that marks `address` a duplicate returns, keeping every part of the table
but the marks. -/
theorem address6_loop1_ok (address : U128) :
    ∀ (fuel : Nat) (six : Configured6) (changed : Bool) («at» : Usize), six.len.val ≤ 8 →
      six.len.val - «at».val = fuel →
      ∃ asg ch, Ip.address6_loop1 address six changed «at» =
        ok (six.addresses, six.len, asg, six.deprecated, six.gateway, six.router, six.changes, ch) := by
  intro fuel
  induction fuel with
  | zero =>
    intro six changed i _ rest
    rw [Ip.address6_loop1, ite_eq_right (by scalar_tac)]
    exact ⟨six.assigned, changed, rfl⟩
  | succ fuel ih =>
    intro six changed i small rest
    rw [Ip.address6_loop1, ite_eq_left (by scalar_tac)]
    obtain ⟨c, hc, -⟩ := ok_of_spec (Array.index_usize_spec six.addresses i (by scalar_tac))
    obtain ⟨b, hb, -⟩ := ok_of_spec (Array.index_usize_spec six.assigned i (by scalar_tac))
    obtain ⟨next, hnext, hnextv⟩ := ok_of_spec (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    rw [hc, bind_ok, hb, bind_ok]
    split
    · obtain ⟨upd, hupd, -⟩ := ok_of_spec (Array.update_spec six.assigned i false (by scalar_tac))
      rw [hupd, bind_ok, hnext, bind_ok]
      exact ih { six with assigned := upd } true next small (by change six.len.val - next.val = fuel; scalar_tac)
    · rw [hnext, bind_ok]
      exact ih six changed next small (by scalar_tac)

/-- `address6`'s scan that marks `address` invalid: when it reports no change, it changed no
mark, and every configured place of `address` from `at` on was already assigned. -/
theorem address6_loop2_unchanged (address : U128) :
    ∀ (fuel : Nat) (six : Configured6) (changed : Bool) («at» : Usize), (small : six.len.val ≤ 8) →
      six.len.val - «at».val = fuel →
      ∀ A L asg D G R C, Ip.address6_loop2 address six changed «at» = ok (A, L, asg, D, G, R, C, false) →
        changed = false ∧ asg = six.assigned ∧
        ∀ j (hj : j < six.len.val), «at».val ≤ j →
          (six.addresses.val[j]'(by have h8 := six.addresses.property; rw [show (8#usize : Usize).val = 8 from rfl] at h8; omega)).address = address →
          six.assigned.val[j]'(by have h8 := six.assigned.property; rw [show (8#usize : Usize).val = 8 from rfl] at h8; omega) = false := by
  intro fuel
  induction fuel with
  | zero =>
    intro six changed i small rest A L asg D G R C h
    rw [Ip.address6_loop2, ite_eq_right (by scalar_tac)] at h
    simp only [Result.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, -, rfl, -, -, -, -, rfl⟩ := h
    exact ⟨rfl, rfl, fun j hj hij => by omega⟩
  | succ fuel ih =>
    intro six changed i small rest A L asg D G R C h
    rw [Ip.address6_loop2, ite_eq_left (by scalar_tac)] at h
    obtain ⟨c, hc, hcv⟩ := ok_of_spec (Array.index_usize_spec six.addresses i (by scalar_tac))
    obtain ⟨b, hb, hbv⟩ := ok_of_spec (Array.index_usize_spec six.assigned i (by scalar_tac))
    obtain ⟨next, hnext, hnextv⟩ := ok_of_spec (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    rw [hc, bind_ok, hb, bind_ok] at h
    split at h
    · rename_i hcond
      obtain ⟨upd, hupd, -⟩ := ok_of_spec (Array.update_spec six.assigned i false (by scalar_tac))
      rw [hupd, bind_ok, hnext, bind_ok] at h
      have := (ih { six with assigned := upd } true next small (by change six.len.val - next.val = fuel; scalar_tac)
        A L asg D G R C h).1
      cases this
    · rename_i hcond
      rw [hnext, bind_ok] at h
      obtain ⟨h1, h2, h3⟩ := ih six changed next small (by scalar_tac) A L asg D G R C h
      refine ⟨h1, h2, fun j hj hij haddr => ?_⟩
      by_cases hji : j = i.val
      · subst hji
        simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, not_and, Decidable.not_not] at hcond
        have hc' : c = six.addresses.val[i.val]'(by have h8 := six.addresses.property; rw [show (8#usize : Usize).val = 8 from rfl] at h8; omega) := by
          rw [hcv]
        have hb' : b = six.assigned.val[i.val]'(by have h8 := six.assigned.property; rw [show (8#usize : Usize).val = 8 from rfl] at h8; omega) := by
          rw [hbv]
        rw [← hb']
        exact hcond (by rw [hc']; exact haddr)
      · exact h3 j hj (by scalar_tac) haddr

/-- `address6`'s scan that marks `address` invalid returns, keeping every part of the table
but the marks. -/
theorem address6_loop2_ok (address : U128) :
    ∀ (fuel : Nat) (six : Configured6) (changed : Bool) («at» : Usize), six.len.val ≤ 8 →
      six.len.val - «at».val = fuel →
      ∃ asg ch, Ip.address6_loop2 address six changed «at» =
        ok (six.addresses, six.len, asg, six.deprecated, six.gateway, six.router, six.changes, ch) := by
  intro fuel
  induction fuel with
  | zero =>
    intro six changed i _ rest
    rw [Ip.address6_loop2, ite_eq_right (by scalar_tac)]
    exact ⟨six.assigned, changed, rfl⟩
  | succ fuel ih =>
    intro six changed i small rest
    rw [Ip.address6_loop2, ite_eq_left (by scalar_tac)]
    obtain ⟨c, hc, -⟩ := ok_of_spec (Array.index_usize_spec six.addresses i (by scalar_tac))
    obtain ⟨b, hb, -⟩ := ok_of_spec (Array.index_usize_spec six.assigned i (by scalar_tac))
    obtain ⟨next, hnext, hnextv⟩ := ok_of_spec (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    rw [hc, bind_ok, hb, bind_ok]
    split
    · obtain ⟨upd, hupd, -⟩ := ok_of_spec (Array.update_spec six.assigned i false (by scalar_tac))
      rw [hupd, bind_ok, hnext, bind_ok]
      exact ih { six with assigned := upd } true next small (by change six.len.val - next.val = fuel; scalar_tac)
    · rw [hnext, bind_ok]
      exact ih six changed next small (by scalar_tac)

/-- A report that would mark every configured place of `a` as it is leaves the configured
addresses as they are. -/
theorem configuredOf_mark_same {six : Configured6} {a : U128} {b : Bool} (small : six.len.val ≤ 8)
    (h : ∀ j (hj : j < six.len.val),
      (six.addresses.val[j]'(by have h8 := six.addresses.property; rw [show (8#usize : Usize).val = 8 from rfl] at h8; omega)).address = a →
      six.assigned.val[j]'(by have h8 := six.assigned.property; rw [show (8#usize : Usize).val = 8 from rfl] at h8; omega) = b) :
    (configuredOf six).map (fun e => if e.cidr.1 = FictionetSpec.Ip.natBytes 16 a.val then { e with assigned := b } else e) =
      configuredOf six := by
  unfold configuredOf placesOf
  rw [List.map_map]
  apply List.map_congr_left
  intro x hx
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
  have hA : six.addresses.val.length = 8 := by
    have h8 := six.addresses.property; rw [show (8#usize : Usize).val = 8 from rfl] at h8; exact h8
  have hB : six.assigned.val.length = 8 := by
    have h8 := six.assigned.property; rw [show (8#usize : Usize).val = 8 from rfl] at h8; exact h8
  have hD : six.deprecated.val.length = 8 := by
    have h8 := six.deprecated.property; rw [show (8#usize : Usize).val = 8 from rfl] at h8; exact h8
  simp only [List.length_zip, List.length_take, hA, hB, hD] at hj
  have hjl : j < six.len.val := by omega
  simp only [Function.comp_apply, List.getElem_zip, List.getElem_take, cidr6Of]
  split
  · rename_i heq
    have haddr : (six.addresses.val[j]'(by omega)).address = a := by
      have := natBytes16_inj _ _ (by have := (six.addresses.val[j]'(by omega)).address.hBounds; simpa using this)
        (by have := a.hBounds; simpa using this) heq
      exact UScalar.eq_of_val_eq this
    rw [h j hjl haddr]
  · rfl

open IpLayerMoves in
/-- The scan keeps the configured addresses. -/
theorem address6_loop0_places {six : Configured6} {changed : Bool} {i : Usize} {address : U128}
    {out} (ran : Ip.address6_loop0 address six changed i = ok out) :
    out.1 = six.addresses ∧ out.2.1 = six.len := by
  revert six changed i out ran
  apply Ip.address6_loop0.fixpoint_induct address
    (motive := fun f => ∀ six changed i out, f six changed i = ok out →
      out.1 = six.addresses ∧ out.2.1 = six.len)
  · exact Loop.answers_admissible3 _
  · intro f ih six changed i
    answer_steps
    all_goals first | exact ⟨rfl, rfl⟩ | exact ih _ _ _

open IpLayerMoves in
/-- The scan keeps the configured addresses. -/
theorem address6_loop1_places {six : Configured6} {changed : Bool} {i : Usize} {address : U128}
    {out} (ran : Ip.address6_loop1 address six changed i = ok out) :
    out.1 = six.addresses ∧ out.2.1 = six.len := by
  revert six changed i out ran
  apply Ip.address6_loop1.fixpoint_induct address
    (motive := fun f => ∀ six changed i out, f six changed i = ok out →
      out.1 = six.addresses ∧ out.2.1 = six.len)
  · exact Loop.answers_admissible3 _
  · intro f ih six changed i
    answer_steps
    all_goals first | exact ⟨rfl, rfl⟩ | exact ih _ _ _

open IpLayerMoves in
/-- The scan keeps the configured addresses. -/
theorem address6_loop2_places {six : Configured6} {changed : Bool} {i : Usize} {address : U128}
    {out} (ran : Ip.address6_loop2 address six changed i = ok out) :
    out.1 = six.addresses ∧ out.2.1 = six.len := by
  revert six changed i out ran
  apply Ip.address6_loop2.fixpoint_induct address
    (motive := fun f => ∀ six changed i out, f six changed i = ok out →
      out.1 = six.addresses ∧ out.2.1 = six.len)
  · exact Loop.answers_admissible3 _
  · intro f ih six changed i
    answer_steps
    all_goals first | exact ⟨rfl, rfl⟩ | exact ih _ _ _

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
variable {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {ip ip' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64}

/-- The report that `address` is unique: IP configured again when a mark changed. -/
theorem address6_assigned {address : U128} {addresses len assigned deprecated gateway router changes} {changed : Bool}
    (scan : Ip.address6_loop0 address ip.host.six false 0#usize =
      ok (addresses, len, assigned, deprecated, gateway, router, changes, changed)) :
    Ip.address6 mem ip now (.Assigned address) =
      if changed then Ip.apply6 mem { ip with host := { ip.host with six := { addresses, len, assigned, deprecated, gateway, router, changes } } } now
      else ok { ip with host := { ip.host with six := { addresses, len, assigned, deprecated, gateway, router, changes } } } := by
  unfold Ip.address6
  simp only [scan, bind_ok]
  rfl

/-- The report that `address` is a duplicate: IP configured again when a mark changed. -/
theorem address6_duplicate {address : U128} {d} {addresses len assigned deprecated gateway router changes} {changed : Bool}
    (scan : Ip.address6_loop1 address ip.host.six false 0#usize =
      ok (addresses, len, assigned, deprecated, gateway, router, changes, changed)) :
    Ip.address6 mem ip now (.Duplicate address d) =
      if changed then Ip.apply6 mem { ip with host := { ip.host with six := { addresses, len, assigned, deprecated, gateway, router, changes } } } now
      else ok { ip with host := { ip.host with six := { addresses, len, assigned, deprecated, gateway, router, changes } } } := by
  unfold Ip.address6
  simp only [scan, bind_ok]
  rfl

/-- The report that `address` is no longer valid: IP configured again when a mark changed. -/
theorem address6_invalid {address : U128} {addresses len assigned deprecated gateway router changes} {changed : Bool}
    (scan : Ip.address6_loop2 address ip.host.six false 0#usize =
      ok (addresses, len, assigned, deprecated, gateway, router, changes, changed)) :
    Ip.address6 mem ip now (.Invalid address) =
      if changed then Ip.apply6 mem { ip with host := { ip.host with six := { addresses, len, assigned, deprecated, gateway, router, changes } } } now
      else ok { ip with host := { ip.host with six := { addresses, len, assigned, deprecated, gateway, router, changes } } } := by
  unfold Ip.address6
  simp only [scan, bind_ok]
  rfl

/-- The report that `address` is deprecated: IP configured again when a mark changed. -/
theorem address6_deprecated {address : U128} {addresses len assigned deprecated gateway router changes} {changed : Bool}
    (scan : Ip.deprecate6_loop address true ip.host.six false 0#usize =
      ok (addresses, len, assigned, deprecated, gateway, router, changes, changed)) :
    Ip.address6 mem ip now (.Deprecated address) =
      if changed then Ip.apply6 mem { ip with host := { ip.host with six := { addresses, len, assigned, deprecated, gateway, router, changes } } } now
      else ok { ip with host := { ip.host with six := { addresses, len, assigned, deprecated, gateway, router, changes } } } := by
  unfold Ip.address6
  exact deprecate6_run scan

/-- The report that `address` is preferred again: IP configured again when a mark changed. -/
theorem address6_preferred {address : U128} {addresses len assigned deprecated gateway router changes} {changed : Bool}
    (scan : Ip.deprecate6_loop address false ip.host.six false 0#usize =
      ok (addresses, len, assigned, deprecated, gateway, router, changes, changed)) :
    Ip.address6 mem ip now (.Preferred address) =
      if changed then Ip.apply6 mem { ip with host := { ip.host with six := { addresses, len, assigned, deprecated, gateway, router, changes } } } now
      else ok { ip with host := { ip.host with six := { addresses, len, assigned, deprecated, gateway, router, changes } } } := by
  unfold Ip.address6
  exact deprecate6_run scan

/-- A report of an address sets marks of the IPv6 table, not its addresses, and may configure IP again. -/
theorem address6_ran {report : fictionet_interface_packets.AddressReport}
    (ran : Ip.address6 mem ip now report = ok ip') :
    ∃ six, (six.addresses = ip.host.six.addresses ∧ six.len = ip.host.six.len) ∧
      (Ip.apply6 mem { ip with host := { ip.host with six } } now = ok ip' ∨
        ip' = { ip with host := { ip.host with six } }) := by
  have scanned := ran
  unfold Ip.address6 at scanned
  cases report
  case Deprecated => exact deprecate6_ran scanned
  case Preferred => exact deprecate6_ran scanned
  all_goals
    obtain ⟨⟨addresses, len, assigned, deprecated, gateway, router, changes, changed⟩, scan, -⟩ := Library.bind_ok_inv scanned
    first
      | rw [address6_assigned scan] at ran; refine ⟨{ addresses, len, assigned, deprecated, gateway, router, changes }, address6_loop0_places scan, ?_⟩
      | rw [address6_duplicate scan] at ran; refine ⟨{ addresses, len, assigned, deprecated, gateway, router, changes }, address6_loop1_places scan, ?_⟩
      | rw [address6_invalid scan] at ran; refine ⟨{ addresses, len, assigned, deprecated, gateway, router, changes }, address6_loop2_places scan, ?_⟩
    cases changed
    · exact .inr (Library.ok_inj ran).symm
    · exact .inl ran

end IpLayerSix
