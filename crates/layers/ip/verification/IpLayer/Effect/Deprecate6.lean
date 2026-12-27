import IpLayer.Inv.Six
import IpLayer.Lemmas.Wire
import CoreProofs.Lemmas.Loop.Admissible
import IpLayer.Lemmas.Arrive.Answers

/-! # `Ip::deprecate6`'s scan: the deprecated marks

The scan for a report that a configured address is deprecated (`d` true) or preferred again (`d`
false, RFC 4862 5.5.4) returns the table with only its deprecated marks changed
(`deprecate6_loop_ok`): every configured place of the address marked `d`, every other mark kept,
and a change reported only when a place had the other mark (`deprecate6_loop_marks`); when it
reports none, every place of the address already had mark `d` (`deprecate6_loop_unchanged`).
Read as `rfc/ip` reads the table, the marks are `Whole.Six.deprecate`'s
(`configuredOf_deprecated`, `configuredOf_deprecate_changes`, `configuredOf_deprecate_same`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerSend
open FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerSix

private theorem ite_yes {α : Type} {p : Prop} [Decidable p] {a b : α} (h : p) :
    (if p then a else b) = a := by simp [h]

private theorem ite_no {α : Type} {p : Prop} [Decidable p] {a b : α} (h : ¬ p) :
    (if p then a else b) = b := by simp [h]

/-- `deprecate6`'s scan returns, keeping every part of the table but the deprecated marks. -/
theorem deprecate6_loop_ok (address : U128) (d : Bool) :
    ∀ (fuel : Nat) (six : Configured6) (changed : Bool) («at» : Usize), six.len.val ≤ 8 →
      six.len.val - «at».val = fuel →
      ∃ dep ch, Ip.deprecate6_loop address d six changed «at» =
        ok (six.addresses, six.len, six.assigned, dep, six.gateway, six.router, six.changes, ch) := by
  intro fuel
  induction fuel with
  | zero =>
    intro six changed i _ rest
    rw [Ip.deprecate6_loop, ite_eq_right (by scalar_tac)]
    exact ⟨six.deprecated, changed, rfl⟩
  | succ fuel ih =>
    intro six changed i small rest
    rw [Ip.deprecate6_loop, ite_eq_left (by scalar_tac)]
    obtain ⟨c, hc, -⟩ := ok_of_spec (Array.index_usize_spec six.addresses i (by scalar_tac))
    obtain ⟨b, hb, -⟩ := ok_of_spec (Array.index_usize_spec six.deprecated i (by scalar_tac))
    obtain ⟨next, hnext, hnextv⟩ := ok_of_spec (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    rw [hc, bind_ok, hb, bind_ok]
    split
    · obtain ⟨upd, hupd, -⟩ := ok_of_spec (Array.update_spec six.deprecated i d (by scalar_tac))
      rw [hupd, bind_ok, hnext, bind_ok]
      exact ih { six with deprecated := upd } true next small (by change six.len.val - next.val = fuel; scalar_tac)
    · rw [hnext, bind_ok]
      exact ih six changed next small (by scalar_tac)

/-- `deprecate6`'s scan: when it reports no change, it changed no mark, and every configured
place of `address` from `at` on already had mark `d`. -/
theorem deprecate6_loop_unchanged (address : U128) (d : Bool) :
    ∀ (fuel : Nat) (six : Configured6) (changed : Bool) («at» : Usize), (small : six.len.val ≤ 8) →
      six.len.val - «at».val = fuel →
      ∀ A L S dep G R C, Ip.deprecate6_loop address d six changed «at» = ok (A, L, S, dep, G, R, C, false) →
        changed = false ∧ dep = six.deprecated ∧
        ∀ j (hj : j < six.len.val), «at».val ≤ j →
          (six.addresses.val[j]'(by have h8 := six.addresses.property; rw [show (8#usize : Usize).val = 8 from rfl] at h8; omega)).address = address →
          six.deprecated.val[j]'(by have h8 := six.deprecated.property; rw [show (8#usize : Usize).val = 8 from rfl] at h8; omega) = d := by
  intro fuel
  induction fuel with
  | zero =>
    intro six changed i small rest A L S dep G R C h
    rw [Ip.deprecate6_loop, ite_eq_right (by scalar_tac)] at h
    simp only [Result.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, -, -, rfl, -, -, -, rfl⟩ := h
    exact ⟨rfl, rfl, fun j hj hij => by omega⟩
  | succ fuel ih =>
    intro six changed i small rest A L S dep G R C h
    rw [Ip.deprecate6_loop, ite_eq_left (by scalar_tac)] at h
    obtain ⟨c, hc, hcv⟩ := ok_of_spec (Array.index_usize_spec six.addresses i (by scalar_tac))
    obtain ⟨b, hb, hbv⟩ := ok_of_spec (Array.index_usize_spec six.deprecated i (by scalar_tac))
    obtain ⟨next, hnext, hnextv⟩ := ok_of_spec (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    rw [hc, bind_ok, hb, bind_ok] at h
    split at h
    · rename_i hcond
      obtain ⟨upd, hupd, -⟩ := ok_of_spec (Array.update_spec six.deprecated i d (by scalar_tac))
      rw [hupd, bind_ok, hnext, bind_ok] at h
      have := (ih { six with deprecated := upd } true next small (by change six.len.val - next.val = fuel; scalar_tac)
        A L S dep G R C h).1
      cases this
    · rename_i hcond
      rw [hnext, bind_ok] at h
      obtain ⟨h1, h2, h3⟩ := ih six changed next small (by scalar_tac) A L S dep G R C h
      refine ⟨h1, h2, fun j hj hij haddr => ?_⟩
      by_cases hji : j = i.val
      · subst hji
        simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, not_and, Decidable.not_not] at hcond
        have hc' : c = six.addresses.val[i.val]'(by have h8 := six.addresses.property; rw [show (8#usize : Usize).val = 8 from rfl] at h8; omega) := by
          rw [hcv]
        have hb' : b = six.deprecated.val[i.val]'(by have h8 := six.deprecated.property; rw [show (8#usize : Usize).val = 8 from rfl] at h8; omega) := by
          rw [hbv]
        rw [← hb']
        exact hcond (by rw [hc']; exact haddr)
      · exact h3 j hj (by scalar_tac) haddr

/-- `deprecate6`'s scan: each configured place of `address` from `at` on is marked `d`, every
other mark is kept, and it reports a change only when it was entered with one or it marked a
place that had the other mark. -/
theorem deprecate6_loop_marks (address : U128) (d : Bool) :
    ∀ (fuel : Nat) (six : Configured6) (changed : Bool) («at» : Usize), six.len.val ≤ 8 →
      six.len.val - «at».val = fuel →
      ∀ A L S dep G R C ch, Ip.deprecate6_loop address d six changed «at» = ok (A, L, S, dep, G, R, C, ch) →
        (∀ j, dep.val[j]? = if «at».val ≤ j ∧ j < six.len.val ∧
            (six.addresses.val[j]?.map (·.address)) = some address then some d
          else six.deprecated.val[j]?) ∧
        (ch = true → changed = true ∨ ∃ j, «at».val ≤ j ∧ j < six.len.val ∧
          (six.addresses.val[j]?.map (·.address)) = some address ∧ six.deprecated.val[j]? ≠ some d) := by
  intro fuel
  induction fuel with
  | zero =>
    intro six changed i small rest A L S dep G R C ch h
    rw [Ip.deprecate6_loop, ite_eq_right (by scalar_tac)] at h
    simp only [Result.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, -, -, rfl, -, -, -, rfl⟩ := h
    refine ⟨fun j => ?_, fun hc => Or.inl hc⟩
    exact (ite_no (fun h => by omega)).symm
  | succ fuel ih =>
    intro six changed i small rest A L S dep G R C ch h
    rw [Ip.deprecate6_loop, ite_eq_left (by scalar_tac)] at h
    have hA : six.addresses.val.length = 8 := by
      have h8 := six.addresses.property; rw [show (8#usize : Usize).val = 8 from rfl] at h8; exact h8
    have hB : six.deprecated.val.length = 8 := by
      have h8 := six.deprecated.property; rw [show (8#usize : Usize).val = 8 from rfl] at h8; exact h8
    have hi : i.val < six.len.val := by omega
    obtain ⟨c, hc, hcv⟩ := ok_of_spec (Array.index_usize_spec six.addresses i (by scalar_tac))
    obtain ⟨b, hb, hbv⟩ := ok_of_spec (Array.index_usize_spec six.deprecated i (by scalar_tac))
    obtain ⟨next, hnext, hnextv⟩ := ok_of_spec (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    have hn : next.val = i.val + 1 := by scalar_tac
    have hca : six.addresses.val[i.val]? = some c := by
      rw [List.getElem?_eq_getElem (by omega), hcv]
    have hba : six.deprecated.val[i.val]? = some b := by
      rw [List.getElem?_eq_getElem (by omega), hbv]
    have hshift : ∀ j, j ≠ i.val →
        ((i.val ≤ j ∧ j < six.len.val ∧ (six.addresses.val[j]?.map (·.address)) = some address) ↔
          (next.val ≤ j ∧ j < six.len.val ∧ (six.addresses.val[j]?.map (·.address)) = some address)) := by
      intro j hji
      constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨by omega, h2, h3⟩
      · rintro ⟨h1, h2, h3⟩; exact ⟨by omega, h2, h3⟩
    rw [hc, bind_ok, hb, bind_ok] at h
    split at h
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at hcond
      obtain ⟨upd, hupd, hupdv⟩ := ok_of_spec (Array.update_spec six.deprecated i d (by scalar_tac))
      rw [hupd, bind_ok, hnext, bind_ok] at h
      obtain ⟨hm, -⟩ := ih { six with deprecated := upd } true next small
        (by change six.len.val - next.val = fuel; omega) A L S dep G R C ch h
      have hupdj : ∀ j, upd.val[j]? = if j = i.val then some d else six.deprecated.val[j]? := by
        intro j
        rw [hupdv]
        simp only [Array.set_val_eq, List.getElem?_set]
        by_cases hji : j = i.val
        · subst hji; simp [hB]; omega
        · simp [Ne.symm hji, hji]
      have hmatch : (six.addresses.val[i.val]?.map (·.address)) = some address := by
        rw [hca]; simp [hcond.1]
      refine ⟨fun j => ?_, fun _ => Or.inr ⟨i.val, le_refl _, hi, hmatch, by
        rw [hba]; simpa using hcond.2⟩⟩
      rw [hm j, hupdj j]
      dsimp only
      by_cases hji : j = i.val
      · subst hji
        rw [ite_no (fun h => by omega), ite_yes rfl, ite_yes ⟨le_refl _, hi, hmatch⟩]
      · rw [ite_no hji]
        by_cases hp : next.val ≤ j ∧ j < six.len.val ∧
            (six.addresses.val[j]?.map (·.address)) = some address
        · rw [ite_yes hp, ite_yes ((hshift j hji).2 hp)]
        · rw [ite_no hp, ite_no (fun h => hp ((hshift j hji).1 h))]
    · rename_i hcond
      rw [hnext, bind_ok] at h
      obtain ⟨hm, hch⟩ := ih six changed next small (by omega) A L S dep G R C ch h
      refine ⟨fun j => ?_, fun hc' => ?_⟩
      · rw [hm j]
        by_cases hji : j = i.val
        · subst hji
          simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, not_and,
            Decidable.not_not] at hcond
          rw [ite_no (fun h => by omega)]
          by_cases ha : c.address = address
          · rw [ite_yes ⟨le_refl _, hi, by rw [hca]; simp [ha]⟩, hba, hcond ha]
          · rw [ite_no (fun h => ha (by rw [hca] at h; simpa using h.2.2))]
        · by_cases hp : next.val ≤ j ∧ j < six.len.val ∧
              (six.addresses.val[j]?.map (·.address)) = some address
          · rw [ite_yes hp, ite_yes ((hshift j hji).2 hp)]
          · rw [ite_no hp, ite_no (fun h => hp ((hshift j hji).1 h))]
      · rcases hch hc' with h0 | ⟨j, hj1, hj2, hj3, hj4⟩
        · exact Or.inl h0
        · exact Or.inr ⟨j, by omega, hj2, hj3, hj4⟩

/-- The configured addresses of a table whose deprecated marks are `dep`: the places of `a`
marked `b`, the others as before, read as `rfc/ip` marks them (`Whole.Six.deprecate`). -/
theorem configuredOf_deprecated {six : Configured6} {dep : Std.Array Bool 8#usize} {a : U128} {b : Bool}
    (small : six.len.val ≤ 8)
    (hm : ∀ j, dep.val[j]? = if 0 ≤ j ∧ j < six.len.val ∧
        (six.addresses.val[j]?.map (·.address)) = some a then some b else six.deprecated.val[j]?) :
    configuredOf { six with deprecated := dep } =
      (configuredOf six).map (fun e => if e.cidr.1 = FictionetSpec.Ip.natBytes 16 a.val then
        { e with deprecated := b } else e) := by
  have hA : six.addresses.val.length = 8 := by
    have h8 := six.addresses.property; rw [show (8#usize : Usize).val = 8 from rfl] at h8; exact h8
  have hB : six.assigned.val.length = 8 := by
    have h8 := six.assigned.property; rw [show (8#usize : Usize).val = 8 from rfl] at h8; exact h8
  have hC : dep.val.length = 8 := by
    have h8 := dep.property; rw [show (8#usize : Usize).val = 8 from rfl] at h8; exact h8
  have hD : six.deprecated.val.length = 8 := by
    have h8 := six.deprecated.property; rw [show (8#usize : Usize).val = 8 from rfl] at h8; exact h8
  unfold configuredOf placesOf
  rw [List.map_map]
  apply List.ext_getElem
  · simp [hA, hB, hC, hD]
  · intro j h1 h2
    simp only [List.length_map, List.length_zip, List.length_take, hA, hB, hC] at h1
    have hj : j < six.len.val := by omega
    simp only [List.getElem_map, List.getElem_zip, List.getElem_take, Function.comp_apply, cidr6Of]
    have hmj := hm j
    rw [List.getElem?_eq_getElem (by omega : j < dep.val.length),
      List.getElem?_eq_getElem (by omega : j < six.addresses.val.length),
      List.getElem?_eq_getElem (by omega : j < six.deprecated.val.length)] at hmj
    simp only [Option.map_some, Option.some.injEq] at hmj
    by_cases ha : (six.addresses.val[j]'(by omega)).address = a
    · rw [ite_yes ⟨Nat.zero_le _, hj, ha⟩] at hmj
      rw [Option.some.inj hmj, ite_yes (by rw [ha])]
    · rw [ite_no (fun h => ha h.2.2)] at hmj
      rw [Option.some.inj hmj, ite_no (fun h => ha (UScalar.eq_of_val_eq (natBytes16_inj _ _
        (by have := (six.addresses.val[j]'(by omega)).address.hBounds; simpa using this)
        (by have := a.hBounds; simpa using this) h)))]

/-- A report that marks a configured place of `a` that had the other deprecated mark changes the
configured addresses `rfc/ip` reads. -/
theorem configuredOf_deprecate_changes {six : Configured6} {a : U128} {b : Bool} (small : six.len.val ≤ 8)
    {j : Nat} (hj : j < six.len.val) (ha : (six.addresses.val[j]?.map (·.address)) = some a)
    (hb : six.deprecated.val[j]? ≠ some b) :
    (configuredOf six).map (fun e => if e.cidr.1 = FictionetSpec.Ip.natBytes 16 a.val then
      { e with deprecated := b } else e) ≠ configuredOf six := by
  have hA : six.addresses.val.length = 8 := by
    have h8 := six.addresses.property; rw [show (8#usize : Usize).val = 8 from rfl] at h8; exact h8
  have hB : six.assigned.val.length = 8 := by
    have h8 := six.assigned.property; rw [show (8#usize : Usize).val = 8 from rfl] at h8; exact h8
  have hD : six.deprecated.val.length = 8 := by
    have h8 := six.deprecated.property; rw [show (8#usize : Usize).val = 8 from rfl] at h8; exact h8
  intro h
  have hl : j < (configuredOf six).length := by
    unfold configuredOf placesOf; simp [hA, hB, hD]; omega
  have e := congrArg (fun l => l[j]?) h
  simp only [List.getElem?_map, List.getElem?_eq_getElem hl, Option.map_some, Option.some.injEq] at e
  unfold configuredOf placesOf at e
  simp only [List.getElem_map, List.getElem_zip, List.getElem_take, cidr6Of] at e
  rw [List.getElem?_eq_getElem (by omega)] at ha hb
  simp only [Option.map_some, Option.some.injEq] at ha
  rw [ite_yes (by rw [ha])] at e
  simp only [FictionetSpec.Ip.Host.Whole.SixEntry.mk.injEq, true_and] at e
  exact hb (by rw [e])

/-- A report that would mark every configured place of `a` as it is leaves the configured
addresses as they are. -/
theorem configuredOf_deprecate_same {six : Configured6} {a : U128} {b : Bool} (small : six.len.val ≤ 8)
    (h : ∀ j (hj : j < six.len.val),
      (six.addresses.val[j]'(by have h8 := six.addresses.property; rw [show (8#usize : Usize).val = 8 from rfl] at h8; omega)).address = a →
      six.deprecated.val[j]'(by have h8 := six.deprecated.property; rw [show (8#usize : Usize).val = 8 from rfl] at h8; omega) = b) :
    (configuredOf six).map (fun e => if e.cidr.1 = FictionetSpec.Ip.natBytes 16 a.val then
      { e with deprecated := b } else e) = configuredOf six := by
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
/-- `deprecate6`'s scan keeps the configured addresses. -/
theorem deprecate6_loop_places {six : Configured6} {changed : Bool} {i : Usize} {address : U128}
    {deprecated : Bool} {out}
    (ran : Ip.deprecate6_loop address deprecated six changed i = ok out) :
    out.1 = six.addresses ∧ out.2.1 = six.len := by
  revert six changed i out ran
  apply Ip.deprecate6_loop.fixpoint_induct address deprecated
    (motive := fun f => ∀ six changed i out, f six changed i = ok out →
      out.1 = six.addresses ∧ out.2.1 = six.len)
  · exact Loop.answers_admissible3 _
  · intro f ih six changed i
    answer_steps
    all_goals first | exact ⟨rfl, rfl⟩ | exact ih _ _ _

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
variable {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {ip ip' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64}

/-- `Ip::deprecate6`: IP configured again when a mark changed. -/
theorem deprecate6_run {address : U128} {d : Bool} {addresses len assigned deprecated gateway router changes} {changed : Bool}
    (scan : Ip.deprecate6_loop address d ip.host.six false 0#usize =
      ok (addresses, len, assigned, deprecated, gateway, router, changes, changed)) :
    Ip.deprecate6 mem ip now address d =
      if changed then Ip.apply6 mem { ip with host := { ip.host with six := { addresses, len, assigned, deprecated, gateway, router, changes } } } now
      else ok { ip with host := { ip.host with six := { addresses, len, assigned, deprecated, gateway, router, changes } } } := by
  unfold Ip.deprecate6
  rw [scan, bind_ok]
  rfl

/-- `Ip::deprecate6` sets marks of the IPv6 table, not its addresses, and may configure IP again. -/
theorem deprecate6_ran {address : U128} {d : Bool} (ran : Ip.deprecate6 mem ip now address d = ok ip') :
    ∃ six, (six.addresses = ip.host.six.addresses ∧ six.len = ip.host.six.len) ∧
      (Ip.apply6 mem { ip with host := { ip.host with six } } now = ok ip' ∨
        ip' = { ip with host := { ip.host with six } }) := by
  have scanned := ran
  unfold Ip.deprecate6 at scanned
  obtain ⟨⟨addresses, len, assigned, deprecated, gateway, router, changes, changed⟩, scan, -⟩ := Library.bind_ok_inv scanned
  rw [deprecate6_run scan] at ran
  refine ⟨{ addresses, len, assigned, deprecated, gateway, router, changes }, deprecate6_loop_places scan, ?_⟩
  cases changed
  · exact .inr (Library.ok_inj ran).symm
  · exact .inl ran

end IpLayerSix
