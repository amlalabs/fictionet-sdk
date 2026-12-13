import IpLayer.Effect.Address6

/-! # The marks `Ip::address6`'s scans set

Each scan marks every configured place of the reported address as the report says and keeps the
other marks (`address6_loopN_marks`); it reports a change only when it set a mark the place did
not have. Read as `rfc/ip` reads the table, the marks are `Whole.Six.mark`'s
(`configuredOf_marked`), and a mark that changed changes the configured addresses
(`configuredOf_mark_changes`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerSend

set_option autoImplicit false

namespace IpLayerSix

private theorem ite_yes {α : Type} {p : Prop} [Decidable p] {a b : α} (h : p) :
    (if p then a else b) = a := by simp [h]

private theorem ite_no {α : Type} {p : Prop} [Decidable p] {a b : α} (h : ¬ p) :
    (if p then a else b) = b := by simp [h]

/-- `address6`'s scan that marks `address` assigned: each configured place of `address` from
`at` on is marked assigned, every other mark is kept, and it reports a change only when it was
entered with one or it marked a place that was not assigned. -/
theorem address6_loop0_marks (address : U128) :
    ∀ (fuel : Nat) (six : Configured6) (changed : Bool) («at» : Usize), six.len.val ≤ 8 →
      six.len.val - «at».val = fuel →
      ∀ A L asg D G R C ch, Ip.address6_loop0 address six changed «at» = ok (A, L, asg, D, G, R, C, ch) →
        (∀ j, asg.val[j]? = if «at».val ≤ j ∧ j < six.len.val ∧
            (six.addresses.val[j]?.map (·.address)) = some address then some true
          else six.assigned.val[j]?) ∧
        (ch = true → changed = true ∨ ∃ j, «at».val ≤ j ∧ j < six.len.val ∧
          (six.addresses.val[j]?.map (·.address)) = some address ∧ six.assigned.val[j]? ≠ some true) := by
  intro fuel
  induction fuel with
  | zero =>
    intro six changed i small rest A L asg D G R C ch h
    rw [Ip.address6_loop0, ite_eq_right (by scalar_tac)] at h
    simp only [Result.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, -, rfl, -, -, -, -, rfl⟩ := h
    refine ⟨fun j => ?_, fun hc => Or.inl hc⟩
    exact (ite_no (fun h => by omega)).symm
  | succ fuel ih =>
    intro six changed i small rest A L asg D G R C ch h
    rw [Ip.address6_loop0, ite_eq_left (by scalar_tac)] at h
    have hA : six.addresses.val.length = 8 := by
      have h8 := six.addresses.property; rw [show (8#usize : Usize).val = 8 from rfl] at h8; exact h8
    have hB : six.assigned.val.length = 8 := by
      have h8 := six.assigned.property; rw [show (8#usize : Usize).val = 8 from rfl] at h8; exact h8
    have hi : i.val < six.len.val := by omega
    obtain ⟨c, hc, hcv⟩ := ok_of_spec (Array.index_usize_spec six.addresses i (by scalar_tac))
    obtain ⟨b, hb, hbv⟩ := ok_of_spec (Array.index_usize_spec six.assigned i (by scalar_tac))
    obtain ⟨next, hnext, hnextv⟩ := ok_of_spec (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    have hn : next.val = i.val + 1 := by scalar_tac
    have hca : six.addresses.val[i.val]? = some c := by
      rw [List.getElem?_eq_getElem (by omega), hcv]
    have hba : six.assigned.val[i.val]? = some b := by
      rw [List.getElem?_eq_getElem (by omega), hbv]
    -- Places other than `i` are decided by the rest of the scan.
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
      obtain ⟨upd, hupd, hupdv⟩ := ok_of_spec (Array.update_spec six.assigned i true (by scalar_tac))
      rw [hupd, bind_ok, hnext, bind_ok] at h
      obtain ⟨hm, -⟩ := ih { six with assigned := upd } true next small
        (by change six.len.val - next.val = fuel; omega) A L asg D G R C ch h
      have hupdj : ∀ j, upd.val[j]? = if j = i.val then some true else six.assigned.val[j]? := by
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
      obtain ⟨hm, hch⟩ := ih six changed next small (by omega) A L asg D G R C ch h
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

/-- `address6`'s scan that marks `address` a duplicate: each configured place of `address` from
`at` on is marked not assigned, every other mark is kept, and it reports a change only when it was
entered with one or it marked a place that was assigned. -/
theorem address6_loop1_marks (address : U128) :
    ∀ (fuel : Nat) (six : Configured6) (changed : Bool) («at» : Usize), six.len.val ≤ 8 →
      six.len.val - «at».val = fuel →
      ∀ A L asg D G R C ch, Ip.address6_loop1 address six changed «at» = ok (A, L, asg, D, G, R, C, ch) →
        (∀ j, asg.val[j]? = if «at».val ≤ j ∧ j < six.len.val ∧
            (six.addresses.val[j]?.map (·.address)) = some address then some false
          else six.assigned.val[j]?) ∧
        (ch = true → changed = true ∨ ∃ j, «at».val ≤ j ∧ j < six.len.val ∧
          (six.addresses.val[j]?.map (·.address)) = some address ∧ six.assigned.val[j]? ≠ some false) := by
  intro fuel
  induction fuel with
  | zero =>
    intro six changed i small rest A L asg D G R C ch h
    rw [Ip.address6_loop1, ite_eq_right (by scalar_tac)] at h
    simp only [Result.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, -, rfl, -, -, -, -, rfl⟩ := h
    refine ⟨fun j => ?_, fun hc => Or.inl hc⟩
    exact (ite_no (fun h => by omega)).symm
  | succ fuel ih =>
    intro six changed i small rest A L asg D G R C ch h
    rw [Ip.address6_loop1, ite_eq_left (by scalar_tac)] at h
    have hA : six.addresses.val.length = 8 := by
      have h8 := six.addresses.property; rw [show (8#usize : Usize).val = 8 from rfl] at h8; exact h8
    have hB : six.assigned.val.length = 8 := by
      have h8 := six.assigned.property; rw [show (8#usize : Usize).val = 8 from rfl] at h8; exact h8
    have hi : i.val < six.len.val := by omega
    obtain ⟨c, hc, hcv⟩ := ok_of_spec (Array.index_usize_spec six.addresses i (by scalar_tac))
    obtain ⟨b, hb, hbv⟩ := ok_of_spec (Array.index_usize_spec six.assigned i (by scalar_tac))
    obtain ⟨next, hnext, hnextv⟩ := ok_of_spec (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    have hn : next.val = i.val + 1 := by scalar_tac
    have hca : six.addresses.val[i.val]? = some c := by
      rw [List.getElem?_eq_getElem (by omega), hcv]
    have hba : six.assigned.val[i.val]? = some b := by
      rw [List.getElem?_eq_getElem (by omega), hbv]
    -- Places other than `i` are decided by the rest of the scan.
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
      obtain ⟨upd, hupd, hupdv⟩ := ok_of_spec (Array.update_spec six.assigned i false (by scalar_tac))
      rw [hupd, bind_ok, hnext, bind_ok] at h
      obtain ⟨hm, -⟩ := ih { six with assigned := upd } true next small
        (by change six.len.val - next.val = fuel; omega) A L asg D G R C ch h
      have hupdj : ∀ j, upd.val[j]? = if j = i.val then some false else six.assigned.val[j]? := by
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
      obtain ⟨hm, hch⟩ := ih six changed next small (by omega) A L asg D G R C ch h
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

/-- `address6`'s scan that marks `address` invalid: each configured place of `address` from
`at` on is marked not assigned, every other mark is kept, and it reports a change only when it was
entered with one or it marked a place that was assigned. -/
theorem address6_loop2_marks (address : U128) :
    ∀ (fuel : Nat) (six : Configured6) (changed : Bool) («at» : Usize), six.len.val ≤ 8 →
      six.len.val - «at».val = fuel →
      ∀ A L asg D G R C ch, Ip.address6_loop2 address six changed «at» = ok (A, L, asg, D, G, R, C, ch) →
        (∀ j, asg.val[j]? = if «at».val ≤ j ∧ j < six.len.val ∧
            (six.addresses.val[j]?.map (·.address)) = some address then some false
          else six.assigned.val[j]?) ∧
        (ch = true → changed = true ∨ ∃ j, «at».val ≤ j ∧ j < six.len.val ∧
          (six.addresses.val[j]?.map (·.address)) = some address ∧ six.assigned.val[j]? ≠ some false) := by
  intro fuel
  induction fuel with
  | zero =>
    intro six changed i small rest A L asg D G R C ch h
    rw [Ip.address6_loop2, ite_eq_right (by scalar_tac)] at h
    simp only [Result.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, -, rfl, -, -, -, -, rfl⟩ := h
    refine ⟨fun j => ?_, fun hc => Or.inl hc⟩
    exact (ite_no (fun h => by omega)).symm
  | succ fuel ih =>
    intro six changed i small rest A L asg D G R C ch h
    rw [Ip.address6_loop2, ite_eq_left (by scalar_tac)] at h
    have hA : six.addresses.val.length = 8 := by
      have h8 := six.addresses.property; rw [show (8#usize : Usize).val = 8 from rfl] at h8; exact h8
    have hB : six.assigned.val.length = 8 := by
      have h8 := six.assigned.property; rw [show (8#usize : Usize).val = 8 from rfl] at h8; exact h8
    have hi : i.val < six.len.val := by omega
    obtain ⟨c, hc, hcv⟩ := ok_of_spec (Array.index_usize_spec six.addresses i (by scalar_tac))
    obtain ⟨b, hb, hbv⟩ := ok_of_spec (Array.index_usize_spec six.assigned i (by scalar_tac))
    obtain ⟨next, hnext, hnextv⟩ := ok_of_spec (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    have hn : next.val = i.val + 1 := by scalar_tac
    have hca : six.addresses.val[i.val]? = some c := by
      rw [List.getElem?_eq_getElem (by omega), hcv]
    have hba : six.assigned.val[i.val]? = some b := by
      rw [List.getElem?_eq_getElem (by omega), hbv]
    -- Places other than `i` are decided by the rest of the scan.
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
      obtain ⟨upd, hupd, hupdv⟩ := ok_of_spec (Array.update_spec six.assigned i false (by scalar_tac))
      rw [hupd, bind_ok, hnext, bind_ok] at h
      obtain ⟨hm, -⟩ := ih { six with assigned := upd } true next small
        (by change six.len.val - next.val = fuel; omega) A L asg D G R C ch h
      have hupdj : ∀ j, upd.val[j]? = if j = i.val then some false else six.assigned.val[j]? := by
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
      obtain ⟨hm, hch⟩ := ih six changed next small (by omega) A L asg D G R C ch h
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

/-- The configured addresses of a table whose marks are `asg`: the places of `a` marked `b`,
the others as before, read as `rfc/ip` marks them (`Whole.Six.mark`). -/
theorem configuredOf_marked {six : Configured6} {asg : Std.Array Bool 8#usize} {a : U128} {b : Bool}
    (small : six.len.val ≤ 8)
    (hm : ∀ j, asg.val[j]? = if 0 ≤ j ∧ j < six.len.val ∧
        (six.addresses.val[j]?.map (·.address)) = some a then some b else six.assigned.val[j]?) :
    configuredOf { six with assigned := asg } =
      (configuredOf six).map (fun e => if e.cidr.1 = FictionetSpec.Ip.natBytes 16 a.val then { e with assigned := b } else e) := by
  have hA : six.addresses.val.length = 8 := by
    have h8 := six.addresses.property; rw [show (8#usize : Usize).val = 8 from rfl] at h8; exact h8
  have hB : six.assigned.val.length = 8 := by
    have h8 := six.assigned.property; rw [show (8#usize : Usize).val = 8 from rfl] at h8; exact h8
  have hC : asg.val.length = 8 := by
    have h8 := asg.property; rw [show (8#usize : Usize).val = 8 from rfl] at h8; exact h8
  have hD : six.deprecated.val.length = 8 := by
    have h8 := six.deprecated.property; rw [show (8#usize : Usize).val = 8 from rfl] at h8; exact h8
  unfold configuredOf placesOf
  rw [List.map_map]
  apply List.ext_getElem
  · simp [hA, hB, hC, hD]
  · intro j h1 h2
    simp only [List.length_map, List.length_zip, List.length_take, hA, hC, hD] at h1
    have hj : j < six.len.val := by omega
    simp only [List.getElem_map, List.getElem_zip, List.getElem_take, Function.comp_apply, cidr6Of]
    have hmj := hm j
    rw [List.getElem?_eq_getElem (by omega : j < asg.val.length),
      List.getElem?_eq_getElem (by omega : j < six.addresses.val.length),
      List.getElem?_eq_getElem (by omega : j < six.assigned.val.length)] at hmj
    simp only [Option.map_some, Option.some.injEq] at hmj
    by_cases ha : (six.addresses.val[j]'(by omega)).address = a
    · rw [ite_yes ⟨Nat.zero_le _, hj, ha⟩] at hmj
      rw [Option.some.inj hmj, ite_yes (by rw [ha])]
    · rw [ite_no (fun h => ha h.2.2)] at hmj
      rw [Option.some.inj hmj, ite_no (fun h => ha (UScalar.eq_of_val_eq (natBytes16_inj _ _
        (by have := (six.addresses.val[j]'(by omega)).address.hBounds; simpa using this)
        (by have := a.hBounds; simpa using this) h)))]

/-- A report that marks a configured place of `a` that had the other mark changes the configured
addresses `rfc/ip` reads. -/
theorem configuredOf_mark_changes {six : Configured6} {a : U128} {b : Bool} (small : six.len.val ≤ 8)
    {j : Nat} (hj : j < six.len.val) (ha : (six.addresses.val[j]?.map (·.address)) = some a)
    (hb : six.assigned.val[j]? ≠ some b) :
    (configuredOf six).map (fun e => if e.cidr.1 = FictionetSpec.Ip.natBytes 16 a.val then { e with assigned := b } else e) ≠
      configuredOf six := by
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
  simp only [FictionetSpec.Ip.Host.Whole.SixEntry.mk.injEq, true_and, and_true] at e
  exact hb (by rw [e])

end IpLayerSix
