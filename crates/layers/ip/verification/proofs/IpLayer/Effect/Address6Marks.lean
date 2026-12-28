import IpLayer.Effect.Address6

/-! # The marks `Ip::address6`'s scans set

Each scan marks every configured place of the reported address as the report says and keeps the
other marks (`address6_loopN_marks`); it reports a change exactly when it set a mark the place did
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

/-- What a scan of `address6` answers: the parts of the table, and whether a mark changed. -/
abbrev ScanAnswer := Std.Array Cidr6 8#usize × Usize × Std.Array Bool 8#usize × Std.Array Bool 8#usize ×
  Std.Array Bool 8#usize × U128 × U128 × U64 × Bool

/-- A scan of `six` from place `from_` on answers with every configured place of `address` marked
`unique` and the rest of the table as it was, but for which addresses are refused; it tells of a
change when it was entered with one (`changed`) or a place had the other mark. -/
def ScanMarks (six : Configured6) (address : U128) (unique : Bool) (from_ : Nat) (changed : Bool)
    (answer : Result ScanAnswer) : Prop :=
  ∃ asg ref ch, answer = ok (six.addresses, six.len, asg, six.deprecated, ref, six.gateway, six.router,
      six.changes, ch) ∧
    (∀ j, asg.val[j]? = if from_ ≤ j ∧ j < six.len.val ∧
        (six.addresses.val[j]?.map (·.address)) = some address then some unique
      else six.assigned.val[j]?) ∧
    (ch = true ↔ changed = true ∨ ∃ j, from_ ≤ j ∧ j < six.len.val ∧
      (six.addresses.val[j]?.map (·.address)) = some address ∧ six.assigned.val[j]? ≠ some unique)

/-- The three scans of `address6` are one loop, which marks `address` as the report says (`unique`). -/
private theorem scan_marks {scan : Configured6 → Bool → Usize → Result ScanAnswer} (address : U128)
    (unique : Bool)
    (step : ∀ six changed «at», scan six changed «at» =
      if «at» < six.len then do
        let c ← Array.index_usize six.addresses «at»
        if c.address = address then do
          let (_, back) ← Array.index_mut_usize six.refused «at»
          let b ← Array.index_usize six.assigned «at»
          if b != unique then do
            let a ← Array.update six.assigned «at» unique
            let next ← «at» + 1#usize
            let r := back (¬ unique)
            scan { six with assigned := a, refused := r } true next
          else do
            let next ← «at» + 1#usize
            let r := back (¬ unique)
            scan { six with refused := r } changed next
        else do
          let next ← «at» + 1#usize
          scan six changed next
      else ok (six.addresses, six.len, six.assigned, six.deprecated, six.refused, six.gateway,
        six.router, six.changes, changed)) :
    ∀ (fuel : Nat) (six : Configured6) (changed : Bool) («at» : Usize), six.len.val ≤ 8 →
      six.len.val - «at».val = fuel →
      ScanMarks six address unique «at».val changed (scan six changed «at») := by
  intro fuel
  induction fuel with
  | zero =>
    intro six changed i _ rest
    rw [step, ite_eq_right (by scalar_tac)]
    exact ⟨_, _, _, rfl, fun j => (ite_no (fun h => by omega)).symm, by grind⟩
  | succ fuel ih =>
    intro six changed i small rest
    obtain ⟨c, hc, hcv⟩ := ok_of_spec (Array.index_usize_spec six.addresses i (by scalar_tac))
    obtain ⟨b, hb, hbv⟩ := ok_of_spec (Array.index_usize_spec six.assigned i (by scalar_tac))
    obtain ⟨old, hold, -⟩ := ok_of_spec (Array.index_usize_spec six.refused i (by scalar_tac))
    obtain ⟨a, ha, hav⟩ := ok_of_spec (Array.update_spec six.assigned i unique (by scalar_tac))
    obtain ⟨next, hnext, hnextv⟩ := ok_of_spec (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    have after : next.val = i.val + 1 := by simpa using hnextv
    have inside : i.val < six.len.val := by omega
    have here : six.addresses.val[i.val]? = some c := by rw [hcv]; simp
    have mark : six.assigned.val[i.val]? = some b := by rw [hbv]; simp
    have set : ∀ j, a.val[j]? = if j = i.val then some unique else six.assigned.val[j]? := by
      intro j; rw [hav]; simp only [Array.set_val_eq, List.getElem?_set]; grind
    have put : Array.index_mut_usize six.refused i = ok (old, six.refused.set i) := by
      simp only [Array.index_mut_usize, hold, bind_tc_ok]
    rw [step, ite_eq_left (by scalar_tac), hc, bind_ok]
    have rest' : six.len.val - next.val = fuel := by omega
    simp only [put, hb, ha, hnext, bind_ok, Std.uncurry_apply_pair]
    split
    · split
      · obtain ⟨asg, ref, ch, run, marks, told⟩ :=
          ih { six with assigned := a, refused := six.refused.set i (¬ unique) } true next small rest'
        exact ⟨asg, ref, ch, run, by grind, by grind⟩
      · obtain ⟨asg, ref, ch, run, marks, told⟩ :=
          ih { six with refused := six.refused.set i (¬ unique) } changed next small rest'
        exact ⟨asg, ref, ch, run, by grind, by grind⟩
    · obtain ⟨asg, ref, ch, run, marks, told⟩ := ih six changed next small rest'
      exact ⟨asg, ref, ch, run, by grind, by grind⟩

/-- The scan for the report that `address` is unique. -/
theorem address6_loop0_marks (address : U128) (six : Configured6) (small : six.len.val ≤ 8) :
    ScanMarks six address true 0 false (Ip.address6_loop0 address six false 0#usize) :=
  scan_marks address true (fun _ _ _ => by rw [Ip.address6_loop0]) _ six false 0#usize small rfl

/-- The scan for the report that `address` is a duplicate. -/
theorem address6_loop1_marks (address : U128) (six : Configured6) (small : six.len.val ≤ 8) :
    ScanMarks six address false 0 false (Ip.address6_loop1 address six false 0#usize) :=
  scan_marks address false (fun _ _ _ => by rw [Ip.address6_loop1]) _ six false 0#usize small rfl

/-- The scan for the report that `address` is no longer valid. -/
theorem address6_loop2_marks (address : U128) (six : Configured6) (small : six.len.val ≤ 8) :
    ScanMarks six address false 0 false (Ip.address6_loop2 address six false 0#usize) :=
  scan_marks address false (fun _ _ _ => by rw [Ip.address6_loop2]) _ six false 0#usize small rfl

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
