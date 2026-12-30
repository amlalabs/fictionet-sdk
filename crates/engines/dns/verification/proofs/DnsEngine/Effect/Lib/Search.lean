import CoreProofs.Lemmas.Loop.For
import DnsEngine.Effect.Lib.Scalar

/-! # Loops that stop at the first place that fits

`Search n fits hit miss i r`: the loop, from place `i` on, answers `r`: `hit` of the
first place below `n` that `fits`, or `miss` when none does. `search` proves it of
a translated loop from what one turn does, and `searched` of a run that answered.
`any_row` is that for a loop over a table that answers whether some row fits, and
`first_row` for one that answers its place. -/

open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace DnsEffect.Lib

/-- What a search from place `i` answers. -/
def Search {α : Type} (n : Nat) (fits : Nat → Prop) (hit : Usize → α) (miss : α) (i : Nat)
    (r : α) : Prop :=
  (∃ k : Usize, i ≤ k.val ∧ k.val < n ∧ fits k.val ∧ (∀ j, i ≤ j → j < k.val → ¬ fits j) ∧
    r = hit k) ∨
  (∀ j, i ≤ j → j < n → ¬ fits j) ∧ r = miss

theorem search {α : Type} {n : Usize} {fits : Nat → Prop} {hit : Usize → α} {miss : α}
    {loop : Usize → Result α}
    (turn : ∀ i : Usize, i.val < n.val →
      fits i.val ∧ loop i = ok (hit i) ∨
        ¬ fits i.val ∧ loop i = (do let next ← i + 1#usize; loop next))
    (stop : ∀ i : Usize, n.val ≤ i.val → loop i = ok miss) (i : Usize) :
    ∃ r, loop i = ok r ∧ Search n.val fits hit miss i.val r := by
  by_cases below : i.val < n.val
  · rcases turn i below with ⟨fit, now⟩ | ⟨unfit, on⟩
    · exact ⟨_, now, .inl ⟨i, le_refl _, below, fit, fun j h h' => by omega, rfl⟩⟩
    · obtain ⟨next, step, after⟩ := Loop.loopIndex_next i n below
      obtain ⟨r, rest, found⟩ := search turn stop next
      refine ⟨r, by simp [on, step, rest], ?_⟩
      rw [after] at found
      rcases found with ⟨k, from_, lt, fit, first, is⟩ | ⟨none, is⟩
      · refine .inl ⟨k, by omega, lt, fit, fun j h h' => ?_, is⟩
        by_cases same : j = i.val
        · exact same ▸ unfit
        · exact first j (by omega) h'
      · refine .inr ⟨fun j h h' => ?_, is⟩
        by_cases same : j = i.val
        · exact same ▸ unfit
        · exact none j (by omega) h'
  · exact ⟨_, stop i (by omega), .inr ⟨fun j h h' => by omega, rfl⟩⟩
termination_by n.val - i.val
decreasing_by omega

/-- `search` for a loop that may fail: what it answers when it does answer. -/
theorem searched {α : Type} {n : Usize} {fits : Nat → Prop} {hit : Usize → α} {miss : α}
    {loop : Usize → Result α}
    (turn : ∀ (i : Usize) r, i.val < n.val → loop i = ok r →
      fits i.val ∧ r = hit i ∨ ¬ fits i.val ∧ ∃ next, i + 1#usize = ok next ∧ loop next = ok r)
    (stop : ∀ (i : Usize) r, n.val ≤ i.val → loop i = ok r → r = miss) {i : Usize} {r : α}
    (run : loop i = ok r) : Search n.val fits hit miss i.val r := by
  by_cases below : i.val < n.val
  · rcases turn i r below run with ⟨fit, is⟩ | ⟨unfit, next, step, rest⟩
    · exact .inl ⟨i, le_refl _, below, fit, fun j h h' => by omega, is⟩
    · obtain ⟨next', step', after⟩ := Loop.loopIndex_next i n below
      obtain rfl := ok_inj (step.symm.trans step')
      have found := searched turn stop rest
      rw [after] at found
      have from_ : ∀ {p : Nat → Prop}, (∀ j, i.val + 1 ≤ j → p j → ¬ fits j) →
          ∀ j, i.val ≤ j → p j → ¬ fits j := fun rest j low h => by
        rcases Nat.eq_or_lt_of_le low with same | low
        · exact same ▸ unfit
        · exact rest j low h
      rcases found with ⟨k, low, lt, fit, first, is⟩ | ⟨none, is⟩
      · exact .inl ⟨k, by omega, lt, fit, from_ first, is⟩
      · exact .inr ⟨from_ none, is⟩
  · exact .inr ⟨fun j h h' => by omega, stop i r (by omega) run⟩
termination_by n.val - i.val
decreasing_by omega

/-- A loop over the rows of a table that answers whether one of them fits. -/
theorem any_row {α : Type} {rows : Slice α} {Fits : Usize → α → Prop} {loop : Usize → Result Bool}
    {r : Bool}
    (turn : ∀ (i : Usize) (below : i.val < rows.val.length) r, loop i = ok r →
      Fits i rows.val[i.val] ∧ r = true ∨
        ¬ Fits i rows.val[i.val] ∧ ∃ next, i + 1#usize = ok next ∧ loop next = ok r)
    (stop : ∀ (i : Usize) r, ¬ i < Slice.len rows → loop i = ok r → r = false)
    (run : loop 0#usize = ok r) :
    r = true ↔ ∃ i row, rows.val[i.val]? = some row ∧ Fits i row := by
  have here : ∀ (i : Usize) (below : i.val < rows.val.length),
      (∃ k : Usize, k.val = i.val ∧ ∃ row, rows.val[k.val]? = some row ∧ Fits k row) ↔
        Fits i rows.val[i.val] := fun i below =>
    ⟨fun ⟨k, same, row, at_, fit⟩ => by
      obtain rfl := UScalar.eq_of_val_eq same
      exact Option.some.inj ((List.getElem?_eq_getElem below).symm.trans at_) ▸ fit,
      fun fit => ⟨i, rfl, _, List.getElem?_eq_getElem below, fit⟩⟩
  have found := searched (n := Slice.len rows) (hit := fun _ => true) (miss := false)
    (fits := fun j => ∃ k : Usize, k.val = j ∧ ∃ row, rows.val[k.val]? = some row ∧ Fits k row)
    (fun i r below run => by
      have below : i.val < rows.val.length := by simpa using below
      rw [here i below]
      exact turn i below r run)
    (fun i r past run => stop i r (by simpa using past) run) run
  rcases found with ⟨_, -, -, ⟨k, -, fit⟩, -, rfl⟩ | ⟨none, rfl⟩
  · exact iff_of_true rfl ⟨k, fit⟩
  · refine iff_of_false Bool.false_ne_true fun ⟨k, row, at_, fit⟩ => ?_
    exact none k.val k.val.zero_le (by simpa using (List.getElem?_eq_some_iff.mp at_).1)
      ⟨k, rfl, row, at_, fit⟩

/-- A loop over the rows of a table that answers the place of the first one that fits. -/
theorem first_row {α : Type} {rows : Slice α} {Fits : α → Prop}
    {loop : Usize → Result (Option Usize)} {found : Option Usize}
    (turn : ∀ (i : Usize) (below : i.val < rows.val.length) r, loop i = ok r →
      Fits rows.val[i.val] ∧ r = some i ∨
        ¬ Fits rows.val[i.val] ∧ ∃ next, i + 1#usize = ok next ∧ loop next = ok r)
    (stop : ∀ (i : Usize) r, ¬ i < Slice.len rows → loop i = ok r → r = none)
    (run : loop 0#usize = ok found) :
    (∃ place row, found = some place ∧ rows.val[place.val]? = some row ∧ Fits row) ∨
      found = none ∧ ∀ row ∈ rows.val, ¬ Fits row := by
  have found_ := searched (n := Slice.len rows) (hit := some) (miss := none)
    (fits := fun j => ∃ row, rows.val[j]? = some row ∧ Fits row)
    (fun i r below run => by
      have below : i.val < rows.val.length := by simpa using below
      simpa only [List.getElem?_eq_getElem below, Option.some.injEq, exists_eq_left'] using
        turn i below r run)
    (fun i r past run => stop i r (by simpa using past) run) run
  rcases found_ with ⟨k, -, -, ⟨row, fit⟩, -, rfl⟩ | ⟨none_, rfl⟩
  · exact .inl ⟨k, row, rfl, fit⟩
  · refine .inr ⟨rfl, fun row member fit => ?_⟩
    obtain ⟨j, at_⟩ := List.mem_iff_getElem?.1 member
    exact none_ j j.zero_le (by simpa using (List.getElem?_eq_some_iff.mp at_).1) ⟨row, at_, fit⟩

/-- A turn of such a loop answers `true`, or goes on at the next place. -/
theorem turn_ok {b r : Bool} {i : Usize} {loop : Usize → Result Bool} {P : Prop}
    (iff : b = true ↔ P)
    (run : (if b then ok true else do let next ← i + 1#usize; loop next) = ok r) :
    P ∧ r = true ∨ ¬ P ∧ ∃ next, i + 1#usize = ok next ∧ loop next = ok r := by
  rw [← iff]
  split at run
  · exact .inl ⟨by assumption, (ok_inj run).symm⟩
  · exact .inr ⟨by assumption, bind_ok_inv run⟩

/-- Some row fits, wherever it is. -/
theorem exists_mem {α : Type} {rows : Slice α} {P : α → Prop} :
    (∃ (i : Usize) (row : α), rows.val[i.val]? = some row ∧ P row) ↔ ∃ row ∈ rows.val, P row := by
  constructor
  · rintro ⟨i, row, at_, fit⟩; exact ⟨row, List.mem_of_getElem? at_, fit⟩
  · rintro ⟨row, member, fit⟩
    obtain ⟨j, lt, is_⟩ := List.getElem_of_mem member
    obtain ⟨i, rfl⟩ := usize_of_le (n := j) (m := Slice.len rows) (by simpa using lt.le)
    exact ⟨i, row, List.getElem?_eq_some_iff.2 ⟨lt, is_⟩, fit⟩

/-- Reading a place inside a slice. -/
theorem index_eq {α : Type} (xs : Slice α) (i : Usize) (h : i.val < xs.val.length) :
    Slice.index_usize xs i = ok xs.val[i.val] := by
  simp [Slice.index_usize, List.getElem?_eq_getElem h]

/-- A loop that may change each row: every row there was becomes a row as `Changed` says. -/
theorem each_changed {α : Type} {Changed : α → α → Prop} {loop : Slice α → Usize → Result (Slice α)}
    (turn : ∀ (s : Slice α) (i : Usize) (below : i.val < s.val.length) after, loop s i = ok after →
      ∃ (now : Slice α) (new : α) (next : Usize), now.val = s.val.set i.val new ∧
        Changed s.val[i.val] new ∧ i + 1#usize = ok next ∧ loop now next = ok after)
    (stop : ∀ (s : Slice α) (i : Usize) after, ¬ i.val < s.val.length → loop s i = ok after →
      after = s) {s after : Slice α} (run : loop s 0#usize = ok after) :
    after.val.length = s.val.length ∧ ∀ (j : Nat) new, after.val[j]? = some new →
      ∃ row, s.val[j]? = some row ∧ Changed row new := by
  suffices ∀ (s after : Slice α) (i : Usize), loop s i = ok after →
      after.val.length = s.val.length ∧ ∀ (j : Nat) new, after.val[j]? = some new →
        ∃ row, s.val[j]? = some row ∧ if i.val ≤ j then Changed row new else new = row by
    simpa using this s after _ run
  clear run s after
  intro s after i run
  induction left : s.val.length - i.val generalizing s i with
  | zero =>
    obtain rfl := stop s i after (by omega) run
    refine ⟨rfl, fun j new at_ => ⟨new, at_, ?_⟩⟩
    have := (List.getElem?_eq_some_iff.mp at_).1
    simp [show ¬ i.val ≤ j by omega]
  | succ k ih =>
    obtain ⟨now, new, next, set, changed, step, run⟩ := turn s i (by omega) after run
    have step : next.val = i.val + 1 := by simpa using add_val step
    obtain ⟨same, all⟩ := ih now next run (by simp [set]; omega)
    refine ⟨by simpa [set] using same, fun j last at_ => ?_⟩
    obtain ⟨row, was, is_⟩ := all j last at_
    rw [set, List.getElem?_set] at was
    grind

/-- A loop that changes each row the same way. -/
theorem each_row {α : Type} {f : α → α} {loop : Slice α → Usize → Result (Slice α)}
    (turn : ∀ (s : Slice α) (i : Usize), i.val < s.val.length → loop s i = (do
      let (row, back) ← Slice.index_mut_usize s i
      let next ← i + 1#usize
      loop (back (f row)) next))
    (stop : ∀ (s : Slice α) (i : Usize), ¬ i.val < s.val.length → loop s i = ok s)
    {s after : Slice α} (run : loop s 0#usize = ok after) : after.val = s.val.map f := by
  obtain ⟨same, all⟩ := each_changed (Changed := fun row new => new = f row)
    (fun s i below after run => by
      rw [turn s i below] at run
      obtain ⟨⟨row, back⟩, takes, run⟩ := bind_ok_inv run
      obtain ⟨next, step, run⟩ := bind_ok_inv run
      obtain ⟨at_, puts⟩ := slice_index_mut_ok takes
      obtain rfl := Option.some.inj ((List.getElem?_eq_getElem below).symm.trans at_)
      exact ⟨_, _, next, puts _, rfl, step, run⟩)
    (fun s i after past run => (ok_inj ((stop s i past).symm.trans run)).symm) run
  refine List.ext_getElem (by simpa using same) fun j below _ => ?_
  obtain ⟨row, at_, is_⟩ := all j _ (List.getElem?_eq_getElem below)
  simp [is_, (List.getElem?_eq_some_iff.mp at_).2]

end DnsEffect.Lib
