import FictionetEngineHttp1.Groups.fields_Quoting

/-! List members in field values (RFC 9110 5.6.1): the translated `member`
never fails on a value an allocation can hold, the empty first member
(`end` zero) included, and its trimming stays inside the member. -/

namespace Http1EngineProofs

open Aeneas Aeneas.Std Result
open fictionet_engine_http1

private theorem okOf {α : Type} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ v, m = ok v ∧ P v := by
  cases m <;> simp_all

theorem field_at_ok (bytes : Slice U8) (i : Usize) : ∃ x, fields.at bytes i = ok x := by
  unfold fields.at
  simp only [core.slice.Slice.get,
    core.slice.index.Usize.get, bind_ok]
  split <;> simp

theorem field_blank_ok (bytes : Slice U8) (i : Usize) : ∃ b, fields.blank bytes i = ok b := by
  obtain ⟨x, hx⟩ := field_at_ok bytes i
  simp only [fields.blank, hx, lift, bind_ok]
  exact ⟨_, rfl⟩

/-- The trailing-whitespace loop is total for every pair of indices, `end`
zero included, and gives an end between `start` and the one it began with. -/
theorem member_loop2_spec (value : Slice U8) (start stop : Usize) :
    ∃ r, fields.member_loop2 value start stop = ok r ∧ r.val ≤ stop.val ∧
      (start.val ≤ stop.val → start.val ≤ r.val) := by
  induction h : stop.val generalizing stop with
  | zero =>
    refine ⟨stop, ?_, by omega, by omega⟩
    unfold fields.member_loop2
    have : ¬ start < stop := by scalar_tac
    simp [this]
  | succ n ih =>
    unfold fields.member_loop2
    by_cases lt : start < stop
    · obtain ⟨i, hi, vi⟩ := okOf (Usize.sub_spec (x := stop) (y := 1#usize) (by scalar_tac))
      obtain ⟨b, hb⟩ := field_blank_ok value i
      cases b with
      | true =>
        obtain ⟨r, hr, le, ge⟩ := ih i (by scalar_tac)
        refine ⟨r, ?_, by omega, fun _ => ge (by scalar_tac)⟩
        simp [lt, hi, hb, hr]
      | false =>
        refine ⟨stop, ?_, by omega, fun _ => by omega⟩
        simp [lt, hi, hb]
    · refine ⟨stop, ?_, by omega, fun _ => by scalar_tac⟩
      simp [lt]

/-- At `end` zero the loop returns at once: there is no octet before it. -/
theorem member_loop2_at_zero (value : Slice U8) (start : Usize) :
    fields.member_loop2 value start 0#usize = ok 0#usize := by
  unfold fields.member_loop2
  have : ¬ start < 0#usize := by scalar_tac
  simp [this]

/-- The leading-whitespace loop is total and stops between where it began
and `stop`. -/
theorem member_loop1_spec (value : Slice U8) (stop start : Usize) (le : start.val ≤ stop.val) :
    ∃ r, fields.member_loop1 value stop start = ok r ∧ start.val ≤ r.val ∧ r.val ≤ stop.val := by
  induction h : stop.val - start.val generalizing start with
  | zero =>
    refine ⟨start, ?_, by omega, le⟩
    unfold fields.member_loop1
    obtain ⟨b, hb⟩ := field_blank_ok value start
    have : ¬ start < stop := by scalar_tac
    simp [hb, this]
  | succ n ih =>
    unfold fields.member_loop1
    obtain ⟨b, hb⟩ := field_blank_ok value start
    have lt : start < stop := by scalar_tac
    cases b with
    | true =>
      obtain ⟨s, hs, vs⟩ := okOf (Usize.add_spec (x := start) (y := 1#usize) (by scalar_tac))
      obtain ⟨r, hr, ge, le'⟩ := ih s (by scalar_tac) (by scalar_tac)
      refine ⟨r, ?_, by scalar_tac, le'⟩
      simp [hb, lt, hs, hr]
    | false =>
      refine ⟨start, ?_, by omega, le⟩
      simp [hb, lt]

/-- The comma scan is total from any index within the value and stops
within the value. It stops short (`going` false) only after taking at
least one octet, unless it was told to stop at once. -/
theorem member_loop0_spec (value : Slice U8) (i : Usize) (quoting : fields.Quoting) (going : Bool)
    (within : i.val ≤ value.length) :
    ∃ j g, fields.member_loop0 value i quoting going = ok (j, g) ∧
      i.val ≤ j.val ∧ j.val ≤ value.length ∧
      (g = true ∨ (going = false ∧ j = i) ∨ i.val < j.val) := by
  induction h : value.length - i.val generalizing i quoting going with
  | zero =>
    refine ⟨i, going, ?_, le_refl _, within, ?_⟩
    · unfold fields.member_loop0
      have : ¬ i < Slice.len value := by scalar_tac
      simp [this]
    · cases going <;> simp
  | succ n ih =>
    unfold fields.member_loop0
    by_cases go : going = true
    · subst go
      have lt : i < Slice.len value := by scalar_tac
      obtain ⟨x, hx⟩ := field_at_ok value i
      obtain ⟨s, hs, vs⟩ := okOf (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
      have step : ∀ q g', ∃ j g, fields.member_loop0 value s q g' = ok (j, g) ∧
          i.val ≤ j.val ∧ j.val ≤ value.length ∧
          (g = true ∨ (true = false ∧ j = i) ∨ i.val < j.val) := by
        intro q g'
        obtain ⟨j, g, hr, ge, le, gj⟩ := ih s q g' (by scalar_tac) (by scalar_tac)
        exact ⟨j, g, hr, by scalar_tac, le, Or.inr (Or.inr (by scalar_tac))⟩
      simp only [lt, decide_true, Bool.and_self, ↓reduceIte, hx, bind_ok, lift]
      -- Every arm of the quoting match is `ok` of the next state; the loop
      -- then goes on from `s`.
      cases quoting <;> (repeat' split) <;> simp only [bind_ok, hs] <;> exact step _ _
    · have go' : going = false := by simpa using go
      subst go'
      refine ⟨i, false, ?_, le_refl _, within, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
      simp

/-- `member` never fails on a value shorter than the largest `usize` (any
value an allocation holds), from any index within it, the empty first
member included. Its member lies within the value, and the next one starts
past it. -/
theorem member_spec (value : Slice U8) (start : Usize)
    (fits : value.length < Usize.max) (within : start.val ≤ value.length) :
    ∃ m, fields.member value start = ok m ∧
      start.val ≤ m.start.val ∧ m.start.val ≤ m.end.val ∧ m.end.val < m.next.val ∧
      m.next.val ≤ value.length + 1 := by
  obtain ⟨j, g, h0, ge, le, gj⟩ := member_loop0_spec value start .Outside true within
  obtain ⟨stop, hstop, vstop, sle⟩ : ∃ stop : Usize,
      (if g then ok j else j - 1#usize) = ok stop ∧ stop.val ≤ value.length ∧
        start.val ≤ stop.val := by
    cases g with
    | true => exact ⟨j, by simp, le, ge⟩
    | false =>
      have past : start.val < j.val := by simpa using gj
      obtain ⟨s, hs, vs⟩ := okOf (Usize.sub_spec (x := j) (y := 1#usize) (by scalar_tac))
      exact ⟨s, by simpa using hs, by scalar_tac, by scalar_tac⟩
  obtain ⟨s, h1, s1, s2⟩ := member_loop1_spec value stop start sle
  obtain ⟨e, h2, e1, e2⟩ := member_loop2_spec value s stop
  obtain ⟨n, hn, vn⟩ := okOf (Usize.add_spec (x := stop) (y := 1#usize) (by scalar_tac))
  refine ⟨{ start := s, «end» := e, next := n }, ?_, s1, e2 s2, by scalar_tac, by scalar_tac⟩
  cases g <;> simp only [Bool.false_eq_true, ↓reduceIte] at hstop <;>
    simp [fields.member, h0, hstop, h1, h2, hn]

end Http1EngineProofs
