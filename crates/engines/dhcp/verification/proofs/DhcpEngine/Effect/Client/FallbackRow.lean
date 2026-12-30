import FictionetEngineDhcp.Groups.fallback_row_loop
import DhcpEngine.Effect.Result

/-! # `fallback_row`, the one place proofs read it

Form: Run + iff (`FallbackRowRun`, `fallback_row_loop_effect`,
`fallback_row_effect`).

The row of the configured defaults that holds a code, or the row count when
none does: the loop reads the rows in order and stops at the first that
holds the code. `fallback_row_loop_effect` states the loop's run;
`fallback_row_effect` states the call as the run from row 0 with nothing
found (the row count). These are the only proofs that unfold `fallback_row`
and its loop; `fallback_row_of_empty` is read from them. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpEffect

/-- A run of the loop of `fallback_row` over the first `count` rows, from
row `i`, with `found` so far, answering `r`. -/
inductive FallbackRowRun (fb : Slice U8) (code : U8) (count : Usize) :
    Usize → Usize → Usize → Prop
  /-- Past the last row: the row found so far. -/
  | done {found i : Usize} (stop : ¬ i < count) : FallbackRowRun fb code count found i found
  /-- Row `i` holds the code: it is found, and the loop stops. -/
  | hit {found i r : Usize} {own : U8} (more : i < count)
      (row : Slice.index_usize fb i = ok own) (holds : own = code)
      (rest : FallbackRowRun fb code count i count r) : FallbackRowRun fb code count found i r
  /-- Row `i` holds another code: the next row. -/
  | miss {found i i₁ r : Usize} {own : U8} (more : i < count)
      (row : Slice.index_usize fb i = ok own) (other : ¬ own = code)
      (next : i + 1#usize = ok i₁) (rest : FallbackRowRun fb code count found i₁ r) :
      FallbackRowRun fb code count found i r

private theorem loop_to_run (fb : Slice U8) (code : U8) (count : Usize) :
    ∀ (n : Nat) (found i r : Usize), count.val - i.val = n →
    fallback_row_loop fb code count found i = ok r → FallbackRowRun fb code count found i r := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro found i r hn h
    rw [fallback_row_loop] at h
    by_cases hlt : i < count
    · have hilt : i.val < count.val := (UScalar.lt_equiv _ _).1 hlt
      simp only [hlt, ↓reduceIte] at h
      obtain ⟨p, hp, h⟩ := bind_eq_ok.mp h
      by_cases hc : p = code
      · rw [ite_eq_left hc] at h
        exact .hit hlt hp hc (ih _ (by omega) _ _ _ rfl h)
      · rw [ite_eq_right hc] at h
        obtain ⟨i₁, hi, h⟩ := bind_eq_ok.mp h
        have hv := add_val hi
        have h1 : (1#usize).val = 1 := rfl
        exact .miss hlt hp hc hi (ih _ (by omega) _ _ _ rfl h)
    · simp only [hlt, ↓reduceIte] at h
      rw [← ok_inj h]
      exact .done hlt

private theorem loop_of_run {fb : Slice U8} {code : U8} {count found i r : Usize}
    (run : FallbackRowRun fb code count found i r) :
    fallback_row_loop fb code count found i = ok r := by
  induction run with
  | done hs =>
    rw [fallback_row_loop]
    simp only [hs, ↓reduceIte]
  | hit hm hp hc _ ih =>
    rw [fallback_row_loop]
    simp only [hm, ↓reduceIte]
    exact bind_eq_ok.mpr ⟨_, hp, by rw [ite_eq_left hc]; exact ih⟩
  | miss hm hp hc hi _ ih =>
    rw [fallback_row_loop]
    simp only [hm, ↓reduceIte]
    exact bind_eq_ok.mpr ⟨_, hp, by
      rw [ite_eq_right hc]; exact bind_eq_ok.mpr ⟨_, hi, ih⟩⟩

/-- The effect lemma of the loop of `fallback_row`. -/
theorem fallback_row_loop_effect (fb : Slice U8) (code : U8) (count found i r : Usize) :
    fallback_row_loop fb code count found i = ok r ↔ FallbackRowRun fb code count found i r :=
  ⟨loop_to_run fb code count _ found i r rfl, loop_of_run⟩

/-- The effect lemma of `fallback_row`. -/
theorem fallback_row_effect (fb : Slice U8) (code : U8) (r : Usize) :
    fallback_row fb code = ok r ↔
      FallbackRowRun fb code (Slice.len fb) (Slice.len fb) 0#usize r := by
  unfold fallback_row
  exact fallback_row_loop_effect fb code _ _ _ r

/-- With no default rows, `fallback_row` answers 0, the row count. -/
theorem fallback_row_of_empty (fb : Slice U8) (hlen : Slice.len fb = 0#usize) (code : U8) :
    fallback_row fb code = ok 0#usize := by
  rw [fallback_row_effect, hlen]
  exact .done (by simp)

private theorem fallback_run (fb : Slice U8) (code : U8) (i : Usize) :
    ∃ r, FallbackRowRun fb code fb.len fb.len i r := by
  by_cases more : i < fb.len
  · obtain ⟨own, row, -⟩ := ok_of_spec (Slice.index_usize_spec fb i (by scalar_tac))
    by_cases hit : own = code
    · exact ⟨i, .hit more row hit (.done (by simp))⟩
    obtain ⟨j, next, jv⟩ := ok_of_spec
      (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    obtain ⟨r, rest⟩ := fallback_run fb code j
    exact ⟨r, .miss more row hit next rest⟩
  · exact ⟨_, .done more⟩
termination_by fb.val.length - i.val
decreasing_by scalar_tac

theorem fallback_row_returns (fb : Slice U8) (code : U8) :
    ∃ r, fallback_row fb code = ok r := by
  obtain ⟨r, run⟩ := fallback_run fb code 0#usize
  exact ⟨r, (fallback_row_effect fb code r).mpr run⟩

end DhcpEffect
