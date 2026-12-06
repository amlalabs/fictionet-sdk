module

public import FictionetPz.Groups.split

/-! # `fictionet_pz::split`, the one place proofs read it

`split` checks whether a slice has at least `N` octets; if so, it splits off
the first `N` octets, converts that head slice into a fixed-size array, and
returns the pair of the head array and the remaining slice.

`split_effect` states every outcome as `SplitRun`, carrying the one step the
call takes. This is the only file that unfolds `fictionet_pz.split`. -/

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_pz

set_option autoImplicit false

namespace PzEffect

/-- What a run of `split` answers and the step it takes. -/
inductive SplitRun (N : Usize) (source : Slice U8) :
    Option (Std.Array U8 N × Slice U8) → Nat → Prop
  | short (below : Slice.len source < N) :
      SplitRun N source none 1
  | ok {head rest : Slice U8} {head1 : Std.Array U8 N}
      (atLeast : ¬ Slice.len source < N)
      (split : core.slice.Slice.split_at source N = ok (head, rest))
      (tryFrom : core.array.TryFromSharedArraySlice.try_from N head = ok (.Ok head1)) :
      SplitRun N source (some (head1, rest)) 1
  | err {head rest : Slice U8} {e : core.array.TryFromSliceError}
      (atLeast : ¬ Slice.len source < N)
      (split : core.slice.Slice.split_at source N = ok (head, rest))
      (tryFrom : core.array.TryFromSharedArraySlice.try_from N head = ok (.Err e)) :
      SplitRun N source none 1

/-- Every run of `split` produces the same outcome and step count. -/
theorem SplitRun.det {N : Usize} {source : Slice U8}
    {out1 out2 : Option (Std.Array U8 N × Slice U8)} {s1 s2 : Nat}
    (r1 : SplitRun N source out1 s1) (r2 : SplitRun N source out2 s2) :
    out1 = out2 ∧ s1 = s2 := by
  match r1, r2 with
  | .short (below := _), .short (below := _) => exact ⟨rfl, rfl⟩
  | .short (below := hlt1), .ok (atLeast := hge2) .. => exact absurd hlt1 hge2
  | .short (below := hlt1), .err (atLeast := hge2) .. => exact absurd hlt1 hge2
  | .ok (atLeast := hge1) .., .short (below := hlt2) => exact absurd hlt2 hge1
  | .ok (split := hsplit1) (tryFrom := htry1) ..,
    .ok (split := hsplit2) (tryFrom := htry2) .. =>
    rw [hsplit1, Result.ok.injEq, Prod.mk.injEq] at hsplit2
    obtain ⟨rfl, rfl⟩ := hsplit2
    rw [htry1, Result.ok.injEq, core.result.Result.Ok.injEq] at htry2
    subst htry2
    exact ⟨rfl, rfl⟩
  | .ok (split := hsplit1) (tryFrom := htry1) ..,
    .err (split := hsplit2) (tryFrom := htry2) .. =>
    rw [hsplit1, Result.ok.injEq, Prod.mk.injEq] at hsplit2
    obtain ⟨rfl, rfl⟩ := hsplit2
    rw [htry1, Result.ok.injEq] at htry2
    cases htry2
  | .err (atLeast := hge1) .., .short (below := hlt2) => exact absurd hlt2 hge1
  | .err (split := hsplit1) (tryFrom := htry1) ..,
    .ok (split := hsplit2) (tryFrom := htry2) .. =>
    rw [hsplit1, Result.ok.injEq, Prod.mk.injEq] at hsplit2
    obtain ⟨rfl, rfl⟩ := hsplit2
    rw [htry1, Result.ok.injEq] at htry2
    cases htry2
  | .err .., .err .. => exact ⟨rfl, rfl⟩

theorem split_to_run {N : Usize} {source : Slice U8}
    {out : Option (Std.Array U8 N × Slice U8)}
    (h : fictionet_pz.split N source = ok out) :
    SplitRun N source out 1 := by
  unfold fictionet_pz.split at h
  by_cases hlt : Slice.len source < N
  · simp only [hlt, ↓reduceIte] at h
    have hout := Result.ok.injEq.mp h
    subst hout
    exact .short hlt
  · simp only [hlt, ↓reduceIte] at h
    cases hsp : core.slice.Slice.split_at source N with
    | ret p =>
      rcases p with ⟨head, rest⟩
      rw [hsp, bind_ok] at h
      simp only [uncurry_apply_pair] at h
      cases htr : core.array.TryFromSharedArraySlice.try_from N head with
      | ret r =>
        rw [htr, bind_ok] at h
        cases r with
        | Ok head1 =>
          have hout := Result.ok.injEq.mp h
          subst hout
          exact .ok hlt hsp htr
        | Err e =>
          have hout := Result.ok.injEq.mp h
          subst hout
          exact .err hlt hsp htr
      | vis _ _ => rw [htr] at h; simp at h
      | div => rw [htr] at h; simp at h
    | vis _ _ => rw [hsp] at h; simp at h
    | div => rw [hsp] at h; simp at h

theorem split_of_run {N : Usize} {source : Slice U8}
    {out : Option (Std.Array U8 N × Slice U8)} {steps : Nat}
    (run : SplitRun N source out steps) :
    fictionet_pz.split N source = ok out := by
  unfold fictionet_pz.split
  match run with
  | .short (below := hlt) =>
    simp only [hlt, ↓reduceIte]
  | .ok (atLeast := hge) (split := hsplit) (tryFrom := htry) =>
    simp only [hge, ↓reduceIte]
    rw [hsplit, bind_ok]
    simp only [uncurry_apply_pair]
    rw [htry, bind_ok]
  | .err (atLeast := hge) (split := hsplit) (tryFrom := htry) =>
    simp only [hge, ↓reduceIte]
    rw [hsplit, bind_ok]
    simp only [uncurry_apply_pair]
    rw [htry, bind_ok]

/-- `split` returns `out` if and only if a `SplitRun` yields `out`. -/
theorem split_effect (N : Usize) (source : Slice U8)
    (out : Option (Std.Array U8 N × Slice U8)) :
    fictionet_pz.split N source = ok out ↔ SplitRun N source out 1 :=
  ⟨split_to_run, split_of_run⟩

end PzEffect
