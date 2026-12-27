module

public import FictionetPz.Groups.split
import all FictionetPz.Groups.split

/-! # `fictionet_pz::split`, the one place proofs read it

`split` checks whether a slice has at least `N` octets; if so, it splits off
the first `N` octets, converts that head slice into a fixed-size array, and
returns the pair of the head array and the remaining slice.

`split_effect` states every outcome as `SplitRun`. This is the only file that
unfolds `fictionet_pz.split`. -/

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_pz

set_option autoImplicit false

namespace PzEffect

/-- What a run of `split` answers. -/
inductive SplitRun (N : Usize) (source : Slice U8) :
    Option (Std.Array U8 N × Slice U8) → Prop
  | short (below : Slice.len source < N) :
      SplitRun N source none
  | ok {head rest : Slice U8} {head1 : Std.Array U8 N}
      (atLeast : ¬ Slice.len source < N)
      (split : core.slice.Slice.split_at source N = ok (head, rest))
      (tryFrom : core.array.TryFromSharedArraySlice.try_from N head = ok (.Ok head1)) :
      SplitRun N source (some (head1, rest))
  | err {head rest : Slice U8} {e : core.array.TryFromSliceError}
      (atLeast : ¬ Slice.len source < N)
      (split : core.slice.Slice.split_at source N = ok (head, rest))
      (tryFrom : core.array.TryFromSharedArraySlice.try_from N head = ok (.Err e)) :
      SplitRun N source none

theorem split_to_run {N : Usize} {source : Slice U8}
    {out : Option (Std.Array U8 N × Slice U8)}
    (h : fictionet_pz.split N source = ok out) :
    SplitRun N source out := by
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
    {out : Option (Std.Array U8 N × Slice U8)}
    (run : SplitRun N source out) :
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
    fictionet_pz.split N source = ok out ↔ SplitRun N source out :=
  ⟨split_to_run, split_of_run⟩

end PzEffect
