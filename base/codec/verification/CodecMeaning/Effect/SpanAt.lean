module

public import FictionetCodec.Groups.checksum_span_at

/-! # `checksum::span_at`, the one place proofs read it

`span_at` checks `at_ + count` without overflow and returns the subslice
`bytes[at_..at_ + count]` when it fits, or `none` otherwise.

`span_at_effect` states both branches as `SpanAtRun`, carrying the one step the
call takes. This is the only file that unfolds `checksum.span_at`. -/

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_codec

set_option autoImplicit false

namespace CodecEffect

/-- What a run of `checksum::span_at` answers and the step it takes. -/
inductive SpanAtRun (bytes : Slice U8) (at_ count : Usize) : Option (Slice U8) → Nat → Prop
  | overflow (checked : Usize.checked_add at_ count = none) :
      SpanAtRun bytes at_ count none 1
  | get {end_ : Usize} {out : Option (Slice U8)}
      (checked : Usize.checked_add at_ count = some end_)
      (slice : core.slice.Slice.get (core.slice.index.SliceIndexRangeUsizeSlice U8)
        bytes { start := at_, «end» := end_ } = ok out) :
      SpanAtRun bytes at_ count out 1

/-- Every run of `checksum::span_at` produces the same option and step count. -/
theorem SpanAtRun.det {bytes : Slice U8} {at_ count : Usize}
    {out1 out2 : Option (Slice U8)} {s1 s2 : Nat}
    (r1 : SpanAtRun bytes at_ count out1 s1) (r2 : SpanAtRun bytes at_ count out2 s2) :
    out1 = out2 ∧ s1 = s2 := by
  match r1, r2 with
  | .overflow (checked := _), .overflow (checked := _) => exact ⟨rfl, rfl⟩
  | .overflow (checked := ha1), .get (checked := ha2) .. => rw [ha1] at ha2; cases ha2
  | .get (checked := ha1) .., .overflow (checked := ha2) => rw [ha1] at ha2; cases ha2
  | .get (checked := ha1) (slice := hg1), .get (checked := ha2) (slice := hg2) =>
    rw [ha1, Option.some.injEq] at ha2
    subst ha2
    rw [hg1, Result.ok.injEq] at hg2
    exact ⟨hg2, rfl⟩

theorem span_at_to_run {bytes : Slice U8} {at_ count : Usize} {out : Option (Slice U8)}
    (h : checksum.span_at bytes at_ count = ok out) :
    SpanAtRun bytes at_ count out 1 := by
  unfold checksum.span_at at h
  simp only [lift, bind_ok] at h
  cases hadd : Usize.checked_add at_ count with
  | none =>
    rw [hadd] at h
    have hout := Result.ok.injEq.mp h
    subst hout
    exact .overflow hadd
  | some end_ =>
    rw [hadd] at h
    exact .get hadd h

theorem span_at_of_run {bytes : Slice U8} {at_ count : Usize}
    {out : Option (Slice U8)} {steps : Nat}
    (run : SpanAtRun bytes at_ count out steps) :
    checksum.span_at bytes at_ count = ok out := by
  unfold checksum.span_at
  simp only [lift, bind_ok]
  match run with
  | .overflow (checked := hadd) => rw [hadd]
  | .get (checked := hadd) (slice := hget) => rw [hadd]; exact hget

/-- `checksum::span_at` returns `out` if and only if a `SpanAtRun` yields `out`. -/
theorem span_at_effect (bytes : Slice U8) (at_ count : Usize) (out : Option (Slice U8)) :
    checksum.span_at bytes at_ count = ok out ↔ SpanAtRun bytes at_ count out 1 :=
  ⟨span_at_to_run, span_at_of_run⟩

end CodecEffect
