import FictionetLayerTcp
import Library

/-! # `Ring::front`, the one place proofs read it

`front` lends the first `count` bytes of the storage from the ring's start
as two runs: one run when they do not pass the end of the storage, else the
part up to the end and the part from the storage's start. For no bytes it
lends two empty runs.

`front_effect` states a run as `FrontRun`. It is the only proof that
unfolds `ring.Ring.front`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- The empty run a ring call lends for no bytes. -/
abbrev emptyRun : Slice U8 := Aeneas.Std.Array.to_slice (Aeneas.Std.Array.empty U8)

/-- A run of `front`. -/
inductive FrontRun {B : Type} (iR : core.convert.AsRef B (Slice U8)) (r : ring.Ring B)
    (count : Usize) : Slice U8 × Slice U8 → Prop
  /-- No bytes: two empty runs. -/
  | empty {s : Slice U8}
      (view : iR.as_ref r.storage = ok s)
      (zero : count = 0#usize) :
      FrontRun iR r count (emptyRun, emptyRun)
  /-- The bytes end inside the storage: one run. -/
  | whole {s : Slice U8} {stop : Usize} {run : Slice U8}
      (view : iR.as_ref r.storage = ok s)
      (nonzero : ¬ count = 0#usize)
      (stopAt : r.start + count = ok stop)
      (fits : stop ≤ Slice.len s)
      (part : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) s
        { start := r.start, «end» := stop } = ok run) :
      FrontRun iR r count (run, emptyRun)
  /-- The bytes pass the end: the part to the end, then the part from the start. -/
  | split {s : Slice U8} {stop over : Usize} {head tail : Slice U8}
      (view : iR.as_ref r.storage = ok s)
      (nonzero : ¬ count = 0#usize)
      (stopAt : r.start + count = ok stop)
      (past : ¬ stop ≤ Slice.len s)
      (toEnd : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8) s
        { start := r.start } = ok head)
      (wrapped : stop - Slice.len s = ok over)
      (fromStart : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) s
        { «end» := over } = ok tail) :
      FrontRun iR r count (head, tail)

/-- The effect lemma of `Ring::front`. -/
theorem front_effect {B : Type} (iR : core.convert.AsRef B (Slice U8))
    (iM : core.convert.AsMut B (Slice U8)) (r : ring.Ring B) (count : Usize)
    (runs : Slice U8 × Slice U8) :
    ring.Ring.front iR iM r count = ok runs ↔ FrontRun iR r count runs := by
  unfold ring.Ring.front
  constructor
  · intro h
    obtain ⟨s, view, h⟩ := Library.bind_eq_ok.mp h
    by_cases zero : count = 0#usize
    · simp only [ite_eq_left zero, lift, bind_ok] at h
      rw [← Library.ok_inj h]
      exact .empty view zero
    · simp only [ite_eq_right zero] at h
      obtain ⟨stop, stopAt, h⟩ := Library.bind_eq_ok.mp h
      by_cases fits : stop ≤ Slice.len s
      · rw [ite_eq_left fits] at h
        obtain ⟨run, part, h⟩ := Library.bind_eq_ok.mp h
        simp only [lift, bind_ok] at h
        rw [← Library.ok_inj h]
        exact .whole view zero stopAt fits part
      · rw [ite_eq_right fits] at h
        obtain ⟨head, toEnd, h⟩ := Library.bind_eq_ok.mp h
        obtain ⟨over, wrapped, h⟩ := Library.bind_eq_ok.mp h
        obtain ⟨tail, fromStart, h⟩ := Library.bind_eq_ok.mp h
        rw [← Library.ok_inj h]
        exact .split view zero stopAt fits toEnd wrapped fromStart
  · intro run
    cases run with
    | empty view zero => simp only [view, ite_eq_left zero, lift, bind_ok]
    | whole view nonzero stopAt fits part =>
      simp only [view, ite_eq_right nonzero, stopAt, ite_eq_left fits, part, lift, bind_ok]
    | split view nonzero stopAt past toEnd wrapped fromStart =>
      simp only [view, ite_eq_right nonzero, stopAt, ite_eq_right past, toEnd, wrapped, fromStart, bind_ok]

end TcpEffect
