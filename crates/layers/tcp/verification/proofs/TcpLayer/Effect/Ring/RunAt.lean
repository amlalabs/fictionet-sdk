import FictionetLayerTcp
import Library
import TcpLayer.Effect.Ring.Front
import TcpLayer.Effect.Ring.Wrap

/-! # `Ring::run_at`, the one place proofs read it

`run_at` lends the `count` bytes held `offset` bytes past the ring's start
as two runs: the position is wrapped (`ring::wrap`); one run when the bytes
do not pass the end of the storage, else the part up to the end and the
part from the storage's start. For no bytes it lends two empty runs.

`run_at_effect` states a run as `RunAtRun`. It is the only proof that
unfolds `ring.Ring.run_at`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- A run of `run_at`. -/
inductive RunAtRun {B : Type} (iR : core.convert.AsRef B (Slice U8)) (r : ring.Ring B)
    (offset count : Usize) : Slice U8 × Slice U8 → Prop
  /-- No bytes: two empty runs. -/
  | empty {s : Slice U8}
      (view : iR.as_ref r.storage = ok s)
      (zero : count = 0#usize) :
      RunAtRun iR r offset count (emptyRun, emptyRun)
  /-- The bytes end inside the storage: one run. -/
  | whole {s : Slice U8} {pos at_ stop : Usize} {run : Slice U8}
      (view : iR.as_ref r.storage = ok s)
      (nonzero : ¬ count = 0#usize)
      (advance : r.start + offset = ok pos)
      (wrap : ring.wrap pos (Slice.len s) = ok at_)
      (stopAt : at_ + count = ok stop)
      (fits : stop ≤ Slice.len s)
      (part : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) s
        { start := at_, «end» := stop } = ok run) :
      RunAtRun iR r offset count (run, emptyRun)
  /-- The bytes pass the end: the part to the end, then the part from the start. -/
  | split {s : Slice U8} {pos at_ stop over : Usize} {head tail : Slice U8}
      (view : iR.as_ref r.storage = ok s)
      (nonzero : ¬ count = 0#usize)
      (advance : r.start + offset = ok pos)
      (wrap : ring.wrap pos (Slice.len s) = ok at_)
      (stopAt : at_ + count = ok stop)
      (past : ¬ stop ≤ Slice.len s)
      (toEnd : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8) s
        { start := at_ } = ok head)
      (wrapped : stop - Slice.len s = ok over)
      (fromStart : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) s
        { «end» := over } = ok tail) :
      RunAtRun iR r offset count (head, tail)

/-- The effect lemma of `Ring::run_at`. -/
theorem run_at_effect {B : Type} (iR : core.convert.AsRef B (Slice U8))
    (iM : core.convert.AsMut B (Slice U8)) (r : ring.Ring B) (offset count : Usize)
    (runs : Slice U8 × Slice U8) :
    ring.Ring.run_at iR iM r offset count = ok runs ↔ RunAtRun iR r offset count runs := by
  unfold ring.Ring.run_at
  constructor
  · intro h
    obtain ⟨s, view, h⟩ := Library.bind_eq_ok.mp h
    by_cases zero : count = 0#usize
    · simp only [ite_eq_left zero, lift, bind_ok] at h
      rw [← Library.ok_inj h]
      exact .empty view zero
    · simp only [ite_eq_right zero] at h
      obtain ⟨pos, advance, h⟩ := Library.bind_eq_ok.mp h
      obtain ⟨at_, wrap, h⟩ := Library.bind_eq_ok.mp h
      obtain ⟨stop, stopAt, h⟩ := Library.bind_eq_ok.mp h
      by_cases fits : stop ≤ Slice.len s
      · rw [ite_eq_left fits] at h
        obtain ⟨run, part, h⟩ := Library.bind_eq_ok.mp h
        simp only [lift, bind_ok] at h
        rw [← Library.ok_inj h]
        exact .whole view zero advance wrap stopAt fits part
      · rw [ite_eq_right fits] at h
        obtain ⟨head, toEnd, h⟩ := Library.bind_eq_ok.mp h
        obtain ⟨over, wrapped, h⟩ := Library.bind_eq_ok.mp h
        obtain ⟨tail, fromStart, h⟩ := Library.bind_eq_ok.mp h
        rw [← Library.ok_inj h]
        exact .split view zero advance wrap stopAt fits toEnd wrapped fromStart
  · intro run
    cases run with
    | empty view zero => simp only [view, ite_eq_left zero, lift, bind_ok]
    | whole view nonzero advance wrap stopAt fits part =>
      simp only [view, ite_eq_right nonzero, advance, wrap, stopAt, ite_eq_left fits, part, lift, bind_ok]
    | split view nonzero advance wrap stopAt past toEnd wrapped fromStart =>
      simp only [view, ite_eq_right nonzero, advance, wrap, stopAt, ite_eq_right past, toEnd, wrapped,
        fromStart, bind_ok]

end TcpEffect
