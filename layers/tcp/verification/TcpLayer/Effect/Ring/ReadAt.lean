import FictionetLayerTcp
import Library
import TcpLayer.Lemmas.Data.Ring.UpTo
import TcpLayer.Effect.Ring.Wrap

/-! # `Ring::read_at`, the one place proofs read it

`read_at` copies the bytes held `offset` bytes past the ring's start into
`out`, as many as `out` holds. The position is wrapped (`ring::wrap`); the
bytes up to the end of the storage go first (`ReadAtRun.read`), and when
`out` wants more, the rest come from the storage's start (`ReadAtTail`). An
empty `out` is answered as it is.

`read_at_effect` states a run as `ReadAtRun`. It is the only proof that
unfolds `ring.Ring.read_at`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- The second copy of `read_at`: the rest of `out` from the storage's start,
when the first copy stopped at the end of the storage. -/
inductive ReadAtTail (s : Slice U8) (count first : Usize) (back : Slice U8 → Slice U8)
    (copied : Slice U8) : Slice U8 → Prop
  /-- The first copy filled `out`. -/
  | whole (done : ¬ first < count) : ReadAtTail s count first back copied (back copied)
  /-- The rest of `out` from the storage's start. -/
  | wrapped {into : Slice U8} {back1 : Slice U8 → Slice U8} {left : Usize} {part rest : Slice U8}
      (more : first < count)
      (target : core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeFromUsizeSlice U8) (back copied) { start := first }
        = ok (into, back1))
      (remaining : count - first = ok left)
      (source : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) s
        { «end» := left } = ok part)
      (copy : core.slice.Slice.copy_from_slice core.marker.CopyU8 into part = ok rest) :
      ReadAtTail s count first back copied (back1 rest)

/-- A run of `read_at`. -/
inductive ReadAtRun {B : Type} (iR : core.convert.AsRef B (Slice U8)) (r : ring.Ring B)
    (offset : Usize) (out : Slice U8) : Slice U8 → Prop
  /-- Nothing to read into. -/
  | empty {s : Slice U8}
      (view : iR.as_ref r.storage = ok s)
      (zero : Slice.len out = 0#usize) :
      ReadAtRun iR r offset out out
  /-- The bytes up to the end of the storage, then the tail. -/
  | read {s : Slice U8} {pos at_ room first stop : Usize} {into : Slice U8}
      {back : Slice U8 → Slice U8} {part copied out' : Slice U8}
      (view : iR.as_ref r.storage = ok s)
      (nonzero : ¬ Slice.len out = 0#usize)
      (advance : r.start + offset = ok pos)
      (wrap : ring.wrap pos (Slice.len s) = ok at_)
      (toEnd : Slice.len s - at_ = ok room)
      (take : upTo (Slice.len out) room = first)
      (target : core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeToUsizeSlice U8) out { «end» := first } = ok (into, back))
      (stopAt : at_ + first = ok stop)
      (source : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) s
        { start := at_, «end» := stop } = ok part)
      (copy : core.slice.Slice.copy_from_slice core.marker.CopyU8 into part = ok copied)
      (tail : ReadAtTail s (Slice.len out) first back copied out') :
      ReadAtRun iR r offset out out'

/-- The effect lemma of `Ring::read_at`. -/
theorem read_at_effect {B : Type} (iR : core.convert.AsRef B (Slice U8))
    (iM : core.convert.AsMut B (Slice U8)) (r : ring.Ring B) (offset : Usize) (out out' : Slice U8) :
    ring.Ring.read_at iR iM r offset out = ok out' ↔ ReadAtRun iR r offset out out' := by
  unfold ring.Ring.read_at
  constructor
  · intro h
    obtain ⟨s, view, h⟩ := Library.bind_eq_ok.mp h
    by_cases zero : Slice.len out = 0#usize
    · simp only [ite_eq_left zero] at h
      rw [← Library.ok_inj h]
      exact .empty view zero
    · simp only [ite_eq_right zero] at h
      obtain ⟨pos, advance, h⟩ := Library.bind_eq_ok.mp h
      obtain ⟨at_, wrap, h⟩ := Library.bind_eq_ok.mp h
      obtain ⟨room, toEnd, h⟩ := Library.bind_eq_ok.mp h
      obtain ⟨first, hfirst, h⟩ := Library.bind_eq_ok.mp h
      have take := upTo_of hfirst
      obtain ⟨⟨into, back⟩, target, h⟩ := Library.bind_eq_ok.mp h
      obtain ⟨stop, stopAt, h⟩ := Library.bind_eq_ok.mp h
      obtain ⟨part, source, h⟩ := Library.bind_eq_ok.mp h
      obtain ⟨copied, copy, h⟩ := Library.bind_eq_ok.mp h
      refine .read view zero advance wrap toEnd take target stopAt source copy ?_
      by_cases more : first < Slice.len out
      · rw [ite_eq_left more] at h
        obtain ⟨⟨into1, back1⟩, target1, h⟩ := Library.bind_eq_ok.mp h
        obtain ⟨left, remaining, h⟩ := Library.bind_eq_ok.mp h
        obtain ⟨part1, source1, h⟩ := Library.bind_eq_ok.mp h
        obtain ⟨rest, copy1, h⟩ := Library.bind_eq_ok.mp h
        rw [← Library.ok_inj h]
        exact .wrapped more target1 remaining source1 copy1
      · rw [ite_eq_right more] at h
        rw [← Library.ok_inj h]
        exact .whole more
  · intro run
    cases run with
    | empty view zero => simp only [view, ite_eq_left zero, bind_ok]
    | read view nonzero advance wrap toEnd take target stopAt source copy tail =>
      cases tail with
      | whole done =>
        simp only [uncurry_apply_pair, view, ite_eq_right nonzero, advance, wrap, toEnd, upTo_ok, take, target, stopAt,
          source, copy, bind_ok, ite_eq_right done]
      | wrapped more target1 remaining source1 copy1 =>
        simp only [uncurry_apply_pair, view, ite_eq_right nonzero, advance, wrap, toEnd, upTo_ok, take, target, stopAt,
          source, copy, bind_ok, ite_eq_left more, target1, remaining, source1, copy1]

end TcpEffect
