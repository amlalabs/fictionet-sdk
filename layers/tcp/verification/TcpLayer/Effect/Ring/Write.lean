import FictionetLayerTcp
import Library
import TcpLayer.Lemmas.Data.Ring.UpTo
import TcpLayer.Effect.Ring.Wrap

/-! # `Ring::write`, the one place proofs read it

`write` appends the bytes of `data` that fit in the room left and answers
how many it took. They go at the ring's end, wrapped (`ring::wrap`): first
up to the end of the storage (`WriteRun.copy`), then, when more are left,
from the storage's start (`WriteTail`). The ring then holds them. A ring
with no storage takes nothing.

`write_effect` states a run as `WriteRun`. It is the only proof that
unfolds `ring.Ring.write`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- The second copy of `write`: the rest of the bytes at the storage's start,
when the first copy stopped at the end of the storage. `count` bytes are
taken, `first` of them went in the first copy. -/
inductive WriteTail {B : Type} (iM : core.convert.AsMut B (Slice U8)) (data : Slice U8)
    (count first : Usize) (put : Slice U8 → B) (copied : Slice U8) : B → Prop
  /-- The first copy took them all. -/
  | whole (done : ¬ first < count) : WriteTail iM data count first put copied (put copied)
  /-- The rest at the storage's start. -/
  | wrapped {view : Slice U8} {back : Slice U8 → B} {left : Usize} {into : Slice U8}
      {back1 : Slice U8 → Slice U8} {part rest : Slice U8}
      (more : first < count)
      (storage : iM.as_mut (put copied) = ok (view, back))
      (remaining : count - first = ok left)
      (target : core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeToUsizeSlice U8) view { «end» := left } = ok (into, back1))
      (source : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) data
        { start := first, «end» := count } = ok part)
      (copy : core.slice.Slice.copy_from_slice core.marker.CopyU8 into part = ok rest) :
      WriteTail iM data count first put copied (back (back1 rest))

/-- A run of `write`. -/
inductive WriteRun {B : Type} (iR : core.convert.AsRef B (Slice U8))
    (iM : core.convert.AsMut B (Slice U8)) (r : ring.Ring B) (data : Slice U8) :
    Usize × ring.Ring B → Prop
  /-- No storage: nothing taken. -/
  | empty {s : Slice U8}
      (view : iR.as_ref r.storage = ok s)
      (zero : Slice.len s = 0#usize) :
      WriteRun iR iM r data (0#usize, r)
  /-- The bytes that fit, up to the end of the storage, then the tail. -/
  | copy {s : Slice U8} {room count pos at_ toEnd first stop len : Usize} {whole : Slice U8}
      {back : Slice U8 → B} {into : Slice U8} {back1 : Slice U8 → Slice U8}
      {part copied : Slice U8} {storage : B}
      (view : iR.as_ref r.storage = ok s)
      (nonzero : ¬ Slice.len s = 0#usize)
      (free : Slice.len s - r.len = ok room)
      (take : upTo (Slice.len data) room = count)
      (advance : r.start + r.len = ok pos)
      (wrap : ring.wrap pos (Slice.len s) = ok at_)
      (after : Slice.len s - at_ = ok toEnd)
      (split : upTo count toEnd = first)
      (borrow : iM.as_mut r.storage = ok (whole, back))
      (stopAt : at_ + first = ok stop)
      (target : core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeUsizeSlice U8) whole { start := at_, «end» := stop }
        = ok (into, back1))
      (source : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) data
        { «end» := first } = ok part)
      (copy : core.slice.Slice.copy_from_slice core.marker.CopyU8 into part = ok copied)
      (tail : WriteTail iM data count first (fun x => back (back1 x)) copied storage)
      (grow : r.len + count = ok len) :
      WriteRun iR iM r data (count, { r with storage := storage, len := len })

/-- The effect lemma of `Ring::write`. -/
theorem write_effect {B : Type} (iR : core.convert.AsRef B (Slice U8))
    (iM : core.convert.AsMut B (Slice U8)) (r : ring.Ring B) (data : Slice U8)
    (res : Usize × ring.Ring B) :
    ring.Ring.write iR iM r data = ok res ↔ WriteRun iR iM r data res := by
  unfold ring.Ring.write
  constructor
  · intro h
    obtain ⟨s, view, h⟩ := Library.bind_eq_ok.mp h
    by_cases zero : Slice.len s = 0#usize
    · simp only [ite_eq_left zero] at h
      rw [← Library.ok_inj h]
      exact .empty view zero
    · simp only [ite_eq_right zero] at h
      obtain ⟨room, free, h⟩ := Library.bind_eq_ok.mp h
      obtain ⟨count, hcount, h⟩ := Library.bind_eq_ok.mp h
      have take := upTo_of hcount
      obtain ⟨pos, advance, h⟩ := Library.bind_eq_ok.mp h
      obtain ⟨at_, wrap, h⟩ := Library.bind_eq_ok.mp h
      obtain ⟨toEnd, after, h⟩ := Library.bind_eq_ok.mp h
      obtain ⟨first, hfirst, h⟩ := Library.bind_eq_ok.mp h
      have split := upTo_of hfirst
      obtain ⟨⟨whole, back⟩, borrow, h⟩ := Library.bind_eq_ok.mp h
      obtain ⟨stop, stopAt, h⟩ := Library.bind_eq_ok.mp h
      obtain ⟨⟨into, back1⟩, target, h⟩ := Library.bind_eq_ok.mp h
      obtain ⟨part, source, h⟩ := Library.bind_eq_ok.mp h
      obtain ⟨copied, copy, h⟩ := Library.bind_eq_ok.mp h
      obtain ⟨storage, hstorage, h⟩ := Library.bind_eq_ok.mp h
      obtain ⟨len, grow, h⟩ := Library.bind_eq_ok.mp h
      rw [← Library.ok_inj h]
      refine .copy view zero free take advance wrap after split borrow stopAt target source copy ?_ grow
      by_cases more : first < count
      · rw [ite_eq_left more] at hstorage
        obtain ⟨⟨view1, back2⟩, storage1, h⟩ := Library.bind_eq_ok.mp hstorage
        obtain ⟨left, remaining, h⟩ := Library.bind_eq_ok.mp h
        obtain ⟨⟨into1, back3⟩, target1, h⟩ := Library.bind_eq_ok.mp h
        obtain ⟨part1, source1, h⟩ := Library.bind_eq_ok.mp h
        obtain ⟨rest, copy1, h⟩ := Library.bind_eq_ok.mp h
        rw [← Library.ok_inj h]
        exact .wrapped more storage1 remaining target1 source1 copy1
      · rw [ite_eq_right more] at hstorage
        rw [← Library.ok_inj hstorage]
        exact .whole more
  · intro run
    cases run with
    | empty view zero => simp only [view, ite_eq_left zero, bind_ok]
    | copy view nonzero free take advance wrap after split borrow stopAt target source copy tail
        grow =>
      cases tail with
      | whole done =>
        simp only [uncurry_apply_pair, view, ite_eq_right nonzero, free, upTo_ok, take, advance, wrap, after, split, borrow,
          stopAt, target, source, copy, bind_ok, ite_eq_right done, grow]
      | wrapped more storage1 remaining target1 source1 copy1 =>
        simp only [uncurry_apply_pair, view, ite_eq_right nonzero, free, upTo_ok, take, advance, wrap, after, split, borrow,
          stopAt, target, source, copy, bind_ok, ite_eq_left more, storage1, remaining, target1,
          source1, copy1, grow]

end TcpEffect
