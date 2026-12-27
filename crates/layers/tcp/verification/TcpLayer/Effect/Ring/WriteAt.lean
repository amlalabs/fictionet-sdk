import FictionetLayerTcp
import Library
import TcpLayer.Lemmas.Data.Ring.UpTo
import TcpLayer.Effect.Ring.Wrap

/-! # `Ring::write_at`, the one place proofs read it

`write_at` writes `data` `offset` bytes past the ring's end, without
marking it held (`Ring::extend` does that later). The position is wrapped
(`ring::wrap`); the bytes up to the end of the storage go first
(`WriteAtRun.copy`), and the rest from the storage's start
(`WriteAtTail`). Empty `data` leaves the ring as it was.

`write_at_effect` states a run as `WriteAtRun`. It is the only proof that
unfolds `ring.Ring.write_at`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- The second copy of `write_at`: the rest of `data` at the storage's start,
when the first copy stopped at the end of the storage. -/
inductive WriteAtTail {B : Type} (iM : core.convert.AsMut B (Slice U8)) (data : Slice U8)
    (first : Usize) (put : Slice U8 → B) (copied : Slice U8) : B → Prop
  /-- The first copy wrote it all. -/
  | whole (done : ¬ first < Slice.len data) : WriteAtTail iM data first put copied (put copied)
  /-- The rest at the storage's start. -/
  | wrapped {view : Slice U8} {back : Slice U8 → B} {left : Usize} {into : Slice U8}
      {back1 : Slice U8 → Slice U8} {part rest : Slice U8}
      (more : first < Slice.len data)
      (storage : iM.as_mut (put copied) = ok (view, back))
      (remaining : Slice.len data - first = ok left)
      (target : core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeToUsizeSlice U8) view { «end» := left } = ok (into, back1))
      (source : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8)
        data { start := first } = ok part)
      (copy : core.slice.Slice.copy_from_slice core.marker.CopyU8 into part = ok rest) :
      WriteAtTail iM data first put copied (back (back1 rest))

/-- A run of `write_at`. -/
inductive WriteAtRun {B : Type} (iR : core.convert.AsRef B (Slice U8))
    (iM : core.convert.AsMut B (Slice U8)) (r : ring.Ring B) (offset : Usize) (data : Slice U8) :
    ring.Ring B → Prop
  /-- Nothing to write. -/
  | empty {s : Slice U8}
      (view : iR.as_ref r.storage = ok s)
      (zero : Slice.len data = 0#usize) :
      WriteAtRun iR iM r offset data r
  /-- The bytes up to the end of the storage, then the tail. -/
  | copy {s : Slice U8} {last pos at_ toEnd first stop : Usize} {whole : Slice U8}
      {back : Slice U8 → B} {into : Slice U8} {back1 : Slice U8 → Slice U8}
      {part copied : Slice U8} {storage : B}
      (view : iR.as_ref r.storage = ok s)
      (nonzero : ¬ Slice.len data = 0#usize)
      (held : r.start + r.len = ok last)
      (advance : last + offset = ok pos)
      (wrap : ring.wrap pos (Slice.len s) = ok at_)
      (after : Slice.len s - at_ = ok toEnd)
      (split : upTo (Slice.len data) toEnd = first)
      (borrow : iM.as_mut r.storage = ok (whole, back))
      (stopAt : at_ + first = ok stop)
      (target : core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeUsizeSlice U8) whole { start := at_, «end» := stop }
        = ok (into, back1))
      (source : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) data
        { «end» := first } = ok part)
      (copy : core.slice.Slice.copy_from_slice core.marker.CopyU8 into part = ok copied)
      (tail : WriteAtTail iM data first (fun x => back (back1 x)) copied storage) :
      WriteAtRun iR iM r offset data { r with storage := storage }

/-- The effect lemma of `Ring::write_at`. -/
theorem write_at_effect {B : Type} (iR : core.convert.AsRef B (Slice U8))
    (iM : core.convert.AsMut B (Slice U8)) (r : ring.Ring B) (offset : Usize) (data : Slice U8)
    (r' : ring.Ring B) :
    ring.Ring.write_at iR iM r offset data = ok r' ↔ WriteAtRun iR iM r offset data r' := by
  unfold ring.Ring.write_at
  constructor
  · intro h
    obtain ⟨s, view, h⟩ := Library.bind_eq_ok.mp h
    by_cases zero : Slice.len data = 0#usize
    · simp only [ite_eq_left zero] at h
      rw [← Library.ok_inj h]
      exact .empty view zero
    · simp only [ite_eq_right zero] at h
      obtain ⟨last, held, h⟩ := Library.bind_eq_ok.mp h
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
      by_cases more : first < Slice.len data
      · rw [ite_eq_left more] at h
        obtain ⟨⟨view1, back2⟩, storage1, h⟩ := Library.bind_eq_ok.mp h
        obtain ⟨left, remaining, h⟩ := Library.bind_eq_ok.mp h
        obtain ⟨⟨into1, back3⟩, target1, h⟩ := Library.bind_eq_ok.mp h
        obtain ⟨part1, source1, h⟩ := Library.bind_eq_ok.mp h
        obtain ⟨rest, copy1, h⟩ := Library.bind_eq_ok.mp h
        rw [← Library.ok_inj h]
        exact .copy view zero held advance wrap after split borrow stopAt target source copy
          (.wrapped more storage1 remaining target1 source1 copy1)
      · rw [ite_eq_right more] at h
        rw [← Library.ok_inj h]
        exact .copy view zero held advance wrap after split borrow stopAt target source copy
          (.whole more)
  · intro run
    cases run with
    | empty view zero => simp only [view, ite_eq_left zero, bind_ok]
    | copy view nonzero held advance wrap after split borrow stopAt target source copy tail =>
      cases tail with
      | whole done =>
        simp only [uncurry_apply_pair, view, ite_eq_right nonzero, held, advance, wrap, after, upTo_ok, split, borrow,
          stopAt, target, source, copy, bind_ok, ite_eq_right done]
      | wrapped more storage1 remaining target1 source1 copy1 =>
        simp only [uncurry_apply_pair, view, ite_eq_right nonzero, held, advance, wrap, after, upTo_ok, split, borrow,
          stopAt, target, source, copy, bind_ok, ite_eq_left more, storage1, remaining, target1,
          source1, copy1]

end TcpEffect
