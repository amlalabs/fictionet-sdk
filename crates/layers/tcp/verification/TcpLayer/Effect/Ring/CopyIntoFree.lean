import FictionetLayerTcp
import Library
import TcpLayer.Lemmas.Data.Ring.UpTo
import TcpLayer.Effect.Ring.Wrap

/-! # `Ring::copy_into_free`, the one place proofs read it

`copy_into_free` copies `data` into the free room at the ring's end,
without marking it held, and folds every byte it copies into the checksum
`sum` (`Internet::copy`). The position is wrapped (`ring::wrap`); the bytes
up to the end of the storage go first (`CopyIntoFreeRun.copy`), and the
rest from the storage's start (`CopyIntoFreeTail`). With no storage or no
data, the ring and the sum are kept.

`copy_into_free_effect` states a run as `CopyIntoFreeRun`. It is the only
proof that unfolds `ring.Ring.copy_into_free`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- The second copy of `copy_into_free`: the rest of `data` at the storage's
start, when the first copy stopped at the end of the storage. -/
inductive CopyIntoFreeTail {B : Type} (iM : core.convert.AsMut B (Slice U8)) (data : Slice U8)
    (first : Usize) (put : Slice U8 → B) (copied : Slice U8)
    (sum : fictionet_codec.checksum.Internet) : B × fictionet_codec.checksum.Internet → Prop
  /-- The first copy took it all. -/
  | whole (done : ¬ first < Slice.len data) :
      CopyIntoFreeTail iM data first put copied sum (put copied, sum)
  /-- The rest at the storage's start. -/
  | wrapped {part : Slice U8} {view : Slice U8} {back : Slice U8 → B} {left : Usize}
      {into : Slice U8} {back1 : Slice U8 → Slice U8} {n : Usize}
      {sum' : fictionet_codec.checksum.Internet} {rest : Slice U8}
      (more : first < Slice.len data)
      (source : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) data
        { start := first, «end» := Slice.len data } = ok part)
      (storage : iM.as_mut (put copied) = ok (view, back))
      (remaining : Slice.len data - first = ok left)
      (target : core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeToUsizeSlice U8) view { «end» := left } = ok (into, back1))
      (copy : fictionet_codec.checksum.Internet.copy sum part into = ok (n, sum', rest)) :
      CopyIntoFreeTail iM data first put copied sum (back (back1 rest), sum')

/-- A run of `copy_into_free`. -/
inductive CopyIntoFreeRun {B : Type} (iR : core.convert.AsRef B (Slice U8))
    (iM : core.convert.AsMut B (Slice U8)) (r : ring.Ring B)
    (sum : fictionet_codec.checksum.Internet) (data : Slice U8) :
    ring.Ring B × fictionet_codec.checksum.Internet → Prop
  /-- No storage or no data: kept. -/
  | empty {s : Slice U8}
      (view : iR.as_ref r.storage = ok s)
      (zero : ((Slice.len s = 0#usize) || (Slice.len data = 0#usize)) = true) :
      CopyIntoFreeRun iR iM r sum data (r, sum)
  /-- The bytes up to the end of the storage, then the tail. -/
  | copy {s : Slice U8} {pos at_ toEnd first stop : Usize} {part whole : Slice U8}
      {back : Slice U8 → B} {into : Slice U8} {back1 : Slice U8 → Slice U8} {n : Usize}
      {sum1 : fictionet_codec.checksum.Internet} {copied : Slice U8}
      {done : B × fictionet_codec.checksum.Internet}
      (view : iR.as_ref r.storage = ok s)
      (nonzero : ((Slice.len s = 0#usize) || (Slice.len data = 0#usize)) = false)
      (advance : r.start + r.len = ok pos)
      (wrap : ring.wrap pos (Slice.len s) = ok at_)
      (after : Slice.len s - at_ = ok toEnd)
      (split : upTo (Slice.len data) toEnd = first)
      (source : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) data
        { «end» := first } = ok part)
      (borrow : iM.as_mut r.storage = ok (whole, back))
      (stopAt : at_ + first = ok stop)
      (target : core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeUsizeSlice U8) whole { start := at_, «end» := stop }
        = ok (into, back1))
      (copy : fictionet_codec.checksum.Internet.copy sum part into = ok (n, sum1, copied))
      (tail : CopyIntoFreeTail iM data first (fun x => back (back1 x)) copied sum1 done) :
      CopyIntoFreeRun iR iM r sum data ({ r with storage := done.1 }, done.2)

/-- The effect lemma of `Ring::copy_into_free`. -/
theorem copy_into_free_effect {B : Type} (iR : core.convert.AsRef B (Slice U8))
    (iM : core.convert.AsMut B (Slice U8)) (r : ring.Ring B)
    (sum : fictionet_codec.checksum.Internet) (data : Slice U8)
    (res : ring.Ring B × fictionet_codec.checksum.Internet) :
    ring.Ring.copy_into_free iR iM r sum data = ok res ↔ CopyIntoFreeRun iR iM r sum data res := by
  unfold ring.Ring.copy_into_free
  constructor
  · intro h
    obtain ⟨s, view, h⟩ := Library.bind_eq_ok.mp h
    cases hz : ((Slice.len s = 0#usize) || (Slice.len data = 0#usize))
    · simp only [hz, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨pos, advance, h⟩ := Library.bind_eq_ok.mp h
      obtain ⟨at_, wrap, h⟩ := Library.bind_eq_ok.mp h
      obtain ⟨toEnd, after, h⟩ := Library.bind_eq_ok.mp h
      obtain ⟨first, hfirst, h⟩ := Library.bind_eq_ok.mp h
      have split := upTo_of hfirst
      obtain ⟨part, source, h⟩ := Library.bind_eq_ok.mp h
      obtain ⟨⟨whole, back⟩, borrow, h⟩ := Library.bind_eq_ok.mp h
      obtain ⟨stop, stopAt, h⟩ := Library.bind_eq_ok.mp h
      obtain ⟨⟨into, back1⟩, target, h⟩ := Library.bind_eq_ok.mp h
      obtain ⟨⟨n, sum1, copied⟩, copy, h⟩ := Library.bind_eq_ok.mp h
      simp only [uncurry_apply_pair] at h
      by_cases more : first < Slice.len data
      · rw [ite_eq_left more] at h
        obtain ⟨part1, source1, h⟩ := Library.bind_eq_ok.mp h
        obtain ⟨⟨view1, back2⟩, storage1, h⟩ := Library.bind_eq_ok.mp h
        obtain ⟨left, remaining, h⟩ := Library.bind_eq_ok.mp h
        obtain ⟨⟨into1, back3⟩, target1, h⟩ := Library.bind_eq_ok.mp h
        obtain ⟨⟨n1, sum2, rest⟩, copy1, h⟩ := Library.bind_eq_ok.mp h
        rw [← Library.ok_inj h]
        exact .copy (done := (_, _)) view hz advance wrap after split source borrow stopAt target copy
          (.wrapped more source1 storage1 remaining target1 copy1)
      · rw [ite_eq_right more] at h
        rw [← Library.ok_inj h]
        exact .copy (done := (_, _)) view hz advance wrap after split source borrow stopAt target copy
          (.whole more)
    · simp only [ite_eq_left hz] at h
      rw [← Library.ok_inj h]
      exact .empty view hz
  · intro run
    cases run with
    | empty view zero => simp only [view, ite_eq_left zero, bind_ok]
    | copy view nonzero advance wrap after split source borrow stopAt target copy tail =>
      cases tail with
      | whole done =>
        simp only [uncurry_apply_pair, view, nonzero, Bool.false_eq_true, ↓reduceIte, advance, wrap, after, upTo_ok,
          split, source, borrow, stopAt, target, copy, bind_ok, ite_eq_right done]
      | wrapped more source1 storage1 remaining target1 copy1 =>
        simp only [uncurry_apply_pair, view, nonzero, Bool.false_eq_true, ↓reduceIte, advance, wrap, after, upTo_ok,
          split, source, borrow, stopAt, target, copy, bind_ok, ite_eq_left more, source1, storage1,
          remaining, target1, copy1]

end TcpEffect
