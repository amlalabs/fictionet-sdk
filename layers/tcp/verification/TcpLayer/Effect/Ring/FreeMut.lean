import FictionetLayerTcp
import Library
import TcpLayer.Effect.Ring.Wrap

/-! # `Ring::free_mut`, the one place proofs read it

`free_mut` lends the free room at the ring's end, up to the end of the
storage, as one run, with the ring to build when the caller hands the run
back. The room starts at the ring's end, wrapped (`FreeStart`), and stops
after the free bytes or at the end of the storage, whichever is first
(`FreeStop`).

`free_mut_effect` states a run as `FreeMutRun`. It is the only proof that
unfolds `ring.Ring.free_mut`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- Where the free room starts: zero in a ring with no storage, else the
ring's end, wrapped. -/
inductive FreeStart {B : Type} (r : ring.Ring B) (cap : Usize) : Usize → Prop
  | bare (zero : cap = 0#usize) : FreeStart r cap 0#usize
  | after {last at_ : Usize} (nonzero : ¬ cap = 0#usize) (held : r.start + r.len = ok last)
      (wrap : ring.wrap last cap = ok at_) : FreeStart r cap at_

/-- Where the lent room stops: after the free bytes, or at the end of the
storage when they pass it. -/
inductive FreeStop (cap at_ room toEnd : Usize) : Usize → Prop
  | inside {stop : Usize} (short : room < toEnd) (stopAt : at_ + room = ok stop) :
      FreeStop cap at_ room toEnd stop
  | atEnd (atLeast : ¬ room < toEnd) : FreeStop cap at_ room toEnd cap

/-- A run of `free_mut`. -/
inductive FreeMutRun {B : Type} (iR : core.convert.AsRef B (Slice U8))
    (iM : core.convert.AsMut B (Slice U8)) (r : ring.Ring B) :
    Slice U8 × (Slice U8 → ring.Ring B) → Prop
  | run {s : Slice U8} {at_ room toEnd stop : Usize} {whole : Slice U8} {back : Slice U8 → B}
      {lent : Slice U8} {back1 : Slice U8 → Slice U8}
      (view : iR.as_ref r.storage = ok s)
      (start : FreeStart r (Slice.len s) at_)
      (free : Slice.len s - r.len = ok room)
      (after : Slice.len s - at_ = ok toEnd)
      (stopAt : FreeStop (Slice.len s) at_ room toEnd stop)
      (borrow : iM.as_mut r.storage = ok (whole, back))
      (target : core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeUsizeSlice U8) whole { start := at_, «end» := stop }
        = ok (lent, back1)) :
      FreeMutRun iR iM r (lent, fun x => { r with storage := back (back1 x) })

/-- The effect lemma of `Ring::free_mut`. -/
theorem free_mut_effect {B : Type} (iR : core.convert.AsRef B (Slice U8))
    (iM : core.convert.AsMut B (Slice U8)) (r : ring.Ring B)
    (res : Slice U8 × (Slice U8 → ring.Ring B)) :
    ring.Ring.free_mut iR iM r = ok res ↔ FreeMutRun iR iM r res := by
  unfold ring.Ring.free_mut
  constructor
  · intro h
    obtain ⟨s, view, h⟩ := Library.bind_eq_ok.mp h
    obtain ⟨at_, hat, h⟩ := Library.bind_eq_ok.mp h
    have start : FreeStart r (Slice.len s) at_ := by
      by_cases zero : Slice.len s = 0#usize
      · rw [ite_eq_left zero] at hat
        rw [← Library.ok_inj hat]
        exact .bare zero
      · rw [ite_eq_right zero] at hat
        obtain ⟨last, held, wrap⟩ := Library.bind_eq_ok.mp hat
        exact .after zero held wrap
    obtain ⟨room, free, h⟩ := Library.bind_eq_ok.mp h
    obtain ⟨toEnd, after, h⟩ := Library.bind_eq_ok.mp h
    obtain ⟨stop, hstop, h⟩ := Library.bind_eq_ok.mp h
    have stopAt : FreeStop (Slice.len s) at_ room toEnd stop := by
      by_cases short : room < toEnd
      · rw [ite_eq_left short] at hstop
        exact .inside short hstop
      · rw [ite_eq_right short] at hstop
        rw [← Library.ok_inj hstop]
        exact .atEnd short
    obtain ⟨⟨whole, back⟩, borrow, h⟩ := Library.bind_eq_ok.mp h
    obtain ⟨⟨lent, back1⟩, target, h⟩ := Library.bind_eq_ok.mp h
    rw [← Library.ok_inj h]
    exact .run view start free after stopAt borrow target
  · intro run
    cases run with
    | @run s at_ room toEnd stop whole back lent back1 view start free after stopAt borrow target =>
      have hat : (if Slice.len s = 0#usize then ok 0#usize
          else (do let i ← r.start + r.len; ring.wrap i (Slice.len s)) : Result Usize) = ok at_ := by
        cases start with
        | bare zero => rw [ite_eq_left zero]
        | after nonzero held wrap => rw [ite_eq_right nonzero, held, bind_ok, wrap]
      have hstop : (if room < toEnd then at_ + room else ok (Slice.len s) : Result Usize)
          = ok stop := by
        cases stopAt with
        | inside short stopAt => rw [ite_eq_left short, stopAt]
        | atEnd atLeast => rw [ite_eq_right atLeast]
      simp only [uncurry_apply_pair, view, hat, free, after, hstop, borrow, target, bind_ok]

end TcpEffect
