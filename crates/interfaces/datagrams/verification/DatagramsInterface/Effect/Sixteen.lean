import FictionetInterfaceDatagrams.Groups.sixteen_loop
import CoreProofs.Lemmas.Loop.For
import Library

/-! # `sixteen`, the one place proofs read it

`sixteen p at_` checks whether `at_ + 16` exceeds `Slice.len p`: if so it
returns sixteen zero octets; otherwise it copies 16 octets from `p[at_..]` via
`sixteen_loop`.

`sixteen_effect` states its run as `SixteenRun`, using `Loop.LoopFold` for
`sixteen_loop`. This is the only file that unfolds `fictionet_interface_datagrams.sixteen` or
`fictionet_interface_datagrams.sixteen_loop`. -/

open Aeneas Aeneas.Std Result
open fictionet_interface_datagrams

set_option autoImplicit false

namespace DatagramsEffect

/-- One iteration of `sixteen_loop`: reads octet `at_ + i` from `p` and writes
it into slot `i` of `a`. -/
inductive SixteenStep (p : Slice U8) (at_ : Usize) :
    Usize → Std.Array U8 16#usize → Std.Array U8 16#usize → Prop
  | copy {i i1 : Usize} {b : U8} {a a1 : Std.Array U8 16#usize}
      (off : at_ + i = ok i1)
      (byte : Slice.index_usize p i1 = ok b)
      (upd : Std.Array.update a i b = ok a1) :
      SixteenStep p at_ i a a1

/-- What a run of `sixteen` answers. -/
inductive SixteenRun (p : Slice U8) (at_ : Usize) : Std.Array U8 16#usize → Prop
  /-- `at_ + 16` exceeds `Slice.len p`: returns sixteen zeros. -/
  | short {end_ : Usize}
      (add16 : at_ + 16#usize = ok end_)
      (over : end_ > Slice.len p) :
      SixteenRun p at_ (Std.Array.repeat 16#usize 0#u8)
  /-- `at_ + 16 ≤ Slice.len p`: copies 16 octets via `sixteen_loop`. -/
  | read {end_ : Usize} {out : Std.Array U8 16#usize}
      (add16 : at_ + 16#usize = ok end_)
      (fits : ¬ end_ > Slice.len p)
      (loop_run : Loop.LoopFold 16#usize (SixteenStep p at_) 0#usize
        (Std.Array.repeat 16#usize 0#u8) out) :
      SixteenRun p at_ out

private theorem sixteen_step_eval {p : Slice U8} {at_ i i1 : Usize}
    {acc a1 : Std.Array U8 16#usize} {α : Type}
    {f : Std.Array U8 16#usize → Usize → Result α}
    (hi1 : i + 1#usize = ok i1)
    (st : SixteenStep p at_ i acc a1) :
    (do
      let off ← at_ + i
      let b ← Slice.index_usize p off
      let a' ← Std.Array.update acc i b
      let i' ← i + 1#usize
      f a' i') = f a1 i1 := by
  match st with
  | .copy (off := hoff) (byte := hb) (upd := ha1) =>
    rw [hoff, bind_ok, hb, bind_ok, ha1, bind_ok, hi1, bind_ok]

private theorem sixteen_loop_iff (p : Slice U8) (at_ : Usize) :
    ∀ i a r, sixteen_loop p at_ a i = ok r ↔
      Loop.LoopFold 16#usize (SixteenStep p at_) i a r :=
  Loop.loopFold_iff (sixteen_loop p at_) 16#usize (SixteenStep p at_)
    (fun acc i r hge => by
      have hlt : ¬ i < 16#usize := by scalar_tac
      rw [sixteen_loop]
      simp only [hlt, ↓reduceIte, Result.ok.injEq]
      exact eq_comm)
    (fun acc i i1 r hlt hi1 => by
      have hlt' : i < 16#usize := by scalar_tac
      rw [sixteen_loop]
      simp only [hlt', ↓reduceIte]
      constructor
      · intro hr
        obtain ⟨off1, hoff, h1⟩ := Library.bind_ok_inv hr
        obtain ⟨b, hb, h2⟩ := Library.bind_ok_inv h1
        obtain ⟨a1, ha1, h3⟩ := Library.bind_ok_inv h2
        obtain ⟨i3, hi3, hrest⟩ := Library.bind_ok_inv h3
        cases Library.ok_inj (hi1.symm.trans hi3)
        exact ⟨a1, .copy hoff hb ha1, hrest⟩
      · intro hstep
        exact hstep.elim fun _ h1 => Eq.trans (sixteen_step_eval hi1 h1.1) h1.2)

private theorem sixteen_loop_of_run {p : Slice U8} {at_ i : Usize}
    {a out : Std.Array U8 16#usize}
    (run : Loop.LoopFold 16#usize (SixteenStep p at_) i a out) :
    sixteen_loop p at_ a i = ok out :=
  (sixteen_loop_iff p at_ i a out).mpr run

theorem sixteen_to_run {p : Slice U8} {at_ : Usize} {out : Std.Array U8 16#usize}
    (h : sixteen p at_ = ok out) :
    SixteenRun p at_ out := by
  unfold sixteen at h
  obtain ⟨end_, hadd16, h1⟩ := Library.bind_ok_inv h
  by_cases hover : end_ > Slice.len p
  · simp only [hover, ↓reduceIte, Result.ok.injEq] at h1
    subst h1
    exact .short hadd16 hover
  · simp only [hover, ↓reduceIte] at h1
    exact .read hadd16 hover ((sixteen_loop_iff p at_ 0#usize (Std.Array.repeat 16#usize 0#u8) out).mp h1)

theorem sixteen_of_run {p : Slice U8} {at_ : Usize} {out : Std.Array U8 16#usize}
    (run : SixteenRun p at_ out) :
    sixteen p at_ = ok out := by
  unfold sixteen
  match run with
  | .short (add16 := hadd16) (over := hover) =>
    rw [hadd16, bind_ok]
    simp only [hover, ↓reduceIte]
  | .read (add16 := hadd16) (fits := hfits) (loop_run := hloop) =>
    rw [hadd16, bind_ok]
    simp only [hfits, ↓reduceIte]
    exact sixteen_loop_of_run hloop

/-- `sixteen` returns `out` if and only if a `SixteenRun` yields `out`. -/
theorem sixteen_effect (p : Slice U8) (at_ : Usize) (out : Std.Array U8 16#usize) :
    sixteen p at_ = ok out ↔ SixteenRun p at_ out :=
  ⟨sixteen_to_run, sixteen_of_run⟩

end DatagramsEffect
