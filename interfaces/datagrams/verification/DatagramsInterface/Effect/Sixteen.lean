import FictionetInterfaceDatagrams.Groups.sixteen_loop
import CoreProofs.Lemmas.Loop.Steps
import Library

/-! # `sixteen`, the one place proofs read it

`sixteen p at_` checks whether `at_ + 16` exceeds `Slice.len p`: if so it
returns sixteen zero octets; otherwise it copies 16 octets from `p[at_..]` via
`sixteen_loop`.

`sixteen_effect` states its run as `SixteenRun`, using `Loop.LoopFoldSteps` for
`sixteen_loop` and summing the call step with the loop's steps. This is the
only file that unfolds `fictionet_interface_datagrams.sixteen` or
`fictionet_interface_datagrams.sixteen_loop`. -/

open Aeneas Aeneas.Std Result
open fictionet_interface_datagrams

set_option autoImplicit false

namespace DatagramsEffect

/-- One iteration of `sixteen_loop`: reads octet `at_ + i` from `p` and writes
it into slot `i` of `a`. -/
inductive SixteenStep (p : Slice U8) (at_ : Usize) :
    Usize → Std.Array U8 16#usize → Std.Array U8 16#usize → Nat → Prop
  | copy {i i1 : Usize} {b : U8} {a a1 : Std.Array U8 16#usize}
      (off : at_ + i = ok i1)
      (byte : Slice.index_usize p i1 = ok b)
      (upd : Std.Array.update a i b = ok a1) :
      SixteenStep p at_ i a a1 0

/-- What a run of `sixteen` answers and the steps it takes. -/
inductive SixteenRun (p : Slice U8) (at_ : Usize) : Std.Array U8 16#usize → Nat → Prop
  /-- `at_ + 16` exceeds `Slice.len p`: returns sixteen zeros. -/
  | short {end_ : Usize}
      (add16 : at_ + 16#usize = ok end_)
      (over : end_ > Slice.len p) :
      SixteenRun p at_ (Std.Array.repeat 16#usize 0#u8) 1
  /-- `at_ + 16 ≤ Slice.len p`: copies 16 octets via `sixteen_loop`. -/
  | read {end_ : Usize} {out : Std.Array U8 16#usize} {w_loop : Nat}
      (add16 : at_ + 16#usize = ok end_)
      (fits : ¬ end_ > Slice.len p)
      (loop_run : Loop.LoopFoldSteps 16#usize (SixteenStep p at_) 0#usize
        (Std.Array.repeat 16#usize 0#u8) out w_loop) :
      SixteenRun p at_ out (1 + w_loop)

private theorem sixteen_step_det {p : Slice U8} {at_ i : Usize}
    {a a1 a2 : Std.Array U8 16#usize} {w1 w2 : Nat}
    (s1 : SixteenStep p at_ i a a1 w1) (s2 : SixteenStep p at_ i a a2 w2) :
    a1 = a2 ∧ w1 = w2 := by
  match s1, s2 with
  | .copy (off := hoff1) (byte := hb1) (upd := hu1),
    .copy (off := hoff2) (byte := hb2) (upd := hu2) =>
    cases Library.ok_inj (hoff1.symm.trans hoff2)
    cases Library.ok_inj (hb1.symm.trans hb2)
    cases Library.ok_inj (hu1.symm.trans hu2)
    exact ⟨rfl, rfl⟩

/-- Every run of `sixteen` produces the same 16-byte array and step count. -/
theorem SixteenRun.det {p : Slice U8} {at_ : Usize}
    {o1 o2 : Std.Array U8 16#usize} {s1 s2 : Nat}
    (r1 : SixteenRun p at_ o1 s1) (r2 : SixteenRun p at_ o2 s2) :
    o1 = o2 ∧ s1 = s2 := by
  match r1, r2 with
  | .short .., .short .. => exact ⟨rfl, rfl⟩
  | .short (add16 := ha1) (over := ho1), .read (add16 := ha2) (fits := hf2) .. =>
    cases Library.ok_inj (ha1.symm.trans ha2)
    exact absurd ho1 hf2
  | .read (add16 := ha1) (fits := hf1) .., .short (add16 := ha2) (over := ho2) =>
    cases Library.ok_inj (ha1.symm.trans ha2)
    exact absurd ho2 hf1
  | .read (loop_run := hl1) .., .read (loop_run := hl2) .. =>
    obtain ⟨rfl, rfl⟩ := Loop.LoopFoldSteps.det hl1 hl2
      (fun _ _ _ _ _ _ st1 st2 => sixteen_step_det st1 st2)
    exact ⟨rfl, rfl⟩

/-- Exact step count of `sixteen` from its inputs. -/
noncomputable def sixteenSteps (p : Slice U8) (at_ : Usize) : Nat :=
  open Classical in
  if h : ∃ out w, SixteenRun p at_ out w then
    h.choose_spec.choose
  else 0

private theorem sixteen_step_eval {p : Slice U8} {at_ i i1 : Usize}
    {acc a1 : Std.Array U8 16#usize} {w : Nat} {α : Type}
    {f : Std.Array U8 16#usize → Usize → Result α}
    (hi1 : i + 1#usize = ok i1)
    (st : SixteenStep p at_ i acc a1 w) :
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
      ∃ w, Loop.LoopFoldSteps 16#usize (SixteenStep p at_) i a r w :=
  Loop.loopFoldSteps_iff (sixteen_loop p at_) 16#usize (SixteenStep p at_)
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
        exact ⟨a1, ⟨0, .copy hoff hb ha1⟩, hrest⟩
      · intro hstep
        exact hstep.elim fun a1 h1 =>
          h1.1.elim fun _ st =>
            Eq.trans (sixteen_step_eval hi1 st) h1.2)

private theorem sixteen_loop_of_run {p : Slice U8} {at_ i : Usize}
    {a out : Std.Array U8 16#usize} {w : Nat}
    (run : Loop.LoopFoldSteps 16#usize (SixteenStep p at_) i a out w) :
    sixteen_loop p at_ a i = ok out :=
  (sixteen_loop_iff p at_ i a out).mpr ⟨w, run⟩

theorem sixteen_to_run {p : Slice U8} {at_ : Usize} {out : Std.Array U8 16#usize}
    (h : sixteen p at_ = ok out) :
    SixteenRun p at_ out (sixteenSteps p at_) := by
  have hrun : ∃ w, SixteenRun p at_ out w := by
    unfold sixteen at h
    obtain ⟨end_, hadd16, h1⟩ := Library.bind_ok_inv h
    by_cases hover : end_ > Slice.len p
    · simp only [hover, ↓reduceIte, Result.ok.injEq] at h1
      subst h1
      exact ⟨1, .short hadd16 hover⟩
    · simp only [hover, ↓reduceIte] at h1
      obtain ⟨w_loop, hloop⟩ := (sixteen_loop_iff p at_ 0#usize (Std.Array.repeat 16#usize 0#u8) out).mp h1
      exact ⟨1 + w_loop, .read hadd16 hover hloop⟩
  obtain ⟨w, run⟩ := hrun
  have hst : sixteenSteps p at_ = w := by
    unfold sixteenSteps
    have hex : ∃ o s, SixteenRun p at_ o s := ⟨out, w, run⟩
    simp only [hex, ↓reduceDIte]
    exact (SixteenRun.det hex.choose_spec.choose_spec run).2
  rwa [hst]

theorem sixteen_of_run {p : Slice U8} {at_ : Usize} {out : Std.Array U8 16#usize} {steps : Nat}
    (run : SixteenRun p at_ out steps) :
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
    sixteen p at_ = ok out ↔ SixteenRun p at_ out (sixteenSteps p at_) :=
  ⟨sixteen_to_run, sixteen_of_run⟩

end DatagramsEffect
