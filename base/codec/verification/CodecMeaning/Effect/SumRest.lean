module

public import FictionetCodec.Groups.checksum_le_pair
public import CodecMeaning.Effect.SpanAt
public import CodecMeaning.Effect.AddWords
public import CodecMeaning.Effect.SumTail
import Library

/-! # `checksum::sum_rest`, the one place proofs read it

`sum_rest` adds fewer than 64 remaining bytes starting at `at_` into `sum` by
trying 32-, 16-, and 8-byte blocks with `span_at` and `add_words`, then
finishing the final fewer than 8 bytes with `sum_tail`.

`sum_rest_effect` states its run as `SumRestRun`, summing the call step with
every block and `sum_tail`. This is the only file that unfolds
`checksum.sum_rest`. -/

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_codec

set_option autoImplicit false

namespace CodecEffect

/-- One optional `n`-byte (`k`-word) block step in `sum_rest`. -/
inductive SumRestBlock (bytes : Slice U8) (n k : Usize) (sum : U64) (at_ : Usize) :
    (U64 × Usize) → Nat → Prop
  | skip {ws : Nat}
      (slice : SpanAtRun bytes at_ n none ws) :
      SumRestBlock bytes n k sum at_ (sum, at_) ws
  | take {span : Slice U8} {sum1 : U64} {at1 : Usize} {ws ww : Nat}
      (slice : SpanAtRun bytes at_ n (some span) ws)
      (words : AddWordsRun sum span k sum1 ww)
      (advance : at_ + n = ok at1) :
      SumRestBlock bytes n k sum at_ (sum1, at1) (ws + ww)

/-- Every `SumRestBlock` produces the same updated pair and step count. -/
theorem SumRestBlock.det {bytes : Slice U8} {n k : Usize} {sum : U64} {at_ : Usize}
    {out1 out2 : U64 × Usize} {s1 s2 : Nat}
    (r1 : SumRestBlock bytes n k sum at_ out1 s1)
    (r2 : SumRestBlock bytes n k sum at_ out2 s2) :
    out1 = out2 ∧ s1 = s2 := by
  match r1, r2 with
  | .skip (slice := hs1), .skip (slice := hs2) =>
    obtain ⟨_, rfl⟩ := SpanAtRun.det hs1 hs2
    exact ⟨rfl, rfl⟩
  | .skip (slice := hs1), .take (slice := hs2) .. =>
    obtain ⟨hopt, _⟩ := SpanAtRun.det hs1 hs2
    cases hopt
  | .take (slice := hs1) .., .skip (slice := hs2) =>
    obtain ⟨hopt, _⟩ := SpanAtRun.det hs1 hs2
    cases hopt
  | .take (slice := hs1) (words := hw1) (advance := ha1),
    .take (slice := hs2) (words := hw2) (advance := ha2) =>
    obtain ⟨hopt, rfl⟩ := SpanAtRun.det hs1 hs2
    injection hopt with hsp
    subst hsp
    obtain ⟨rfl, rfl⟩ := AddWordsRun.det hw1 hw2
    rw [ha1, Result.ok.injEq] at ha2
    subst ha2
    exact ⟨rfl, rfl⟩

/-- What a run of `checksum::sum_rest` answers and the steps it takes. -/
inductive SumRestRun (bytes : Slice U8) (sum : U64) (at_ : Usize) : U64 → Nat → Prop
  | mk {sum1 sum2 sum3 out : U64} {at1 at2 at3 : Usize} {w32 w16 w8 wt : Nat}
      (block32 : SumRestBlock bytes 32#usize 4#usize sum at_ (sum1, at1) w32)
      (block16 : SumRestBlock bytes 16#usize 2#usize sum1 at1 (sum2, at2) w16)
      (block8 : SumRestBlock bytes 8#usize 1#usize sum2 at2 (sum3, at3) w8)
      (tail : SumTailRun bytes sum3 at3 out wt) :
      SumRestRun bytes sum at_ out (1 + w32 + w16 + w8 + wt)

/-- Every run of `checksum::sum_rest` produces the same value and step count. -/
theorem SumRestRun.det {bytes : Slice U8} {sum out1 out2 : U64} {at_ : Usize} {s1 s2 : Nat}
    (r1 : SumRestRun bytes sum at_ out1 s1) (r2 : SumRestRun bytes sum at_ out2 s2) :
    out1 = out2 ∧ s1 = s2 := by
  match r1, r2 with
  | .mk (block32 := h32a) (block16 := h16a) (block8 := h8a) (tail := hta),
    .mk (block32 := h32b) (block16 := h16b) (block8 := h8b) (tail := htb) =>
    obtain ⟨hp1, rfl⟩ := SumRestBlock.det h32a h32b
    injection hp1 with hs1 ha1
    subst hs1 ha1
    obtain ⟨hp2, rfl⟩ := SumRestBlock.det h16a h16b
    injection hp2 with hs2 ha2
    subst hs2 ha2
    obtain ⟨hp3, rfl⟩ := SumRestBlock.det h8a h8b
    injection hp3 with hs3 ha3
    subst hs3 ha3
    obtain ⟨rfl, rfl⟩ := SumTailRun.det hta htb
    exact ⟨rfl, rfl⟩

private theorem block_mp {bytes : Slice U8} {n k : Usize} {sum : U64} {at_ : Usize}
    {out : U64 × Usize}
    (h : (do
      let o ← checksum.span_at bytes at_ n
      match o with
      | none => ok (sum, at_)
      | some span => do
        let sum2 ← checksum.add_words sum span k
        let at2 ← at_ + n
        ok (sum2, at2)) = ok out) :
    ∃ steps, SumRestBlock bytes n k sum at_ out steps := by
  obtain ⟨opt, hsp, hrest⟩ := Library.bind_ok_inv h
  have hrsp := span_at_to_run hsp
  cases opt with
  | none =>
    have hout := Result.ok.injEq.mp hrest
    subst hout
    exact ⟨_, .skip hrsp⟩
  | some span =>
    obtain ⟨sum2, hw, h1⟩ := Library.bind_ok_inv hrest
    have hrw := add_words_to_run hw
    obtain ⟨at2, hadd, h2⟩ := Library.bind_ok_inv h1
    have hout := Result.ok.injEq.mp h2
    subst hout
    exact ⟨_, .take hrsp hrw hadd⟩

private theorem block_step_mpr {bytes : Slice U8} {n k : Usize} {sum sum1 : U64}
    {at_ at1 : Usize} {steps : Nat} {α : Type} {f : U64 → Usize → Result α}
    (h : SumRestBlock bytes n k sum at_ (sum1, at1) steps) :
    (do
      let o ← checksum.span_at bytes at_ n
      let (s, a) ← match o with
        | none => ok (sum, at_)
        | some span => do
          let sum2 ← checksum.add_words sum span k
          let at2 ← at_ + n
          ok (sum2, at2)
      f s a) = f sum1 at1 := by
  match h with
  | .skip (slice := hspan) =>
    rw [span_at_of_run hspan, bind_ok]
    dsimp only
    rw [bind_ok]
    simp only [uncurry_apply_pair]
  | .take (slice := hspan) (words := hwords) (advance := hadd) =>
    rw [span_at_of_run hspan, bind_ok]
    dsimp only
    rw [add_words_of_run hwords, bind_ok, hadd, bind_ok, bind_ok]
    simp only [uncurry_apply_pair]

/-- Exact step count of `checksum::sum_rest` from its inputs. -/
noncomputable def sumRestSteps (bytes : Slice U8) (sum : U64) (at_ : Usize) : Nat :=
  open Classical in
  if h : ∃ out w, SumRestRun bytes sum at_ out w then
    h.choose_spec.choose
  else 0

theorem sum_rest_to_run {bytes : Slice U8} {sum : U64} {at_ : Usize} {out : U64}
    (h : checksum.sum_rest bytes sum at_ = ok out) :
    SumRestRun bytes sum at_ out (sumRestSteps bytes sum at_) := by
  have hrun : ∃ w, SumRestRun bytes sum at_ out w := by
    unfold checksum.sum_rest at h
    obtain ⟨o1, hs1, h1⟩ := Library.bind_ok_inv h
    obtain ⟨⟨sum1, at1⟩, hb1, h2⟩ := Library.bind_ok_inv h1
    simp only [uncurry_apply_pair] at h2
    obtain ⟨w32, hr32⟩ := block_mp (by rw [hs1, bind_ok]; exact hb1)
    obtain ⟨o2, hs2, h3⟩ := Library.bind_ok_inv h2
    obtain ⟨⟨sum2, at2⟩, hb2, h4⟩ := Library.bind_ok_inv h3
    simp only [uncurry_apply_pair] at h4
    obtain ⟨w16, hr16⟩ := block_mp (by rw [hs2, bind_ok]; exact hb2)
    obtain ⟨o3, hs3, h5⟩ := Library.bind_ok_inv h4
    obtain ⟨⟨sum3, at3⟩, hb3, h6⟩ := Library.bind_ok_inv h5
    simp only [uncurry_apply_pair] at h6
    obtain ⟨w8, hr8⟩ := block_mp (by rw [hs3, bind_ok]; exact hb3)
    have hrt := sum_tail_to_run h6
    exact ⟨_, .mk hr32 hr16 hr8 hrt⟩
  obtain ⟨w, run⟩ := hrun
  have hst : sumRestSteps bytes sum at_ = w := by
    unfold sumRestSteps
    have hex : ∃ o s, SumRestRun bytes sum at_ o s := ⟨out, w, run⟩
    simp only [hex, ↓reduceDIte]
    exact (SumRestRun.det hex.choose_spec.choose_spec run).2
  rwa [hst]

theorem sum_rest_of_run {bytes : Slice U8} {sum : U64} {at_ : Usize} {out : U64} {steps : Nat}
    (run : SumRestRun bytes sum at_ out steps) : checksum.sum_rest bytes sum at_ = ok out := by
  unfold checksum.sum_rest
  match run with
  | .mk (block32 := h32) (block16 := h16) (block8 := h8) (tail := htail) =>
    exact Eq.trans (block_step_mpr h32)
      (Eq.trans (block_step_mpr h16)
        (Eq.trans (block_step_mpr h8) (sum_tail_of_run htail)))

/-- `checksum::sum_rest` returns `out` if and only if a `SumRestRun` yields `out`. -/
theorem sum_rest_effect (bytes : Slice U8) (sum : U64) (at_ : Usize) (out : U64) :
    checksum.sum_rest bytes sum at_ = ok out ↔
      SumRestRun bytes sum at_ out (sumRestSteps bytes sum at_) :=
  ⟨sum_rest_to_run, sum_rest_of_run⟩

end CodecEffect
