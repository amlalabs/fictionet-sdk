import FictionetInterfaceDatagrams.Groups.four
import Library

/-! # `four`, the one place proofs read it

`four p at_` checks whether `at_ + 4` exceeds `Slice.len p`: if so it returns
four zero octets; otherwise it reads octets `at_`, `at_ + 1`, `at_ + 2`, and
`at_ + 3` into a 4-byte array.

`four_effect` states its run as `FourRun`, carrying the one step the call
takes. This is the only file that unfolds `fictionet_interface_datagrams.four`. -/

open Aeneas Aeneas.Std Result
open fictionet_interface_datagrams

set_option autoImplicit false

namespace DatagramsEffect

/-- Reading byte `b` at offset `at_ + off` of `p`. -/
inductive OffsetByte (p : Slice U8) (at_ off : Usize) : U8 → Prop
  | mk {idx : Usize} {b : U8}
      (add : at_ + off = ok idx)
      (byte : Slice.index_usize p idx = ok b) :
      OffsetByte p at_ off b

/-- Reading four consecutive octets from `p` starting at `at_`. -/
structure FourBytes (p : Slice U8) (at_ : Usize) (b0 b1 b2 b3 : U8) : Prop where
  /-- Octet at `at_`. -/
  at0 : Slice.index_usize p at_ = ok b0
  /-- Octet at `at_ + 1`. -/
  at1 : OffsetByte p at_ 1#usize b1
  /-- Octet at `at_ + 2`. -/
  at2 : OffsetByte p at_ 2#usize b2
  /-- Octet at `at_ + 3`. -/
  at3 : OffsetByte p at_ 3#usize b3

/-- What a run of `four` answers and the step it takes. -/
inductive FourRun (p : Slice U8) (at_ : Usize) : Std.Array U8 4#usize → Nat → Prop
  /-- `at_ + 4` exceeds `Slice.len p`: returns `[0, 0, 0, 0]`. -/
  | short {end_ : Usize}
      (add4 : at_ + 4#usize = ok end_)
      (over : end_ > Slice.len p) :
      FourRun p at_ (Std.Array.repeat 4#usize 0#u8) 1
  /-- `at_ + 4 ≤ Slice.len p`: reads four bytes at `at_ .. at_ + 3`. -/
  | read {end_ : Usize} {b0 b1 b2 b3 : U8}
      (add4 : at_ + 4#usize = ok end_)
      (fits : ¬ end_ > Slice.len p)
      (bytes : FourBytes p at_ b0 b1 b2 b3) :
      FourRun p at_ (Std.Array.make 4#usize [b0, b1, b2, b3] (by simp)) 1

private theorem offset_byte_det {p : Slice U8} {at_ off : Usize} {b1 b2 : U8}
    (r1 : OffsetByte p at_ off b1) (r2 : OffsetByte p at_ off b2) : b1 = b2 := by
  match r1, r2 with
  | .mk (add := ha1) (byte := hb1), .mk (add := ha2) (byte := hb2) =>
    cases Library.ok_inj (ha1.symm.trans ha2)
    exact Library.ok_inj (hb1.symm.trans hb2)

private theorem four_bytes_det {p : Slice U8} {at_ : Usize}
    {a0 a1 a2 a3 b0 b1 b2 b3 : U8}
    (r1 : FourBytes p at_ a0 a1 a2 a3) (r2 : FourBytes p at_ b0 b1 b2 b3) :
    a0 = b0 ∧ a1 = b1 ∧ a2 = b2 ∧ a3 = b3 :=
  ⟨Library.ok_inj (r1.at0.symm.trans r2.at0),
   offset_byte_det r1.at1 r2.at1,
   offset_byte_det r1.at2 r2.at2,
   offset_byte_det r1.at3 r2.at3⟩

/-- Every run of `four` produces the same 4-byte array and step count. -/
theorem FourRun.det {p : Slice U8} {at_ : Usize}
    {o1 o2 : Std.Array U8 4#usize} {s1 s2 : Nat}
    (r1 : FourRun p at_ o1 s1) (r2 : FourRun p at_ o2 s2) :
    o1 = o2 ∧ s1 = s2 := by
  match r1, r2 with
  | .short .., .short .. => exact ⟨rfl, rfl⟩
  | .short (add4 := ha1) (over := ho1), .read (add4 := ha2) (fits := hf2) .. =>
    cases Library.ok_inj (ha1.symm.trans ha2)
    exact absurd ho1 hf2
  | .read (add4 := ha1) (fits := hf1) .., .short (add4 := ha2) (over := ho2) =>
    cases Library.ok_inj (ha1.symm.trans ha2)
    exact absurd ho2 hf1
  | .read (bytes := hb1) .., .read (bytes := hb2) .. =>
    obtain ⟨rfl, rfl, rfl, rfl⟩ := four_bytes_det hb1 hb2
    exact ⟨rfl, rfl⟩

theorem four_to_run {p : Slice U8} {at_ : Usize} {out : Std.Array U8 4#usize}
    (h : four p at_ = ok out) :
    FourRun p at_ out 1 := by
  unfold four at h
  obtain ⟨end_, hadd4, h1⟩ := Library.bind_ok_inv h
  by_cases hover : end_ > Slice.len p
  · simp only [hover, ↓reduceIte, Result.ok.injEq] at h1
    subst h1
    exact .short hadd4 hover
  · simp only [hover, ↓reduceIte] at h1
    obtain ⟨b0, h0, h2⟩ := Library.bind_ok_inv h1
    obtain ⟨i1, ha1, h3⟩ := Library.bind_ok_inv h2
    obtain ⟨b1, h1', h4⟩ := Library.bind_ok_inv h3
    obtain ⟨i2, ha2, h5⟩ := Library.bind_ok_inv h4
    obtain ⟨b2, h2', h6⟩ := Library.bind_ok_inv h5
    obtain ⟨i3, ha3, h7⟩ := Library.bind_ok_inv h6
    obtain ⟨b3, h3', hret⟩ := Library.bind_ok_inv h7
    cases Library.ok_inj hret
    exact .read hadd4 hover
      { at0 := h0, at1 := .mk ha1 h1', at2 := .mk ha2 h2', at3 := .mk ha3 h3' }

theorem four_of_run {p : Slice U8} {at_ : Usize} {out : Std.Array U8 4#usize} {steps : Nat}
    (run : FourRun p at_ out steps) :
    four p at_ = ok out := by
  unfold four
  match run with
  | .short (add4 := hadd4) (over := hover) =>
    rw [hadd4, bind_ok]
    simp only [hover, ↓reduceIte]
  | .read (add4 := hadd4) (fits := hfits) (bytes := hb) =>
    rw [hadd4, bind_ok]
    simp only [hfits, ↓reduceIte]
    rw [hb.at0, bind_ok]
    match hb.at1, hb.at2, hb.at3 with
    | .mk (add := ha1) (byte := h1),
      .mk (add := ha2) (byte := h2),
      .mk (add := ha3) (byte := h3) =>
      rw [ha1, bind_ok, h1, bind_ok, ha2, bind_ok, h2, bind_ok, ha3, bind_ok, h3, bind_ok]

/-- `four` returns `out` if and only if a `FourRun` yields `out`. -/
theorem four_effect (p : Slice U8) (at_ : Usize) (out : Std.Array U8 4#usize) :
    four p at_ = ok out ↔ FourRun p at_ out 1 :=
  ⟨four_to_run, four_of_run⟩

end DatagramsEffect
