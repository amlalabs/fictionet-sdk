import FictionetInterfaceDatagrams.Groups.four
import Library

/-! # `four`, the one place proofs read it

`four p at_` checks whether `at_ + 4` exceeds `Slice.len p`: if so it returns
four zero octets; otherwise it reads octets `at_`, `at_ + 1`, `at_ + 2`, and
`at_ + 3` into a 4-byte array.

`four_effect` states its run as `FourRun`. This is the only file that unfolds
`fictionet_interface_datagrams.four`. -/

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

/-- What a run of `four` answers. -/
inductive FourRun (p : Slice U8) (at_ : Usize) : Std.Array U8 4#usize → Prop
  /-- `at_ + 4` exceeds `Slice.len p`: returns `[0, 0, 0, 0]`. -/
  | short {end_ : Usize}
      (add4 : at_ + 4#usize = ok end_)
      (over : end_ > Slice.len p) :
      FourRun p at_ (Std.Array.repeat 4#usize 0#u8)
  /-- `at_ + 4 ≤ Slice.len p`: reads four bytes at `at_ .. at_ + 3`. -/
  | read {end_ : Usize} {b0 b1 b2 b3 : U8}
      (add4 : at_ + 4#usize = ok end_)
      (fits : ¬ end_ > Slice.len p)
      (bytes : FourBytes p at_ b0 b1 b2 b3) :
      FourRun p at_ (Std.Array.make 4#usize [b0, b1, b2, b3] (by simp))

theorem four_to_run {p : Slice U8} {at_ : Usize} {out : Std.Array U8 4#usize}
    (h : four p at_ = ok out) :
    FourRun p at_ out := by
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

theorem four_of_run {p : Slice U8} {at_ : Usize} {out : Std.Array U8 4#usize}
    (run : FourRun p at_ out) :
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
    four p at_ = ok out ↔ FourRun p at_ out :=
  ⟨four_to_run, four_of_run⟩

end DatagramsEffect
