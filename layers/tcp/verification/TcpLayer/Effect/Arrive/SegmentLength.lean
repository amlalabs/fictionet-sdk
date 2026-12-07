import FictionetLayerTcp.Groups.arrive_has
import TcpLayer.Effect.Arrive.Has
import Library

/-! # `arrive::segment_length`, the one place proofs read it

`arrive::segment_length seg` computes `SEG.LEN`: the text byte count cast to
`u64`, plus `1` if SYN is set, plus `1` if FIN is set.

`segment_length_effect` states a run as `SegmentLengthRun`,
`SegmentLengthRun.val_eq` gives its value, and `segment_length_exists` proves a
run exists when `seg.text.val + 2 ≤ UScalar.max .U64`.
This is the only file that unfolds `arrive.segment_length`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- The SYN contribution to `SEG.LEN`: `1` when SYN is set, `0` otherwise. -/
def synLen (seg : arrive.Seg) : U64 :=
  if ((seg.flags &&& arrive.SYN) != 0#u8) then 1#u64 else 0#u64

/-- The FIN contribution to `SEG.LEN`: `1` when FIN is set, `0` otherwise. -/
def finLen (seg : arrive.Seg) : U64 :=
  if ((seg.flags &&& arrive.FIN) != 0#u8) then 1#u64 else 0#u64

/-- What a run of `arrive.segment_length` does: adds `synLen` then `finLen` to
`seg.text` cast to `u64`. -/
inductive SegmentLengthRun (seg : arrive.Seg) : U64 → Prop
  /-- Adds `synLen` then `finLen` to `seg.text` cast to `u64`. -/
  | run {mid out : U64}
      (add_syn : UScalar.cast .U64 seg.text + synLen seg = ok mid)
      (add_fin : mid + finLen seg = ok out) :
      SegmentLengthRun seg out

/-- Every run of `arrive.segment_length` produces the same value. -/
theorem SegmentLengthRun.det {seg : arrive.Seg} {r1 r2 : U64}
    (h1 : SegmentLengthRun seg r1) (h2 : SegmentLengthRun seg r2) : r1 = r2 := by
  match h1, h2 with
  | .run (add_syn := hs1) (add_fin := hf1), .run (add_syn := hs2) (add_fin := hf2) =>
    cases Library.ok_inj (hs1.symm.trans hs2)
    exact Library.ok_inj (hf1.symm.trans hf2)

private theorem flag_ite_eq (flags bit : U8) :
    (if ((flags &&& bit) != 0#u8) = true then ok 1#u64 else ok 0#u64) =
      ok (if ((flags &&& bit) != 0#u8) then 1#u64 else 0#u64) := by
  cases ((flags &&& bit) != 0#u8) <;> rfl

private theorem syn_ite_eq (seg : arrive.Seg) :
    (if ((seg.flags &&& arrive.SYN) != 0#u8) = true then ok 1#u64 else ok 0#u64) =
      ok (synLen seg) :=
  flag_ite_eq seg.flags arrive.SYN

private theorem fin_ite_eq (seg : arrive.Seg) :
    (if ((seg.flags &&& arrive.FIN) != 0#u8) = true then ok 1#u64 else ok 0#u64) =
      ok (finLen seg) :=
  flag_ite_eq seg.flags arrive.FIN

/-- `arrive.segment_length` succeeds with `out` iff `SegmentLengthRun` holds. -/
theorem segment_length_effect (seg : arrive.Seg) (out : U64) :
    arrive.segment_length seg = ok out ↔ SegmentLengthRun seg out := by
  constructor
  · intro h
    unfold arrive.segment_length at h
    rw [TcpLayerHas.has_eq, bind_ok, syn_ite_eq, bind_ok,
      TcpLayerHas.has_eq, bind_ok, fin_ite_eq, bind_ok] at h
    simp only [lift, bind_ok] at h
    obtain ⟨mid, hmid, hfin⟩ := Library.bind_ok_inv h
    exact .run hmid hfin
  · intro h
    unfold arrive.segment_length
    rw [TcpLayerHas.has_eq, bind_ok, syn_ite_eq, bind_ok,
      TcpLayerHas.has_eq, bind_ok, fin_ite_eq, bind_ok]
    match h with
    | .run (add_syn := hsyn) (add_fin := hfin) =>
      simp only [lift, bind_ok]
      rw [hsyn, bind_ok, hfin]

/-- `synLen` as a natural number (`1` or `0`). -/
theorem synLen_val (seg : arrive.Seg) :
    (synLen seg).val = if ((seg.flags &&& arrive.SYN) != 0#u8) then 1 else 0 := by
  unfold synLen
  cases ((seg.flags &&& arrive.SYN) != 0#u8) <;> rfl

/-- `finLen` as a natural number (`1` or `0`). -/
theorem finLen_val (seg : arrive.Seg) :
    (finLen seg).val = if ((seg.flags &&& arrive.FIN) != 0#u8) then 1 else 0 := by
  unfold finLen
  cases ((seg.flags &&& arrive.FIN) != 0#u8) <;> rfl

private theorem cast_usize_u64_val (x : Usize) : (UScalar.cast .U64 x).val = x.val := by
  rw [UScalar.cast_val_eq]
  simp only [UScalarTy.numBits]
  have hx := x.hBounds
  have hle : UScalarTy.Usize.numBits ≤ 64 := by
    simp only [UScalarTy.numBits]
    rcases System.Platform.numBits_eq with h | h <;> omega
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) hle))

/-- Value of a successful `arrive.segment_length` run. -/
theorem SegmentLengthRun.val_eq {seg : arrive.Seg} {out : U64} (h : SegmentLengthRun seg out) :
    out.val = seg.text.val +
      (if ((seg.flags &&& arrive.SYN) != 0#u8) then 1 else 0) +
      (if ((seg.flags &&& arrive.FIN) != 0#u8) then 1 else 0) := by
  match h with
  | .run (add_syn := hsyn) (add_fin := hfin) =>
    have h1 := Library.add_val hsyn
    have h2 := Library.add_val hfin
    rw [h2, h1, cast_usize_u64_val, synLen_val, finLen_val]

/-- Whenever `seg.text.val + 2 ≤ UScalar.max .U64`, `arrive.segment_length` succeeds with
`seg.text + syn + fin`. -/
theorem segment_length_exists (seg : arrive.Seg) (htext : seg.text.val + 2 ≤ UScalar.max .U64) :
    ∃ out : U64, arrive.segment_length seg = ok out ∧
      out.val = seg.text.val +
        (if ((seg.flags &&& arrive.SYN) != 0#u8) then 1 else 0) +
        (if ((seg.flags &&& arrive.FIN) != 0#u8) then 1 else 0) := by
  have hcast := cast_usize_u64_val seg.text
  have hsyn_le : (synLen seg).val ≤ 1 := by rw [synLen_val]; split <;> omega
  have hfin_le : (finLen seg).val ≤ 1 := by rw [finLen_val]; split <;> omega
  obtain ⟨mid, hmid, hmidv⟩ :=
    Library.add_ok (UScalar.cast .U64 seg.text) (synLen seg) (by omega)
  obtain ⟨out, hout, _⟩ :=
    Library.add_ok mid (finLen seg) (by omega)
  have hrun : SegmentLengthRun seg out := .run hmid hout
  exact ⟨out, (segment_length_effect seg out).mpr hrun, hrun.val_eq⟩

end TcpEffect
