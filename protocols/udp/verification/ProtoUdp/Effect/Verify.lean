module

public import FictionetProtoUdp.Groups.datagram_verify
public import ProtoUdp.Effect.PseudoSum
public import CodecMeaning.Effect.Internet
public import CodecMeaning.Effect.InternetOfTotal
public import CodecMeaning.Effect.InternetValue
import Library
import all FictionetProtoUdp.Groups.datagram_verify

/-! # `datagram::verify`, the one place proofs read it

`datagram::verify` reads the two checksum octets from `octets`, returns `false`
when the field is zero, and otherwise combines `pseudo_sum` with the Internet
checksum of `octets` and checks whether the folded result is zero.

`verify_effect` states both outcomes as `VerifyRun`. This is the only file that
unfolds `datagram.verify`. -/

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_proto_udp

set_option autoImplicit false

namespace ProtoUdpEffect

/-- Reading the two checksum octets of a UDP datagram. -/
inductive VerifyField (octets : Slice U8) : U16 → Prop
  | mk {hi lo : U8}
      (hi_byte : Slice.index_usize octets 6#usize = ok hi)
      (lo_byte : Slice.index_usize octets 7#usize = ok lo) :
      VerifyField octets (core.num.U16.from_be_bytes (Std.Array.make 2#usize [hi, lo]))

/-- Computing and folding the pseudo-header and datagram checksum. -/
inductive VerifyBody (addresses : datagram.Addresses) (octets : Slice U8) : U16 → Prop
  | mk {pseudo sum : U64} {csum val : U16}
      (pseudo_run : PseudoSumRun addresses (Slice.len octets) pseudo)
      (internet_run : CodecEffect.InternetRun octets csum)
      (add_sum : pseudo + core.convert.num.FromU64U16.from (~~~ csum) = ok sum)
      (value_run : CodecEffect.InternetValueRun
        (fictionet_codec.checksum.Internet.mk (CodecEffect.foldTo16Value sum) none) val) :
      VerifyBody addresses octets val

/-- What a run of `datagram::verify` answers. -/
inductive VerifyRun (addresses : datagram.Addresses) (octets : Slice U8) : Bool → Prop
  | zero_field
      (field_run : VerifyField octets 0#u16) :
      VerifyRun addresses octets false
  | checked {field val : U16}
      (field_run : VerifyField octets field)
      (nonzero : field ≠ 0#u16)
      (body_run : VerifyBody addresses octets val) :
      VerifyRun addresses octets (decide (val = 0#u16))

theorem verify_to_run {addresses : datagram.Addresses} {octets : Slice U8} {out : Bool}
    (h : datagram.verify addresses octets = ok out) :
    VerifyRun addresses octets out := by
  unfold datagram.verify at h
  obtain ⟨hi, hhi, h1⟩ := Library.bind_ok_inv h
  obtain ⟨lo, hlo, h2⟩ := Library.bind_ok_inv h1
  simp only [lift, bind_ok] at h2
  by_cases hf0 : core.num.U16.from_be_bytes (Std.Array.make 2#usize [hi, lo]) = 0#u16
  · simp only [hf0, ↓reduceIte, Result.ok.injEq] at h2
    subst h2
    have hfield : VerifyField octets 0#u16 := hf0 ▸ .mk hhi hlo
    exact .zero_field hfield
  · simp only [hf0, ↓reduceIte] at h2
    obtain ⟨pseudo, hp, h3⟩ := Library.bind_ok_inv h2
    have hrp := pseudo_sum_to_run hp
    obtain ⟨csum, hc, h4⟩ := Library.bind_ok_inv h3
    have hrc := CodecEffect.internet_to_run hc
    obtain ⟨sum, hsum, h5⟩ := Library.bind_ok_inv h4
    rw [CodecEffect.internet_of_total_eq, bind_ok] at h5
    obtain ⟨val, hval, hret⟩ := Library.bind_ok_inv h5
    have hrv := CodecEffect.internet_value_to_run hval
    have hout := Result.ok.injEq.mp hret
    subst hout
    exact .checked (.mk hhi hlo) hf0 (.mk hrp hrc hsum hrv)

private theorem verify_field_eval {octets : Slice U8} {field : U16} {α : Type}
    {f : U16 → Result α} (h : VerifyField octets field) :
    (do
      let i ← Slice.index_usize octets 6#usize
      let i1 ← Slice.index_usize octets 7#usize
      let fld ← lift (core.num.U16.from_be_bytes (Std.Array.make 2#usize [i, i1]))
      f fld) = f field := by
  match h with
  | .mk (hi_byte := hhi) (lo_byte := hlo) =>
    rw [hhi, bind_ok, hlo, bind_ok]
    simp only [lift, bind_ok]

private theorem verify_body_eval {addresses : datagram.Addresses} {octets : Slice U8}
    {val : U16} (h : VerifyBody addresses octets val) :
    (do
      let i2 := Slice.len octets
      let i3 ← datagram.pseudo_sum addresses i2
      let i4 ← fictionet_codec.checksum.internet octets
      let i5 ← lift (~~~ i4)
      let i6 ← lift (core.convert.num.FromU64U16.from i5)
      let sum ← i3 + i6
      let i7 ← fictionet_codec.checksum.Internet.of_total sum
      let i8 ← fictionet_codec.checksum.Internet.value i7
      ok (decide (i8 = 0#u16))) = ok (decide (val = 0#u16)) := by
  match h with
  | .mk (pseudo_run := hrp) (internet_run := hrc) (add_sum := hsum) (value_run := hrv) =>
    dsimp only
    rw [pseudo_sum_of_run hrp, bind_ok, CodecEffect.internet_of_run hrc, bind_ok]
    simp only [lift, bind_ok]
    rw [hsum, bind_ok, CodecEffect.internet_of_total_eq, bind_ok,
      CodecEffect.internet_value_of_run hrv, bind_ok]

theorem verify_of_run {addresses : datagram.Addresses} {octets : Slice U8}
    {out : Bool} (run : VerifyRun addresses octets out) :
    datagram.verify addresses octets = ok out := by
  unfold datagram.verify
  match run with
  | .zero_field (field_run := hfield) =>
    refine Eq.trans (verify_field_eval hfield) ?_
    simp only [↓reduceIte]
  | .checked (field_run := hfield) (nonzero := hne) (body_run := hbody) =>
    refine Eq.trans (verify_field_eval hfield) ?_
    simp only [hne, ↓reduceIte]
    exact verify_body_eval hbody

/-- `datagram::verify` returns `out` if and only if a `VerifyRun` yields `out`. -/
theorem verify_effect (addresses : datagram.Addresses) (octets : Slice U8) (out : Bool) :
    datagram.verify addresses octets = ok out ↔
      VerifyRun addresses octets out :=
  ⟨verify_to_run, verify_of_run⟩

end ProtoUdpEffect
