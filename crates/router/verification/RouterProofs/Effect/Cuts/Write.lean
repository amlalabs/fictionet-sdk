import FictionetRouter.Groups.cuts_write
import CodecMeaning.Checksum.Internet
import RouterProofs.Effect.Cuts.BlankOptions
import RouterProofs.Effect.Cuts.Seal
import Library

/-! # Effect of `cuts::write`

`cuts::write` writes a packet piece into `out`, blanking non-copied IPv4
options on later fragments, updating total length and fragment offset/flags,
and sealing the IPv4 header checksum. Under valid slice bounds it returns
without error and preserves `out.length`. -/

open Aeneas Aeneas.Std Result
open fictionet_router

set_option autoImplicit false

namespace RouterProofs.Cuts

/-- Slice and fragment preconditions for `cuts::write`. -/
structure WritePre (bound : Nat) (octets : Slice U8) (piece : cuts.Piece) (out : Slice U8) : Prop where
  out_len : out.length = piece.header.val + piece.data.val
  hdr_le_octets : piece.header.val ≤ octets.length
  hdr_le_start : piece.header.val ≤ piece.start.val
  data_in_octets : piece.start.val + piece.data.val ≤ octets.length
  frag_hdr_ge : (piece.start.val > piece.header.val ∨ piece.more = true) → 20 ≤ piece.header.val
  frag_hdr_bound : (piece.start.val > piece.header.val ∨ piece.more = true) → piece.header.val ≤ bound
  frag_octets_ge : (piece.start.val > piece.header.val ∨ piece.more = true) → 8 ≤ octets.length
  frag_sent_bound : (piece.start.val > piece.header.val ∨ piece.more = true) →
    piece.start.val - piece.header.val ≤ 262144

theorem write_spec {bound : Nat} (hend : EndOfProgress bound)
    (octets : Slice U8) (piece : cuts.Piece) (out : Slice U8)
    (hpre : WritePre bound octets piece out) :
    cuts.write octets piece out ⦃ res => res.length = out.length ⦄ := by
  unfold cuts.write
  have hout_len := hpre.out_len
  have hhdr_le_octets := hpre.hdr_le_octets
  have hhdr_le_start := hpre.hdr_le_start
  have hdata_in := hpre.data_in_octets
  have hhdr_le_out : piece.header.val ≤ out.length := by omega
  step as ⟨s, back, hs, hslen, hback⟩
  step as ⟨s1, hs1, hs1len⟩
  step as ⟨s2, hs2⟩
  have hout1 : (back s2).length = out.length := by
    simp [Slice.length, hback s2]
  step as ⟨s3, back1, hs3, hs3len, hback1⟩
  step as ⟨iend, hiend⟩
  step as ⟨s4, hs4, hs4len⟩
  have hs34 : s3.length = s4.length := by omega
  step with core.slice.Slice.copy_from_slice.step_spec _ s3 s4 hs34 as ⟨s5, hs5⟩
  have hout2 : (back1 s5).length = out.length := by
    rw [← hout1]
    simp [Slice.length, hback1 s5]
  step as ⟨sent, hsent⟩
  by_cases hwhole : (sent = 0#usize) && (¬ piece.more)
  · simp only [hwhole, ↓reduceIte, WP.spec_ok]
    exact hout2
  · simp only [hwhole, Bool.false_eq_true, ↓reduceIte]
    have hfrag : piece.start.val > piece.header.val ∨ piece.more = true := by
      cases hm : piece.more with
      | true => exact Or.inr rfl
      | false =>
        have hne : sent ≠ 0#usize := by
          intro h0; simp [h0, hm] at hwhole
        have hpos : sent.val ≠ 0 := fun hz => hne (UScalar.eq_of_val_eq hz)
        exact Or.inl (by omega)
    have h20 := hpre.frag_hdr_ge hfrag
    have hbd := hpre.frag_hdr_bound hfrag
    have ho8 := hpre.frag_octets_ge hfrag
    have hsbd := hpre.frag_sent_bound hfrag
    step as ⟨hdr, back2, hhdr, hhdr_len, hback2⟩
    have hhdr1_spec : (if sent > 0#usize then cuts.blank_options hdr else ok hdr) ⦃ h1 =>
        h1.length = piece.header.val ⦄ := by
      split
      · apply WP.spec_mono (blank_options_spec hend hdr (by omega))
        intro h1 hh1; omega
      · rw [WP.spec_ok]; exact hhdr_len
    step with hhdr1_spec as ⟨hdr1, hhdr1_len⟩
    have hi1_max : piece.header.val + piece.data.val ≤ Usize.max := by
      have := out.property; scalar_tac
    step as ⟨i1, hi1⟩
    simp only [lift, bind_ok]
    step as ⟨i2, hi2⟩
    step as ⟨i4, hi4⟩
    step with Usize.div_spec (x := sent) (y := 8#usize) (by decide) as ⟨i6, hi6⟩
    set i3 := i2 &&& 127#u8
    set i5 := core.num.U16.from_be_bytes (Array.make 2#usize [i3, i4])
    set i7 := UScalar.cast .U16 i6
    have hi3_lt : i3.val < 128 := by
      have h1 : i3.val = i2.val &&& 127 := by
        rw [show i3 = i2 &&& 127#u8 from rfl, UScalar.val_and]; rfl
      rw [h1, Nat.and_two_pow_sub_one_eq_mod i2.val 7]
      exact Nat.mod_lt _ (by decide)
    have hi5_le : i5.val ≤ 32767 := by
      have hbe : i5.val = i3.val * 256 + i4.val := by
        change (core.num.U16.from_be_bytes (Array.make 2#usize [i3, i4])).val = _
        rw [CodecMeaning.u16_from_be_bytes]
        simp [Array.make, Wire.beNat]
      have hi4_lt : i4.val < 256 := i4.hBounds
      omega
    have hi7_le : i7.val ≤ 32768 := by
      have h1 : i6.val ≤ 32768 := by omega
      rw [show i7 = UScalar.cast .U16 i6 from rfl, UScalar.cast_val_eq]
      simp only [UScalarTy.numBits]
      omega
    step as ⟨place, hplace⟩
    have hplace1_spec : (if piece.more then ok (place ||| cuts.MORE) else ok place) ⦃ _ => True ⦄ := by
      split <;> rw [WP.spec_ok] <;> trivial
    step with hplace1_spec as ⟨place1⟩
    step as ⟨s6, back3, hs6, hs6len, hback3⟩
    step with core.slice.Slice.copy_from_slice.step_spec _ s6
      (Array.to_slice (core.num.U16.to_be_bytes (UScalar.cast .U16 i1)))
      (by simp [hs6len, Array.to_slice, Slice.length]) as ⟨s8, hs8⟩
    have hhdr2_len : (back3 s8).length = piece.header.val := by
      rw [← hhdr1_len, hback3 s8]
      simp [Slice.length]
    step as ⟨s9, back4, hs9, hs9len, hback4⟩
    step with core.slice.Slice.copy_from_slice.step_spec _ s9
      (Array.to_slice (core.num.U16.to_be_bytes place1))
      (by simp [hs9len, Array.to_slice, Slice.length]) as ⟨s11, hs11⟩
    have hhdr3_len : (back4 s11).length = piece.header.val := by
      rw [← hhdr2_len, hback4 s11]
      simp [Slice.length]
    step with seal_spec (back4 s11) (by omega) as ⟨hdr4, hhdr4_len⟩
    rw [← hout2]
    simp [Slice.length, hback2 hdr4]

theorem write_ok {bound : Nat} (hend : EndOfProgress bound)
    (octets : Slice U8) (piece : cuts.Piece) (out : Slice U8)
    (hpre : WritePre bound octets piece out) :
    ∃ res, cuts.write octets piece out = ok res ∧ res.length = out.length :=
  Library.ok_of_spec (write_spec hend octets piece out hpre)

end RouterProofs.Cuts
