import FictionetLayerLink.Groups.complete_short
import StackProofs.Lemmas.EffectSupport
import Link.Facts.Core
import Ip.Facts.ProtoSpec

open fictionet_layer_link (complete_short)

/-! # Short Ethernet completeness readback -/

open Aeneas Aeneas.Std Result
open fictionet_stack

set_option autoImplicit false

namespace StackDifftest

private theorem ofWire_toNat (b : U8) : (Link.ofWire b).toNat = b.val := by
  unfold Link.ofWire
  exact UInt8.toNat_ofBitVec

private theorem byteAt_map_ofWire (l : List U8) (i : Nat) (hi : i < l.length) :
    Link.byteAt (l.map Link.ofWire) i = (l[i]'hi).val := by
  unfold Link.byteAt
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hi])]
  simp [ofWire_toNat]

private theorem slice_index_val (frame : Slice U8) (n : Nat) (i : Usize)
    (hn : i.val = n) (hi : n < frame.val.length) :
    Slice.index_usize frame i = ok (frame.val[n]'hi) := by
  have hi' : i.val < frame.val.length := by rw [hn]; exact hi
  obtain ⟨b, hb, hbv⟩ := ok_of_spec (Slice.index_usize_spec frame i hi')
  rw [hb, hbv]
  congr 1
  simp [hn]

private theorem lor_shift8_add (a b : Nat) (hb : b < 256) :
    (a * 256) ||| b = a * 256 + b := by
  have hshift : a * 256 = a <<< 8 := by rw [Nat.shiftLeft_eq]
  rw [hshift]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or]
  by_cases hi8 : i < 8
  · have h1 : (a <<< 8).testBit i = false := by
      rw [Nat.testBit_shiftLeft]; simp [show ¬ (8 ≤ i) by omega]
    have hadd : ((a <<< 8) + b).testBit i = b.testBit i := by
      rw [Nat.shiftLeft_eq, Nat.testBit_eq_decide_div_mod_eq,
        Nat.testBit_eq_decide_div_mod_eq]
      have hpos : 0 < 2 ^ i := Nat.pow_pos (by decide)
      have hd : 2 ^ i ∣ 2 ^ 8 := Nat.pow_dvd_pow 2 (by omega)
      obtain ⟨k, hk⟩ := hd
      have hk2 : 2 ∣ k := by
        have h2 : 2 ^ (i + 1) ∣ 2 ^ 8 := Nat.pow_dvd_pow 2 (by omega)
        rw [Nat.pow_succ, hk] at h2
        exact (Nat.mul_dvd_mul_iff_left hpos).mp h2
      have hdiv : (a * 2 ^ 8 + b) / 2 ^ i = a * k + b / 2 ^ i := by
        rw [hk, ← Nat.mul_assoc, Nat.mul_comm a (2 ^ i), Nat.mul_assoc,
          Nat.mul_add_div hpos]
      rw [hdiv]
      obtain ⟨m, rfl⟩ := hk2
      have hmod : (a * (2 * m) + b / 2 ^ i) % 2 = (b / 2 ^ i) % 2 := by
        rw [Nat.mul_left_comm a 2 m, Nat.mul_add_mod]
      rw [hmod]
    rw [h1, Bool.false_or, hadd]
  · have hpow_le : 2 ^ 8 ≤ 2 ^ i := Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
    have h2 : b.testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb hpow_le)
    have hadd : ((a <<< 8) + b).testBit i = (a <<< 8).testBit i := by
      rw [Nat.shiftLeft_eq, Nat.testBit_eq_decide_div_mod_eq,
        Nat.testBit_eq_decide_div_mod_eq]
      have hpos8 : 0 < 2 ^ 8 := by decide
      have hd : 2 ^ 8 ∣ 2 ^ i := Nat.pow_dvd_pow 2 (by omega)
      obtain ⟨k, hk⟩ := hd
      have hdiv1 : (a * 2 ^ 8 + b) / 2 ^ i = (a * 2 ^ 8) / 2 ^ i := by
        rw [hk, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
        have h1 : (a * 2 ^ 8 + b) / 2 ^ 8 = a := by
          rw [Nat.mul_comm a (2 ^ 8), Nat.mul_add_div hpos8]; omega
        have h2 : (a * 2 ^ 8) / 2 ^ 8 = a := Nat.mul_div_cancel a hpos8
        rw [h1, h2]
      rw [hdiv1]
    rw [h2, Bool.or_false, hadd]

private theorem u16_be_shift (hi lo : U8) :
    ∃ sh : U16,
      (UScalar.cast .U16 hi) <<< 8#i32 = ok sh ∧
      (sh ||| UScalar.cast .U16 lo).val = hi.val * 256 + lo.val := by
  have hcast_hi : (UScalar.cast .U16 hi).val = hi.val := by scalar_tac
  have hcast_lo : (UScalar.cast .U16 lo).val = lo.val := by scalar_tac
  obtain ⟨sh, hsh, _, hsh_bv⟩ := ok_of_spec
    (U16.ShiftLeft_IScalar_spec (UScalar.cast .U16 hi) 8#i32 (by scalar_tac) (by scalar_tac))
  refine ⟨sh, hsh, ?_⟩
  have hhi : hi.val < 256 := by scalar_tac
  have hlo : lo.val < 256 := by scalar_tac
  have hsh_val : sh.val = hi.val * 256 := by
    have hbv : sh.bv = (UScalar.cast .U16 hi).bv <<< (8 : Nat) := by simpa using hsh_bv
    change sh.bv.toNat = hi.val * 256
    rw [hbv, BitVec.toNat_shiftLeft]
    have hcv : (UScalar.cast .U16 hi).bv.toNat = hi.val := hcast_hi
    have hpow : 2 ^ UScalarTy.U16.numBits = 65536 := rfl
    rw [hcv, hpow, Nat.shiftLeft_eq]
    omega
  change (sh.bv ||| (UScalar.cast .U16 lo).bv).toNat = hi.val * 256 + lo.val
  rw [BitVec.toNat_or]
  have h1 : sh.bv.toNat = hi.val * 256 := hsh_val
  have h2 : (UScalar.cast .U16 lo).bv.toNat = lo.val := hcast_lo
  rw [h1, h2]
  exact lor_shift8_add hi.val lo.val hlo

/-- `complete_short` accepts only short virtual-NIC frames in
    `[14, Link.Eth.minFrameNoFcs)` whose inner protocol payload is complete:
    for ARP (`0x0806`), iff `Link.Arp.decode` succeeds with positive `ar$hln`
    and `ar$pln`; for IPv6 (`0x86DD`) of Payload Length 0, iff the Next Header
    is not Hop-by-Hop Options, 0 (a jumbogram's, RFC 2675 section 3). -/
theorem complete_short_pad_sound_and_runt_rejected (frame : Slice U8) :
    (complete_short frame = ok true →
      14 ≤ frame.val.length ∧ frame.val.length < Link.Eth.minFrameNoFcs) ∧
    (14 ≤ frame.val.length →
      frame.val.length < Link.Eth.minFrameNoFcs →
      Link.be16At (frame.val.map Link.ofWire) 12 = Link.Eth.etherTypeArp →
      (complete_short frame = ok true ↔
        ∃ pkt, Link.Arp.decode ((frame.val.drop 14).map Link.ofWire) = .ok pkt ∧
          0 < pkt.sha.length ∧ 0 < pkt.spa.length)) ∧
    (54 ≤ frame.val.length →
      frame.val.length < Link.Eth.minFrameNoFcs →
      Link.be16At (frame.val.map Link.ofWire) 12 = Link.Eth.etherTypeIPv6 →
      Link.be16At (frame.val.map Link.ofWire) 18 = 0 →
      (complete_short frame = ok true ↔ Link.byteAt (frame.val.map Link.ofWire) 20 ≠ 0)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hok
    unfold complete_short at hok
    simp only [fictionet_layer_link.HEADER, fictionet_layer_link.MIN_FRAME] at hok
    by_cases hbounds : ((Slice.len frame < 14#usize) || (Slice.len frame >= 60#usize)) = true
    · rw [hbounds] at hok
      simp at hok
    · simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hbounds
      unfold Link.Eth.minFrameNoFcs
      have hlen : (Slice.len frame).val = frame.val.length := rfl
      have h1 : ¬ (frame.val.length < 14) := by
        intro hc; exact hbounds.1 (by scalar_tac)
      have h2 : ¬ (60 ≤ frame.val.length) := by
        intro hc; exact hbounds.2 (by scalar_tac)
      omega
  · intro hge hlt harp
    unfold Link.Eth.minFrameNoFcs at hlt
    unfold Link.Eth.etherTypeArp Link.be16At at harp
    have h12 : 12 < frame.val.length := by omega
    have h13 : 13 < frame.val.length := by omega
    rw [byteAt_map_ofWire frame.val 12 h12, byteAt_map_ofWire frame.val 13 h13] at harp
    obtain ⟨sh, hsh, hor_val⟩ := u16_be_shift (frame.val[12]'h12) (frame.val[13]'h13)
    have houter_eq : (sh ||| UScalar.cast .U16 (frame.val[13]'h13)) = 2054#u16 := by scalar_tac
    have hbounds : ((Slice.len frame < 14#usize) || (Slice.len frame >= 60#usize)) = false := by
      have : (Slice.len frame).val = frame.val.length := rfl
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
      constructor <;> scalar_tac
    have h14_8 : (14#usize + 8#usize : Result Usize) = ok 22#usize :=
      usize_add_eq 14#usize 8#usize 22#usize rfl
    unfold complete_short
    simp only [fictionet_layer_link.HEADER, fictionet_layer_link.MIN_FRAME,
      hbounds, Bool.false_eq_true, ↓reduceIte,
      slice_index_val frame 12 12#usize rfl h12, slice_index_val frame 13 13#usize rfl h13,
      lift, Std.bind_ok, hsh, houter_eq,
      show ¬ (2054#u16 = 33024#u16) by decide, fictionet_layer_link.ARP, h14_8]
    by_cases h22 : Slice.len frame < 22#usize
    · have hlen_lt : frame.val.length < 22 := by
        have : (Slice.len frame).val = frame.val.length := rfl
        scalar_tac
      simp only [h22, ↓reduceIte, Result.ok.injEq, Bool.false_eq_true, false_iff, not_exists, not_and]
      intro pkt hdec
      unfold Link.Arp.decode at hdec
      have hdlen : ((frame.val.drop 14).map Link.ofWire).length < 8 := by simp; omega
      simp only [hdlen, ↓reduceIte] at hdec
      cases hdec
    · have hlen_ge : 22 ≤ frame.val.length := by
        have : (Slice.len frame).val = frame.val.length := rfl
        scalar_tac
      have h18 : 18 < frame.val.length := by omega
      have h19 : 19 < frame.val.length := by omega
      have h14_4 : (14#usize + 4#usize : Result Usize) = ok 18#usize :=
        usize_add_eq 14#usize 4#usize 18#usize rfl
      have h14_5 : (14#usize + 5#usize : Result Usize) = ok 19#usize :=
        usize_add_eq 14#usize 5#usize 19#usize rfl
      simp only [h22, ↓reduceIte, h14_4, h14_5,
        Std.bind_ok,
        slice_index_val frame 18 18#usize rfl h18,
        slice_index_val frame 19 19#usize rfl h19]
      set hlen : Usize := UScalar.cast .Usize (frame.val[18]'h18)
      set plen : Usize := UScalar.cast .Usize (frame.val[19]'h19)
      have hh_val : hlen.val = (frame.val[18]'h18).val := by scalar_tac
      have hp_val : plen.val = (frame.val[19]'h19).val := by scalar_tac
      have hh_lt : hlen.val < 256 := by scalar_tac
      have hp_lt : plen.val < 256 := by scalar_tac
      obtain ⟨t1, ht1, ht1v⟩ := ok_of_spec (Usize.mul_spec (x := 2#usize) (y := hlen) (by scalar_tac))
      obtain ⟨t2, ht2, ht2v⟩ := ok_of_spec (Usize.add_spec (x := 22#usize) (y := t1) (by scalar_tac))
      obtain ⟨t3, ht3, ht3v⟩ := ok_of_spec (Usize.mul_spec (x := 2#usize) (y := plen) (by scalar_tac))
      obtain ⟨t4, ht4, ht4v⟩ := ok_of_spec (Usize.add_spec (x := t2) (y := t3) (by scalar_tac))
      rw [ht1]
      simp only [Std.bind_ok]
      rw [ht2]
      simp only [Std.bind_ok]
      rw [ht3]
      simp only [Std.bind_ok]
      rw [ht4]
      simp only [Std.bind_ok, ok.injEq, Bool.and_eq_true, decide_eq_true_eq]
      have ht4_eq : t4.val = 22 + 2 * hlen.val + 2 * plen.val := by scalar_tac
      have hdrop_len : ((frame.val.drop 14).map Link.ofWire).length = frame.val.length - 14 := by simp
      have hbyte4 : Link.byteAt ((frame.val.drop 14).map Link.ofWire) 4 = hlen.val := by
        rw [byteAt_map_ofWire (frame.val.drop 14) 4 (by simp; omega)]
        simp [hh_val]
      have hbyte5 : Link.byteAt ((frame.val.drop 14).map Link.ofWire) 5 = plen.val := by
        rw [byteAt_map_ofWire (frame.val.drop 14) 5 (by simp; omega)]
        simp [hp_val]
      unfold Link.Arp.decode
      simp only [show ¬ (((frame.val.drop 14).map Link.ofWire).length < 8) by omega, ↓reduceIte,
        hbyte4, hbyte5]
      constructor
      · rintro ⟨⟨hh0, hp0⟩, hlen_ok⟩
        have hlen_ok' : t4.val ≤ frame.val.length := by
          have : (Slice.len frame).val = frame.val.length := rfl
          scalar_tac
        have hnot_trunc : ¬ (((frame.val.drop 14).map Link.ofWire).length < 8 + 2 * hlen.val + 2 * plen.val) := by
          omega
        simp only [hnot_trunc, ↓reduceIte]
        refine ⟨_, rfl, ?_, ?_⟩
        · simp [Link.slice]; scalar_tac
        · simp [Link.slice]; scalar_tac
      · rintro ⟨pkt, hdec, hsha, hspa⟩
        by_cases htrunc : ((frame.val.drop 14).map Link.ofWire).length < 8 + 2 * hlen.val + 2 * plen.val
        · simp only [htrunc, ↓reduceIte] at hdec
          cases hdec
        · simp only [htrunc, ↓reduceIte, Except.ok.injEq] at hdec
          subst hdec
          rw [hdrop_len] at htrunc
          simp only [Link.slice, List.length_take, List.length_drop, hdrop_len] at hsha hspa
          have hfl : (Slice.len frame).val = frame.val.length := rfl
          refine ⟨⟨by scalar_tac, by scalar_tac⟩, by scalar_tac⟩
  · intro h54 hlt hv6 hpay
    unfold Link.Eth.minFrameNoFcs at hlt
    unfold Link.Eth.etherTypeIPv6 Link.be16At at hv6
    unfold Link.be16At at hpay
    have h12 : 12 < frame.val.length := by omega
    have h13 : 13 < frame.val.length := by omega
    have h18 : 18 < frame.val.length := by omega
    have h19 : 19 < frame.val.length := by omega
    have h20 : 20 < frame.val.length := by omega
    rw [byteAt_map_ofWire frame.val 12 h12, byteAt_map_ofWire frame.val 13 h13] at hv6
    rw [byteAt_map_ofWire frame.val 18 h18, byteAt_map_ofWire frame.val 19 h19] at hpay
    rw [byteAt_map_ofWire frame.val 20 h20]
    obtain ⟨sh, hsh, hor_val⟩ := u16_be_shift (frame.val[12]'h12) (frame.val[13]'h13)
    have houter_eq : (sh ||| UScalar.cast .U16 (frame.val[13]'h13)) = 34525#u16 := by scalar_tac
    obtain ⟨psh, hpsh, hpor_val⟩ := u16_be_shift (frame.val[18]'h18) (frame.val[19]'h19)
    have hpay_eq : (psh ||| UScalar.cast .U16 (frame.val[19]'h19)) = 0#u16 := by scalar_tac
    have hbounds : ((Slice.len frame < 14#usize) || (Slice.len frame >= 60#usize)) = false := by
      have : (Slice.len frame).val = frame.val.length := rfl
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
      constructor <;> scalar_tac
    have hnot54 : ¬ (Slice.len frame < 54#usize) := by
      have : (Slice.len frame).val = frame.val.length := rfl
      scalar_tac
    have hcast0 : UScalar.cast .Usize 0#u16 = 0#usize := by scalar_tac
    have hnh : (frame.val[20]'h20) = 0#u8 ↔ (frame.val[20]'h20).val = 0 :=
      ⟨fun heq => by rw [heq]; rfl, fun heq => UScalar.eq_of_val_eq heq⟩
    have hge54 : Slice.len frame >= 54#usize := by
      have : (Slice.len frame).val = frame.val.length := rfl
      scalar_tac
    have h14_40 : (14#usize + 40#usize : Result Usize) = ok 54#usize :=
      usize_add_eq 14#usize 40#usize 54#usize rfl
    have h14_4 : (14#usize + 4#usize : Result Usize) = ok 18#usize :=
      usize_add_eq 14#usize 4#usize 18#usize rfl
    have h14_5 : (14#usize + 5#usize : Result Usize) = ok 19#usize :=
      usize_add_eq 14#usize 5#usize 19#usize rfl
    have h14_6 : (14#usize + 6#usize : Result Usize) = ok 20#usize :=
      usize_add_eq 14#usize 6#usize 20#usize rfl
    have h54_0 : (54#usize + 0#usize : Result Usize) = ok 54#usize :=
      usize_add_eq 54#usize 0#usize 54#usize rfl
    unfold complete_short
    simp only [fictionet_layer_link.HEADER, fictionet_layer_link.MIN_FRAME,
      hbounds, Bool.false_eq_true, ↓reduceIte,
      slice_index_val frame 12 12#usize rfl h12, slice_index_val frame 13 13#usize rfl h13,
      lift, Std.bind_ok, hsh, houter_eq,
      show ¬ (34525#u16 = 33024#u16) by decide,
      fictionet_layer_link.ARP, fictionet_layer_link.IPV4, fictionet_layer_link.IPV6,
      show ¬ (34525#u16 = 2054#u16) by decide,
      show ¬ (34525#u16 = 2048#u16) by decide,
      h14_40, hnot54, h14_4, h14_5, h14_6,
      slice_index_val frame 18 18#usize rfl h18,
      slice_index_val frame 19 19#usize rfl h19,
      slice_index_val frame 20 20#usize rfl h20,
      hpsh, hpay_eq, hcast0, h54_0,
      show ¬ (0#usize > 0#usize) by decide, decide_false, Bool.false_or, hge54, decide_true,
      Bool.and_true, ok.injEq, bne_iff_ne, ne_eq, hnh]

/-- Corollary of `complete_short_pad_sound_and_runt_rejected` for untagged
    short Ethernet ARP frames (`0x0806`), used to witness both acceptance of
    complete 42-byte ARP frames and rejection of truncated ARP frames. -/
theorem complete_short_accepts_complete_arp (frame : Slice U8)
    (hge : 14 ≤ frame.val.length)
    (hlt : frame.val.length < Link.Eth.minFrameNoFcs)
    (harp : Link.be16At (frame.val.map Link.ofWire) 12 = Link.Eth.etherTypeArp) :
    complete_short frame = ok true ↔
      ∃ pkt, Link.Arp.decode ((frame.val.drop 14).map Link.ofWire) = .ok pkt ∧
        0 < pkt.sha.length ∧ 0 < pkt.spa.length :=
  (complete_short_pad_sound_and_runt_rejected frame).2.1 hge hlt harp

end StackDifftest
