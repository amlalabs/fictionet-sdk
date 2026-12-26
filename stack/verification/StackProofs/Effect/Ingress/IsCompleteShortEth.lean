import FictionetLayerLink.Groups.complete_short
import StackProofs.Lemmas.EffectSupport
import LinkLayer.Effect.Constants
import LinkLayer.Lemmas.Receive.Octets
import Link.Facts.Core
import Ip.Facts.ProtoSpec

open fictionet_layer_link (complete_short)

/-! # Short Ethernet completeness readback -/

open Aeneas Aeneas.Std Result
open fictionet_stack

set_option autoImplicit false

namespace StackDifftest

private theorem slice_index_val (frame : Slice U8) (n : Nat) (i : Usize)
    (hn : i.val = n) (hi : n < frame.val.length) :
    Slice.index_usize frame i = ok (frame.val[n]'hi) := by
  have hi' : i.val < frame.val.length := by rw [hn]; exact hi
  obtain ⟨b, hb, hbv⟩ := ok_of_spec (Slice.index_usize_spec frame i hi')
  rw [hb, hbv]
  congr 1
  simp [hn]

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
  rw [← Nat.shiftLeft_eq hi.val 8, ← Nat.shiftLeft_add_eq_or_of_lt hlo, Nat.shiftLeft_eq]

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
    simp only [LinkEffect.header_eq, LinkEffect.min_frame_eq] at hok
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
    unfold Link.Eth.etherTypeArp at harp
    have h12 : 12 < frame.val.length := by omega
    have h13 : 13 < frame.val.length := by omega
    rw [LinkLayerReceive.be16At_map, LinkStationSend.getD_eq _ _ _ h12,
      LinkStationSend.getD_eq _ _ _ h13] at harp
    obtain ⟨sh, hsh, hor_val⟩ := u16_be_shift (frame.val[12]'h12) (frame.val[13]'h13)
    have houter_eq : (sh ||| UScalar.cast .U16 (frame.val[13]'h13)) = 2054#u16 := by scalar_tac
    have hbounds : ((Slice.len frame < 14#usize) || (Slice.len frame >= 60#usize)) = false := by
      have : (Slice.len frame).val = frame.val.length := rfl
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
      constructor <;> scalar_tac
    have h14_8 : (14#usize + 8#usize : Result Usize) = ok 22#usize :=
      usize_add_eq 14#usize 8#usize 22#usize rfl
    unfold complete_short
    simp only [LinkEffect.header_eq, LinkEffect.min_frame_eq,
      hbounds, Bool.false_eq_true, ↓reduceIte,
      slice_index_val frame 12 12#usize rfl h12, slice_index_val frame 13 13#usize rfl h13,
      lift, Std.bind_ok, hsh, houter_eq,
      show ¬ (2054#u16 = 33024#u16) by decide, LinkEffect.arp_eq, h14_8]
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
        rw [LinkLayerReceive.byteAt_map, LinkStationSend.getD_eq _ _ _ (by simp; omega)]
        simp [hh_val]
      have hbyte5 : Link.byteAt ((frame.val.drop 14).map Link.ofWire) 5 = plen.val := by
        rw [LinkLayerReceive.byteAt_map, LinkStationSend.getD_eq _ _ _ (by simp; omega)]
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
    unfold Link.Eth.etherTypeIPv6 at hv6
    have h12 : 12 < frame.val.length := by omega
    have h13 : 13 < frame.val.length := by omega
    have h18 : 18 < frame.val.length := by omega
    have h19 : 19 < frame.val.length := by omega
    have h20 : 20 < frame.val.length := by omega
    rw [LinkLayerReceive.be16At_map, LinkStationSend.getD_eq _ _ _ h12,
      LinkStationSend.getD_eq _ _ _ h13] at hv6
    rw [LinkLayerReceive.be16At_map, LinkStationSend.getD_eq _ _ _ h18,
      LinkStationSend.getD_eq _ _ _ h19] at hpay
    rw [LinkLayerReceive.byteAt_map, LinkStationSend.getD_eq _ _ _ h20]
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
    simp only [LinkEffect.header_eq, LinkEffect.min_frame_eq,
      hbounds, Bool.false_eq_true, ↓reduceIte,
      slice_index_val frame 12 12#usize rfl h12, slice_index_val frame 13 13#usize rfl h13,
      lift, Std.bind_ok, hsh, houter_eq,
      show ¬ (34525#u16 = 33024#u16) by decide,
      LinkEffect.arp_eq, LinkEffect.ipv4_eq, LinkEffect.ipv6_eq,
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
