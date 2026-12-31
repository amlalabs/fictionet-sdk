import RouterAcceptance.Messages
import RouterProofs.Contained.Packets.Kinds
import RouterProofs.Contained.Packets.Header
import RouterProofs.Contained.Messages.Encode6
import RouterProofs.Effect.Header.IsEchoRequest
import RouterProofs.Effect.Message.AnswerEcho
import Ipv4Write
import Ipv6Write
import IcmpChecksum
import IcmpMessage

/-! # Echo request recognition and in-place echo reply encoding

Semantic specifications for `header.is_echo_request` and `message.answer_echo`
matching `RouterAccept.View.Replies`. -/

open Aeneas Aeneas.Std Result fictionet_router RouterAccept
open RouterProofs.Contained.Packets

set_option autoImplicit false

namespace RouterProofs.Contained.Messages

/-! ## `header.is_echo_request` -/

private theorem icmp4Meaning_echo_fields {m : FictionetSpec.Ip.Bytes} {c id sq rest}
    (h : FictionetSpec.Ip.icmp4Meaning m = some (.echo c id sq rest)) :
    8 ≤ m.length ∧ FictionetSpec.Ip.byteAt m 0 = 8 := by
  unfold FictionetSpec.Ip.icmp4Meaning at h
  dsimp only at h
  by_cases hlen : m.length < FictionetSpec.Ip.icmp4MinLength (FictionetSpec.Ip.icmpType m)
  · rw [ite_eq_left hlen] at h; cases h
  · rw [ite_eq_right hlen] at h
    by_cases h0 : FictionetSpec.Ip.icmpType m = 0
    · rw [ite_eq_left h0] at h; cases h
    rw [ite_eq_right h0] at h
    by_cases h8 : FictionetSpec.Ip.icmpType m = 8
    · rw [h8] at hlen
      have hmin8 : FictionetSpec.Ip.icmp4MinLength 8 = 8 := by decide
      exact ⟨by omega, h8⟩
    rw [ite_eq_right h8] at h
    by_cases h3 : FictionetSpec.Ip.icmpType m = 3
    · rw [ite_eq_left h3] at h; cases h
    rw [ite_eq_right h3] at h
    by_cases h4 : FictionetSpec.Ip.icmpType m = 4
    · rw [ite_eq_left h4] at h; cases h
    rw [ite_eq_right h4] at h
    by_cases h5 : FictionetSpec.Ip.icmpType m = 5
    · rw [ite_eq_left h5] at h; cases h
    rw [ite_eq_right h5] at h
    by_cases h11 : FictionetSpec.Ip.icmpType m = 11
    · rw [ite_eq_left h11] at h; cases h
    rw [ite_eq_right h11] at h
    by_cases h12 : FictionetSpec.Ip.icmpType m = 12
    · rw [ite_eq_left h12] at h; cases h
    rw [ite_eq_right h12] at h
    by_cases h13 : FictionetSpec.Ip.icmpType m = 13
    · rw [ite_eq_left h13] at h; cases h
    rw [ite_eq_right h13] at h
    by_cases h14 : FictionetSpec.Ip.icmpType m = 14
    · rw [ite_eq_left h14] at h; cases h
    rw [ite_eq_right h14] at h
    by_cases h15 : FictionetSpec.Ip.icmpType m = 15
    · rw [ite_eq_left h15] at h; cases h
    rw [ite_eq_right h15] at h
    by_cases h16 : FictionetSpec.Ip.icmpType m = 16
    · rw [ite_eq_left h16] at h; cases h
    rw [ite_eq_right h16] at h
    cases h

private theorem icmp6Meaning_echo_fields {m : FictionetSpec.Ip.Bytes} {c id sq rest}
    (h : FictionetSpec.Ip.icmp6Meaning m = some (.echoRequest c id sq rest)) :
    8 ≤ m.length ∧ FictionetSpec.Ip.byteAt m 0 = 128 := by
  unfold FictionetSpec.Ip.icmp6Meaning at h
  dsimp only at h
  by_cases hlen : m.length < (if FictionetSpec.Ip.icmp6IsKnown (FictionetSpec.Ip.icmpType m) then 8 else 4)
  · rw [ite_eq_left hlen] at h; cases h
  · rw [ite_eq_right hlen] at h
    by_cases h1 : FictionetSpec.Ip.icmpType m = 1
    · rw [ite_eq_left h1] at h; cases h
    rw [ite_eq_right h1] at h
    by_cases h2 : FictionetSpec.Ip.icmpType m = 2
    · rw [ite_eq_left h2] at h; cases h
    rw [ite_eq_right h2] at h
    by_cases h3 : FictionetSpec.Ip.icmpType m = 3
    · rw [ite_eq_left h3] at h; cases h
    rw [ite_eq_right h3] at h
    by_cases h4 : FictionetSpec.Ip.icmpType m = 4
    · rw [ite_eq_left h4] at h; cases h
    rw [ite_eq_right h4] at h
    by_cases h128 : FictionetSpec.Ip.icmpType m = 128
    · rw [h128] at hlen
      have hk : FictionetSpec.Ip.icmp6IsKnown 128 = true := by decide
      rw [ite_eq_left hk] at hlen
      exact ⟨by omega, h128⟩
    rw [ite_eq_right h128] at h
    by_cases h129 : FictionetSpec.Ip.icmpType m = 129
    · rw [ite_eq_left h129] at h; cases h
    rw [ite_eq_right h129] at h
    by_cases hlt : FictionetSpec.Ip.icmpType m < 128
    · rw [ite_eq_left hlt] at h; cases h
    rw [ite_eq_right hlt] at h
    cases h

theorem is_echo_request_semantic {bytes : Slice U8} {seen : header.Seen}
    (hs : SeenSpec bytes seen) :
    header.is_echo_request seen ⦃ b =>
      b = true →
        if IsV4 seen.octets.val then
          28 ≤ seen.octets.length ∧ headerLength seen.octets.val = 20 ∧
          byte seen.octets.val 9 = 1 ∧ byte seen.octets.val 20 = 8
        else
          48 ≤ seen.octets.length ∧ byte seen.octets.val 6 = 58 ∧ byte seen.octets.val 40 = 128 ⦄ := by
  have hvlen : seen.octets.val.length = seen.octets.length := rfl
  unfold header.is_echo_request
  cases hsrc : seen.source with
  | V4 a =>
    have hv4 : IsV4 seen.octets.val := hs.is_v4_iff.mpr (by rw [hsrc, addrOctets_len_v4])
    have h20 : 20 ≤ seen.octets.length := RouterProofs.Effect.Header.validSeen_len_ge20 hs.valid
    step as ⟨_, _⟩
    simp only [lift, Std.bind_ok]
    step as ⟨_, _⟩
    step as ⟨proto, hproto⟩
    cases hplain : seen.is_plain with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]; intro h; cases h
    | true =>
      simp only [↓reduceIte]
      have hh4 : (fictionet_proto_ip.ipv4.HEADER_MIN : Usize).val = 20 := by
        unfold fictionet_proto_ip.ipv4.HEADER_MIN; rfl
      have hpicmp : (fictionet_proto_ip.ip.protocol.ICMP : U8).val = 1 := by
        unfold fictionet_proto_ip.ip.protocol.ICMP; rfl
      split
      · split
        · rename_i _ hpeq
          step as ⟨s, hsd⟩
          have hsl : s.length = seen.octets.length - 20 := by
            show s.val.length = _
            rw [hsd]; simp [List.length_drop, hh4]
          step with IcmpMessage.icmp4_message_decode s as ⟨r, _, _, hr⟩
          cases r with
          | Err _ => simp only [WP.spec_ok]; intro h; cases h
          | Ok hdr =>
            dsimp only at hr ⊢
            cases hm : hdr.message <;> (dsimp only; simp only [WP.spec_ok])
            all_goals try (intro h; exact Bool.noConfusion h)
            intro _
            rw [hm] at hr
            dsimp only at hr
            obtain ⟨hlen8, ht8⟩ := icmp4Meaning_echo_fields hr.2
            have hs8 : 8 ≤ s.length := by show 8 ≤ s.val.length; simpa using hlen8
            have hhl20 : headerLength seen.octets.val = 20 := by
              have hp := hs.is_plain_eq
              simp only [hv4, ↓reduceIte, hplain] at hp
              exact of_decide_eq_true hp.symm
            have hb9 : byte seen.octets.val 9 = 1 := by
              rw [byte_eq_getElem (by omega), ← hproto, hpeq, hpicmp]
            have hb20 : byte seen.octets.val 20 = 8 := by
              rw [Ipv6Write.byteAt_w s.val 0 (by show 0 < s.length; omega)] at ht8
              rw [byte_eq_getElem! (by omega)]
              have hs0 : s.val[0]! = seen.octets.val[20]! := by
                rw [hsd, hh4, getElem!_pos (seen.octets.val.drop 20) 0 (by simp; omega),
                  List.getElem_drop, getElem!_pos seen.octets.val 20 (by omega)]
              rw [← hs0]; exact ht8
            exact ⟨by omega, hhl20, hb9, hb20⟩
        · simp only [WP.spec_ok]; intro h; cases h
      · simp only [WP.spec_ok]; intro h; cases h
  | V6 a =>
    have hnot4 : ¬ IsV4 seen.octets.val := by
      intro h4
      have := hs.is_v4_iff.mp h4
      rw [hsrc, addrOctets_len_v6] at this; omega
    have h40 : 40 ≤ seen.octets.length := RouterProofs.Effect.Header.validSeen_v6_len_ge40 hs.valid hsrc
    cases hdst : seen.destination with
    | V4 _ => simp only [WP.spec_ok]; intro h; cases h
    | V6 b =>
      simp only [lift, Std.bind_ok]
      step as ⟨nh, hnh⟩
      have hh6 : (fictionet_proto_ip.ipv6.HEADER : Usize).val = 40 := by
        unfold fictionet_proto_ip.ipv6.HEADER; rfl
      have hnh58 : (fictionet_proto_ip.ipv6.ICMPV6 : U8).val = 58 := by
        unfold fictionet_proto_ip.ipv6.ICMPV6; rfl
      split
      · rename_i hneq
        step as ⟨s, hsd⟩
        have hsl : s.length = seen.octets.length - 40 := by
          show s.val.length = _
          rw [hsd]; simp [List.length_drop, hh6]
        step with IcmpMessage.icmp6_message_decode
          (core.num.U128.from_be_bytes a) (core.num.U128.from_be_bytes b) s
          as ⟨r, _, _, hr⟩
        cases r with
        | Err _ => simp only [WP.spec_ok]; intro h; cases h
        | Ok hdr =>
          dsimp only at hr ⊢
          cases hm : hdr.message <;> (dsimp only; simp only [WP.spec_ok])
          all_goals try (intro h; exact Bool.noConfusion h)
          intro _
          rw [hm] at hr
          dsimp only at hr
          obtain ⟨hlen8, ht128⟩ := icmp6Meaning_echo_fields hr.2
          have hs8 : 8 ≤ s.length := by show 8 ≤ s.val.length; simpa using hlen8
          have hb6 : byte seen.octets.val 6 = 58 := by
            rw [byte_eq_getElem (by omega), ← hnh, hneq, hnh58]
          have hb40 : byte seen.octets.val 40 = 128 := by
            rw [Ipv6Write.byteAt_w s.val 0 (by show 0 < s.length; omega)] at ht128
            rw [byte_eq_getElem! (by omega)]
            have hs0 : s.val[0]! = seen.octets.val[40]! := by
              rw [hsd, hh6, getElem!_pos (seen.octets.val.drop 40) 0 (by simp; omega),
                List.getElem_drop, getElem!_pos seen.octets.val 40 (by omega)]
            rw [← hs0]; exact ht128
          exact ⟨by omega, hb6, hb40⟩
      · simp only [WP.spec_ok]; intro h; cases h

/-! ## Helpers for `message.answer_echo` -/

private theorem two_bytes_eq_beBytes2 {hi lo : U8} {n : Nat}
    (h : hi.val * 256 + lo.val = n % 65536) :
    [hi, lo] = Wire.beBytes 2 n := by
  have h1 : hi.val < 256 := hi.hBounds
  have h2 : lo.val < 256 := lo.hBounds
  simp only [Wire.beBytes, Nat.pow_one, Nat.pow_zero, Nat.div_one, List.cons.injEq, and_true]
  exact ⟨UScalar.eq_of_val_eq (by rw [Wire.byte_val]; omega),
         UScalar.eq_of_val_eq (by rw [Wire.byte_val]; omega)⟩

private theorem four_bytes_of_beNat {S : Octets} {x : U32}
    (hlen : S.length = 4)
    (hbe : FictionetSpec.Ip.beNat (S.map fun b => UInt8.ofBitVec b.bv) 0 4 = x.val) :
    S = Wire.beBytes 4 x.val := by
  match S, hlen with
  | [b0, b1, b2, b3], _ =>
    have hval : Wire.beNat [b0, b1, b2, b3] = x.val := by
      rw [← hbe]
      simp only [FictionetSpec.Ip.beNat, List.range_succ, List.range_zero, List.foldl_append,
        List.foldl_cons, List.foldl_nil, FictionetSpec.Ip.byteAt, Nat.zero_add,
        List.map_cons, List.map_nil, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Wire.beNat]
      rfl
    have h4 := Wire.beBytes_beNat [b0, b1, b2, b3]
    simp only [List.length_cons, List.length_nil, hval] at h4
    exact h4.symm

private theorem icmp4_seal_holds (m : Slice U8) (h4 : 4 ≤ m.length) :
    fictionet_proto_ip.icmp.seal4 m ⦃ r =>
      r.1 = true ∧ r.2.length = m.length ∧
      Holds r.2.val ∧
      ∀ i, i < m.length → i ≠ 2 → i ≠ 3 → r.2.val[i]! = m.val[i]! ⦄ := by
  apply WP.spec_mono (IcmpChecksum.icmp4_seal m)
  rintro ⟨flag, r2⟩ ⟨hlen, _, hok⟩
  dsimp only at hlen hok
  obtain ⟨hflag, hwc, hbytes⟩ := hok h4
  refine ⟨hflag, hlen, ?_, ?_⟩
  · have hcv := IcmpWrite.checksum_verifies_of_withChecksum _ 2 rfl
      (by rw [List.length_map]; show 2 + 2 ≤ r2.length; omega) hwc
    unfold FictionetSpec.Ip.ChecksumVerifies at hcv
    rw [IcmpChecksum.toWire_wire] at hcv
    exact hcv
  · intro i hi h2 h3
    have hb := hbytes i h2 h3
    rw [Ipv6Write.byteAt_w r2.val i (by show i < r2.length; omega),
      Ipv6Write.byteAt_w m.val i hi] at hb
    exact UScalar.eq_of_val_eq hb

private theorem slice_set_0_1_echo {m : Octets} (h8 : 8 ≤ m.length) (ty : U8)
    {msg3 : Octets} (hlen : msg3.length = m.length)
    (hbytes : ∀ i, i < m.length → i ≠ 2 → i ≠ 3 →
      msg3[i]! = ((m.set 0 ty).set 1 0#u8)[i]!) :
    msg3 = [ty, 0#u8] ++ [msg3[2]!, msg3[3]!] ++ part m 4 4 ++ m.drop 8 := by
  have hlen_rhs : ([ty, 0#u8] ++ [msg3[2]!, msg3[3]!] ++ part m 4 4 ++ m.drop 8).length =
      msg3.length := by
    simp only [List.length_append, List.length_cons, List.length_nil, part,
      List.length_take, List.length_drop]
    omega
  apply List.ext_getElem hlen_rhs.symm
  intro i hi1 _
  have hi_m : i < m.length := by omega
  by_cases h0 : i = 0
  · subst h0
    have hs := hbytes 0 hi_m (by decide) (by decide)
    rw [getElem!_pos msg3 0 hi1] at hs
    rw [hs]
    have hlt0 : 0 < ((m.set 0 ty).set 1 0#u8).length := by simp [List.length_set]; omega
    rw [getElem!_pos _ 0 hlt0, List.getElem_set_ne (by decide), List.getElem_set_self (by simp [List.length_set]; omega)]
    rfl
  · by_cases h1 : i = 1
    · subst h1
      have hs := hbytes 1 hi_m (by decide) (by decide)
      rw [getElem!_pos msg3 1 hi1] at hs
      rw [hs]
      have hlt1 : 1 < ((m.set 0 ty).set 1 0#u8).length := by simp [List.length_set]; omega
      rw [getElem!_pos _ 1 hlt1, List.getElem_set_self (by simp [List.length_set]; omega)]
      rfl
    · by_cases h2 : i = 2
      · subst h2; simp [getElem!_pos msg3 2 hi1]
      · by_cases h3 : i = 3
        · subst h3; simp [getElem!_pos msg3 3 hi1]
        · have hs := hbytes i hi_m h2 h3
          rw [getElem!_pos msg3 i hi1] at hs
          rw [hs]
          have hlti : i < ((m.set 0 ty).set 1 0#u8).length := by simp [List.length_set]; omega
          rw [getElem!_pos _ i hlti, List.getElem_set_ne (by omega), List.getElem_set_ne (by omega)]
          rcases Nat.exists_eq_add_of_le (by omega : 4 ≤ i) with ⟨k, rfl⟩
          simp only [List.cons_append, List.nil_append, Nat.add_comm 4 k, List.getElem_cons_succ]
          by_cases hk : k < 4
          · rw [List.getElem_append_left (by simp [part]; omega)]
            simp only [part, List.getElem_take, List.getElem_drop]
            congr 1; omega
          · rw [List.getElem_append_right (by simp [part]; omega), List.getElem_drop]
            congr 1; simp [part]; omega

/-! ## `message.answer_echo` semantic specs -/

theorem answer_echo_v4_semantic (p : Slice U8) (me : Array U8 4#usize)
    (identification : U16) (numbered : Nat)
    (hv4 : IsV4 p.val) (h28 : 28 ≤ p.length) (hmax : p.length ≤ 65535)
    (hid : identification.val = (numbered + 1) % 65536) :
    message.answer_echo p (.V4 me) identification ⦃ p' =>
      p'.length = p.length ∧
      ∃ msg, Icmp false 0 0 (part p.val 24 4) (p.val.drop 28) me.val (source p.val) msg ∧
        ∃ sum header, sum.length = 2 ∧ Holds header ∧ p'.val = header ++ msg ∧
          header = [0x45#u8, Wire.byte (byte p.val 1)] ++ Wire.beBytes 2 (20 + msg.length) ++
            Wire.beBytes 2 (numbered + 1) ++ [0#u8, 0#u8, 64#u8, 1#u8] ++ sum ++
            me.val ++ source p.val ⦄ := by
  have hpv : p.val.length = p.length := rfl
  have hh4 : (fictionet_proto_ip.ipv4.HEADER_MIN : Usize).val = 20 := by
    unfold fictionet_proto_ip.ipv4.HEADER_MIN; rfl
  have hhops : message.HOPS = 64#u8 := by unfold message.HOPS; rfl
  have hpicmp : fictionet_proto_ip.ip.protocol.ICMP = 1#u8 := by
    unfold fictionet_proto_ip.ip.protocol.ICMP; rfl
  unfold message.answer_echo
  step as ⟨b1, hb1⟩
  have hb1_eq : b1 = Wire.byte (byte p.val 1) := by
    rw [byte_eq_getElem (by omega), ← hb1, Wire.byte_val_self]
  simp only [lift, Std.bind_ok]
  step with RouterProofs.Effect.Options.quad_spec p 12#usize (by scalar_tac) as ⟨a, ha⟩
  step with Ipv4Write.write_spec p _ (by omega) hmax as ⟨_, p1, _, hp1_len,
    t1, t0, i1, i0, f1, f0, c0, c1, S, D, hp1_val, ht_eq, hi_eq, hf_eq, hS_len, hD_len,
    hS_be, hD_be, hc_eq⟩
  step as ⟨msg, back, hmsg, hmsg_len, hback⟩
  have hmsg_eq : msg.val = p.val.drop 20 := by
    rw [hmsg, hp1_val, hh4]
    have hhdr_len : (Ipv4Encode.hdrList 69#u8 b1 t1 t0 i1 i0 f1 f0 message.HOPS
        fictionet_proto_ip.ip.protocol.ICMP c0 c1 S D []).length = 20 := by
      simp [Ipv4Encode.hdrList, hS_len, hD_len]
    rw [List.drop_left' hhdr_len]
  have hmsg8 : 8 ≤ msg.length := by omega
  step as ⟨msg1, hmsg1⟩
  have hmsg1_len : msg1.length = msg.length := by
    show msg1.val.length = msg.val.length; rw [hmsg1, Slice.set_val_eq, List.length_set]
  step as ⟨msg2, hmsg2⟩
  have hmsg2_len : msg2.length = msg.length := by
    show msg2.val.length = msg.val.length; rw [hmsg2, Slice.set_val_eq, List.length_set]; exact hmsg1_len
  step with icmp4_seal_holds msg2 (by omega) as ⟨_, msg3, _, hmsg3_len, hmsg3_holds, hmsg3_bytes⟩
  have hp'_len : (back msg3).length = p.length := by
    show (back msg3).val.length = p.val.length
    rw [hback, List.length_setSlice!]; exact hp1_len
  have hhdr_len : (Ipv4Encode.hdrList 69#u8 b1 t1 t0 i1 i0 f1 f0 message.HOPS
      fictionet_proto_ip.ip.protocol.ICMP c0 c1 S D []).length = 20 := by
    simp [Ipv4Encode.hdrList, hS_len, hD_len]
  have hp'_val : (back msg3).val =
      Ipv4Encode.hdrList 69#u8 b1 t1 t0 i1 i0 f1 f0 message.HOPS
        fictionet_proto_ip.ip.protocol.ICMP c0 c1 S D [] ++ msg3.val := by
    rw [hback, hh4, hp1_val]
    have hmin : min msg3.val.length
        ((Ipv4Encode.hdrList 69#u8 b1 t1 t0 i1 i0 f1 f0 message.HOPS
          fictionet_proto_ip.ip.protocol.ICMP c0 c1 S D [] ++ p.val.drop 20).length - 20) =
        msg3.val.length := by
      rw [List.length_append, hhdr_len, List.length_drop]
      show min msg3.length (20 + (p.length - 20) - 20) = msg3.length; omega
    have hpre : (Ipv4Encode.hdrList 69#u8 b1 t1 t0 i1 i0 f1 f0 message.HOPS
        fictionet_proto_ip.ip.protocol.ICMP c0 c1 S D [] ++ p.val.drop 20).take 20 =
        Ipv4Encode.hdrList 69#u8 b1 t1 t0 i1 i0 f1 f0 message.HOPS
          fictionet_proto_ip.ip.protocol.ICMP c0 c1 S D [] := by
      rw [List.take_append_of_le_length (le_of_eq hhdr_len.symm), List.take_of_length_le (le_of_eq hhdr_len)]
    have hdrop : (Ipv4Encode.hdrList 69#u8 b1 t1 t0 i1 i0 f1 f0 message.HOPS
        fictionet_proto_ip.ip.protocol.ICMP c0 c1 S D [] ++ p.val.drop 20).drop (20 + msg3.val.length) = [] := by
      apply List.eq_nil_of_length_eq_zero
      rw [List.length_drop, List.length_append, hhdr_len, List.length_drop]
      show 20 + (p.length - 20) - (20 + msg3.length) = 0; omega
    simp only [List.setSlice!, hmin, List.take_length, hpre, hdrop, List.append_nil]
  have hmsg3_shape : msg3.val = [0#u8, 0#u8] ++ [msg3.val[2]!, msg3.val[3]!] ++
      part p.val 24 4 ++ p.val.drop 28 := by
    have hshape := slice_set_0_1_echo (m := msg.val) (by show 8 ≤ msg.length; omega) 0#u8
      (by show msg3.length = msg.length; omega)
      (fun i hi h2 h3 => by
        have hb := hmsg3_bytes i (by change i < msg.length at hi; omega) h2 h3
        rw [hb, hmsg2, Slice.set_val_eq, hmsg1, Slice.set_val_eq]; rfl)
    have hp24 : part msg.val 4 4 = part p.val 24 4 := by
      rw [hmsg_eq]; unfold part; rw [List.drop_drop]
    have hd28 : msg.val.drop 8 = p.val.drop 28 := by
      rw [hmsg_eq, List.drop_drop]
    rw [hp24, hd28] at hshape
    exact hshape
  have hS_eq : S = me.val := by
    rw [four_bytes_of_beNat hS_len hS_be, CodecMeaning.u32_from_be_bytes]
    conv_rhs => rw [← Wire.beBytes_beNat me.val, show me.val.length = 4 from me.property]
  have hD_eq : D = source p.val := by
    rw [four_bytes_of_beNat hD_len hD_be, CodecMeaning.u32_from_be_bytes]
    have ha_src : a.val = source p.val := by
      simp only [source, hv4, ↓reduceIte]
      rw [ha]
      have hlen4 : (part p.val 12 4).length = 4 := by
        simp [part, List.length_take, List.length_drop]; omega
      apply List.ext_getElem (by simp [hlen4])
      intro k hk1 _
      have hk4 : k < 4 := by simp at hk1; exact hk1
      simp only [part, List.getElem_take, List.getElem_drop]
      match k, hk4 with
      | 0, _ => simp [getElem!_pos p.val 12 (by show 12 < p.length; omega)]
      | 1, _ => simp [getElem!_pos p.val 13 (by show 13 < p.length; omega)]
      | 2, _ => simp [getElem!_pos p.val 14 (by show 14 < p.length; omega)]
      | 3, _ => simp [getElem!_pos p.val 15 (by show 15 < p.length; omega)]
      | _ + 4, h => exact absurd h (by omega)
    rw [ha_src]
    have hsrc4 : (source p.val).length = 4 := by rw [← ha_src]; exact a.property
    conv_rhs => rw [← Wire.beBytes_beNat (source p.val), hsrc4]
  have ht_be : [t1, t0] = Wire.beBytes 2 (20 + msg3.val.length) :=
    two_bytes_eq_beBytes2 (by
      have hml : 20 + msg3.val.length = p.length := by show 20 + msg3.length = p.length; omega
      rw [ht_eq, hml, Nat.mod_eq_of_lt (by omega)])
  have hi_be : [i1, i0] = Wire.beBytes 2 (numbered + 1) :=
    two_bytes_eq_beBytes2 (by rw [hi_eq, hid])
  have hf_00 : [f1, f0] = [0#u8, 0#u8] := by
    simp only [Bool.false_eq_true, ↓reduceIte] at hf_eq
    have h1 : f1.val < 256 := f1.hBounds
    have h2 : f0.val < 256 := f0.hBounds
    have h0v : (0#u8 : U8).val = 0 := rfl
    simp only [List.cons.injEq, and_true]
    exact ⟨UScalar.eq_of_val_eq (by rw [h0v]; omega), UScalar.eq_of_val_eq (by rw [h0v]; omega)⟩
  have hhdr_holds : Holds (Ipv4Encode.hdrList 69#u8 b1 t1 t0 i1 i0 f1 f0 message.HOPS
      fictionet_proto_ip.ip.protocol.ICMP c0 c1 S D []) := by
    have hsplit : Ipv4Encode.hdrList 69#u8 b1 t1 t0 i1 i0 f1 f0 message.HOPS
        fictionet_proto_ip.ip.protocol.ICMP c0 c1 S D [] =
        [69#u8, b1, t1, t0, i1, i0, f1, f0, message.HOPS, fictionet_proto_ip.ip.protocol.ICMP] ++
        [c0, c1] ++ (S ++ D) := by
      simp [Ipv4Encode.hdrList]
    have hsplit0 : Ipv4Encode.hdrList 69#u8 b1 t1 t0 i1 i0 f1 f0 message.HOPS
        fictionet_proto_ip.ip.protocol.ICMP 0#u8 0#u8 S D [] =
        [69#u8, b1, t1, t0, i1, i0, f1, f0, message.HOPS, fictionet_proto_ip.ip.protocol.ICMP] ++
        [0#u8, 0#u8] ++ (S ++ D) := by
      simp [Ipv4Encode.hdrList]
    rw [hsplit]
    apply holds_of_internetChecksum (by simp)
    rw [← hsplit0]
    exact hc_eq
  refine ⟨hp'_len, msg3.val, ⟨[msg3.val[2]!, msg3.val[3]!], rfl, hmsg3_shape, hmsg3_holds⟩,
    [c0, c1], Ipv4Encode.hdrList 69#u8 b1 t1 t0 i1 i0 f1 f0 message.HOPS
      fictionet_proto_ip.ip.protocol.ICMP c0 c1 S D [], rfl, hhdr_holds, hp'_val, ?_⟩
  unfold Ipv4Encode.hdrList
  rw [hhops, hpicmp, hb1_eq, hS_eq, hD_eq, List.append_nil]
  have hcons : [69#u8, Wire.byte (byte p.val 1), t1, t0, i1, i0, f1, f0, 64#u8, 1#u8, c0, c1] =
      [0x45#u8, Wire.byte (byte p.val 1)] ++ [t1, t0] ++ [i1, i0] ++ [f1, f0] ++ [64#u8, 1#u8] ++ [c0, c1] := rfl
  rw [hcons, ht_be, hi_be, hf_00]
  simp only [List.append_assoc, List.cons_append, List.nil_append]

theorem answer_echo_v6_semantic (p : Slice U8) (me : Array U8 16#usize)
    (identification : U16)
    (hnot4 : ¬ IsV4 p.val) (hv6 : byte p.val 0 / 16 = 6)
    (h48 : 48 ≤ p.length) (hmax : p.length ≤ 65575) :
    message.answer_echo p (.V6 me) identification ⦃ p' =>
      p'.length = p.length ∧
      ∃ msg, Icmp true 129 0 (part p.val 44 4) (p.val.drop 48) me.val (source p.val) msg ∧
        p'.val = header6 (pair p.val 0 / 16 % 256) msg.length 64 me.val (source p.val) ++ msg ⦄ := by
  have hpv : p.val.length = p.length := rfl
  have hh6 : (fictionet_proto_ip.ipv6.HEADER : Usize).val = 40 := by
    unfold fictionet_proto_ip.ipv6.HEADER; rfl
  have hhops : (message.HOPS : U8).val = 64 := by unfold message.HOPS; rfl
  unfold message.answer_echo
  let cfg : FictionetSpec.Ip.Ipv6Config := ⟨fun _ => false, fun _ => false, fun _ => 0⟩
  step with Ipv6Write.ipv6_fixed_read cfg p as ⟨o, ho⟩
  cases o with
  | none =>
    exfalso
    rcases ho with ⟨hlen, _⟩ | ⟨_, herr⟩
    · simp at hlen; omega
    · simp only [FictionetSpec.Ip.Ipv6HasError, FictionetSpec.Ip.v6Version,
        Ipv6Write.byteAt_w p.val 0 (by show 0 < p.length; omega),
        ← byte_eq_getElem! (by show 0 < p.length; omega), hv6] at herr
      exact herr.2 rfl
  | some h =>
    obtain ⟨_, _, _, _, _, hsrc_eq, _⟩ := ho
    simp only [lift, Std.bind_ok]
    step as ⟨b0, hb0⟩
    step as ⟨i1, hi1, _⟩
    step as ⟨b1, hb1⟩
    step as ⟨i3, hi3, _⟩
    have htc_val : (i1 ||| i3).val = pair p.val 0 / 16 % 256 := by
      have hb0_lt : b0.val < 256 := b0.hBounds
      have hb1_lt : b1.val < 256 := b1.hBounds
      have hu8_size : U8.size = 256 := by simp [U8.size, U8.numBits]
      have hi1_v : i1.val = (b0.val % 16) * 16 := by
        rw [hi1, Nat.shiftLeft_eq, hu8_size]; omega
      have hi3_v : i3.val = b1.val / 16 := by
        rw [hi3, Nat.shiftRight_eq_div_pow]
      have hlor : i1.val ||| i3.val = i1.val + i3.val :=
        Ipv6Write.lor_eq_add i1.val i3.val 4 (by rw [hi1_v]; omega) (by rw [hi3_v]; omega)
      rw [UScalar.val_or, hlor, hi1_v, hi3_v]
      unfold pair
      rw [byte_eq_getElem (by show 0 < p.length; omega),
        byte_eq_getElem (by show 1 < p.length; omega), ← hb0, ← hb1]
      omega
    rw [outgoing_exact (core.num.U128.from_be_bytes me) h.source message.HOPS, Std.bind_ok]
    step with ipv6_write_header6 p (i1 ||| i3) message.HOPS (core.num.U128.from_be_bytes me) h.source
      (by omega) (by omega) as ⟨_, p1, _, hp1_len, hp1_val⟩
    step as ⟨msg, back, hmsg, hmsg_len, hback⟩
    have hme_bytes : Wire.beBytes 16 (core.num.U128.from_be_bytes me).val = me.val := by
      rw [CodecMeaning.u128_from_be_bytes]
      conv_rhs => rw [← Wire.beBytes_beNat me.val, show me.val.length = 16 from me.property]
    have hsrc_bytes : Wire.beBytes 16 h.source.val = source p.val := by
      simp only [source, hnot4, ↓reduceIte]
      rw [hsrc_eq, FictionetSpec.Ip.v6Src, beNat_spec_eq_wire p.val 8 16 (by show 8 + 16 ≤ p.length; omega)]
      have hp16 : (part p.val 8 16).length = 16 := by
        simp [part, List.length_take, List.length_drop]; omega
      conv_rhs => rw [← Wire.beBytes_beNat (part p.val 8 16), hp16]
    have hhdr6_len : (header6 (i1 ||| i3).val (p.length - 40) message.HOPS.val
        (Wire.beBytes 16 (core.num.U128.from_be_bytes me).val)
        (Wire.beBytes 16 h.source.val)).length = 40 := by
      simp [header6, Wire.length_beBytes]
    have hmsg_eq : msg.val = p.val.drop 40 := by
      rw [hmsg, hp1_val, hh6, List.drop_left' hhdr6_len]
    step as ⟨msg1, hmsg1⟩
    have hmsg1_len : msg1.length = msg.length := by
      show msg1.val.length = msg.val.length; rw [hmsg1, Slice.set_val_eq, List.length_set]
    step as ⟨msg2, hmsg2⟩
    have hmsg2_len : msg2.length = msg.length := by
      show msg2.val.length = msg.val.length; rw [hmsg2, Slice.set_val_eq, List.length_set]; exact hmsg1_len
    step with icmp6_seal_holds (core.num.U128.from_be_bytes me) h.source msg2 (by omega)
      as ⟨_, msg3, _, hmsg3_len, hmsg3_holds, hmsg3_bytes⟩
    have hp'_len : (back msg3).length = p.length := by
      show (back msg3).val.length = p.val.length
      rw [hback, List.length_setSlice!]; exact hp1_len
    have hp'_val : (back msg3).val =
        header6 (pair p.val 0 / 16 % 256) msg3.val.length 64 me.val (source p.val) ++ msg3.val := by
      rw [hback, hh6, hp1_val]
      have hmin : min msg3.val.length
          ((header6 (i1 ||| i3).val (p.length - 40) message.HOPS.val
            (Wire.beBytes 16 (core.num.U128.from_be_bytes me).val) (Wire.beBytes 16 h.source.val) ++
            p.val.drop 40).length - 40) = msg3.val.length := by
        rw [List.length_append, hhdr6_len, List.length_drop]
        show min msg3.length (40 + (p.length - 40) - 40) = msg3.length; omega
      have hpre : (header6 (i1 ||| i3).val (p.length - 40) message.HOPS.val
          (Wire.beBytes 16 (core.num.U128.from_be_bytes me).val) (Wire.beBytes 16 h.source.val) ++
          p.val.drop 40).take 40 =
          header6 (i1 ||| i3).val (p.length - 40) message.HOPS.val
            (Wire.beBytes 16 (core.num.U128.from_be_bytes me).val) (Wire.beBytes 16 h.source.val) := by
        rw [List.take_append_of_le_length (le_of_eq hhdr6_len.symm), List.take_of_length_le (le_of_eq hhdr6_len)]
      have hdrop : (header6 (i1 ||| i3).val (p.length - 40) message.HOPS.val
          (Wire.beBytes 16 (core.num.U128.from_be_bytes me).val) (Wire.beBytes 16 h.source.val) ++
          p.val.drop 40).drop (40 + msg3.val.length) = [] := by
        apply List.eq_nil_of_length_eq_zero
        rw [List.length_drop, List.length_append, hhdr6_len, List.length_drop]
        show 40 + (p.length - 40) - (40 + msg3.length) = 0; omega
      have hml : msg3.val.length = p.length - 40 := by show msg3.length = _; omega
      simp only [List.setSlice!, hmin, List.take_length, hpre, hdrop, List.append_nil]
      rw [htc_val, hhops, hme_bytes, hsrc_bytes, hml]
    have hmsg3_shape : msg3.val = [Wire.byte 129, Wire.byte 0] ++ [msg3.val[2]!, msg3.val[3]!] ++
        part p.val 44 4 ++ p.val.drop 48 := by
      have hshape := slice_set_0_1_echo (m := msg.val) (by show 8 ≤ msg.length; omega) 129#u8
        (by show msg3.length = msg.length; omega)
        (fun i hi h2 h3 => by
          have hb := hmsg3_bytes i (by change i < msg.length at hi; omega) h2 h3
          rw [hb, hmsg2, Slice.set_val_eq, hmsg1, Slice.set_val_eq]; rfl)
      have hp44 : part msg.val 4 4 = part p.val 44 4 := by
        rw [hmsg_eq]; unfold part; rw [List.drop_drop]
      have hd48 : msg.val.drop 8 = p.val.drop 48 := by
        rw [hmsg_eq, List.drop_drop]
      rw [hp44, hd48] at hshape
      exact hshape
    rw [hme_bytes, hsrc_bytes] at hmsg3_holds
    refine ⟨hp'_len, msg3.val, ⟨[msg3.val[2]!, msg3.val[3]!], rfl, hmsg3_shape, hmsg3_holds⟩, hp'_val⟩

/-- Combined `View.Replies` postcondition for `message.answer_echo` on a packet
recognized by `header.is_echo_request`. -/
theorem answer_echo_replies {R : Type} (v : View R) (k : Kept) (p : Slice U8)
    (seen : header.Seen) (me : fictionet_core.addresses.Address) (identification : U16)
    (hp : p.val = k.octets) (hseen : SeenSpec p seen)
    (hecho : header.is_echo_request seen = ok true)
    (hans : v.AnswersEcho k (addrOctets me))
    (hfam : (addrOctets me).length = (source k.octets).length)
    (hid : identification.val = (v.numbered + 1) % 65536)
    (hwhole : Whole p.val) :
    message.answer_echo p me identification ⦃ p' =>
      p'.length = p.length ∧ v.Replies k p'.val ⦄ := by
  have hoct : seen.octets.val = p.val := seenSpec_octets_eq_of_whole hseen hwhole
  have hreq := is_echo_request_semantic hseen
  rw [hecho, WP.spec_ok] at hreq
  have hreq' := hreq rfl
  cases me with
  | V4 me4 =>
    have hv4 : IsV4 k.octets := by
      by_contra hnot4
      have hsrc16 : (source k.octets).length = 16 := by
        simp only [source, hnot4, ↓reduceIte, part, List.length_take, List.length_drop]
        have hw := hwhole
        rw [hp, Whole] at hw
        simp only [hnot4, ↓reduceIte] at hw
        omega
      rw [addrOctets_len_v4] at hfam
      omega
    have hv4p : IsV4 p.val := hp.symm ▸ hv4
    have hv4s : IsV4 seen.octets.val := hoct.symm ▸ hv4p
    simp only [hv4s, ↓reduceIte] at hreq'
    obtain ⟨h28s, hhl20, hb9, hb20⟩ := hreq'
    have h28 : 28 ≤ p.length := by show 28 ≤ p.val.length; rw [← hoct]; exact h28s
    have hmax : p.length ≤ 65535 := by
      have hw := hwhole; simp only [Whole, hv4p, ↓reduceIte] at hw
      have hlt2 : byte p.val 2 < 256 := (p.val.getD 2 0#u8).hBounds
      have hlt3 : byte p.val (2 + 1) < 256 := (p.val.getD 3 0#u8).hBounds
      unfold pair at hw; show p.val.length ≤ 65535; omega
    apply WP.spec_mono (answer_echo_v4_semantic p me4 identification v.numbered hv4p h28 hmax hid)
    rintro p' ⟨hlen, msg, hicmp, sum, hdr, hsum, hholds, hp'eq, hhdreq⟩
    refine ⟨hlen, me4.val, msg, hans, hfam, ?_⟩
    simp only [hv4, ↓reduceIte]
    rw [← hp, ← hoct]
    exact ⟨hhl20, hb9, hb20, by rw [hoct]; exact hicmp, sum, hdr, hsum, hholds, hp'eq, by rw [hoct]; exact hhdreq⟩
  | V6 me6 =>
    have hnot4 : ¬ IsV4 k.octets := by
      intro hv4
      have hsrc4 : (source k.octets).length = 4 := by
        simp only [source, hv4, ↓reduceIte, part, List.length_take, List.length_drop]
        have hw := hwhole
        rw [hp, Whole] at hw
        simp only [hv4, ↓reduceIte] at hw
        omega
      rw [addrOctets_len_v6] at hfam
      omega
    have hnot4p : ¬ IsV4 p.val := hp.symm ▸ hnot4
    have hnot4s : ¬ IsV4 seen.octets.val := hoct.symm ▸ hnot4p
    simp only [hnot4s, ↓reduceIte] at hreq'
    obtain ⟨h48s, hb6, hb40⟩ := hreq'
    have h48 : 48 ≤ p.length := by show 48 ≤ p.val.length; rw [← hoct]; exact h48s
    have hw := hwhole
    simp only [Whole, hnot4p, ↓reduceIte] at hw
    have hmax : p.length ≤ 65575 := by
      have hlt4 : byte p.val 4 < 256 := (p.val.getD 4 0#u8).hBounds
      have hlt5 : byte p.val (4 + 1) < 256 := (p.val.getD 5 0#u8).hBounds
      unfold pair at hw; show p.val.length ≤ 65575; omega
    apply WP.spec_mono (answer_echo_v6_semantic p me6 identification hnot4p hw.1 h48 hmax)
    rintro p' ⟨hlen, msg, hicmp, hp'eq⟩
    refine ⟨hlen, me6.val, msg, hans, hfam, ?_⟩
    simp only [hnot4, ↓reduceIte]
    rw [← hp, ← hoct]
    exact ⟨hb6, hb40, by rw [hoct]; exact hicmp, by rw [hoct]; exact hp'eq⟩

end RouterProofs.Contained.Messages
