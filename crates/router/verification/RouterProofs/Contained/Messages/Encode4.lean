import RouterAcceptance.Messages
import FictionetRouter.Groups.message_write4
import FictionetRouter.Groups.message_message4
import FictionetRouter.Groups.message_unreachable4
import FictionetProtoIp.Groups.icmp_encode_v4
import Ipv4Write
import IcmpWrite
import IcmpChecksum
import IpLayer.Lemmas.Wire
import RouterProofs.Effect.Message.IcmpEncode4
import Library
import RouterProofs.Contained.Packets.Kinds
import RouterProofs.Contained.Messages.Encode6
import RouterProofs.Effect.Message.Write
import CodecMeaning.Checksum.Folding

/-! # IPv4 ICMP error and Redirect encoding (`message.write4`)

Refines `message.write4`, `icmp.encode_v4`, and `ipv4.write` to the exact byte
and checksum specifications `RouterAccept.Icmp false` and `RouterAccept.View.Packet4`. -/

open Aeneas Aeneas.Std Result fictionet_router RouterAccept

set_option autoImplicit false

namespace RouterProofs.Contained.Messages

/-! ## One's-complement checksum sealing and byte-packing helpers -/

private theorem beBytes2_eq (n : Nat) :
    Wire.beBytes 2 n = [Wire.byte (n / 256), Wire.byte n] := by
  simp [Wire.beBytes]

private theorem beBytes2_mod (n : Nat) :
    Wire.beBytes 2 (n % 65536) = Wire.beBytes 2 n := by
  simp only [beBytes2_eq, Wire.byte, List.cons.injEq, and_true]
  constructor
  · apply UScalar.eq_of_val_eq
    change (n % 65536 / 256) % 256 = (n / 256) % 256
    omega
  · apply UScalar.eq_of_val_eq
    change (n % 65536) % 256 = n % 256
    omega

private theorem pair_to_beBytes2 (hi lo : U8) (n : Nat)
    (h : hi.val * 256 + lo.val = n) :
    [hi, lo] = Wire.beBytes 2 n := by
  have hhi : hi.val < 256 := hi.hBounds
  have hlo : lo.val < 256 := lo.hBounds
  rw [beBytes2_eq]
  simp only [List.cons.injEq, and_true]
  constructor
  · apply UScalar.eq_of_val_eq
    change hi.val = (n / 256) % 256
    omega
  · apply UScalar.eq_of_val_eq
    change lo.val = n % 256
    omega

private theorem toWire_ipWire (l : List U8) :
    FictionetSpec.Ip.toWire (IpLayerWire.wire l) = l := by
  unfold IpLayerWire.wire
  exact IcmpChecksum.toWire_wire l

private theorem beBytes4_of_beNat (S : List U8) (n : U32) (hlen : S.length = 4)
    (hnat : FictionetSpec.Ip.beNat (IpLayerWire.wire S) 0 4 = n.val) :
    S = Wire.beBytes 4 n.val := by
  have h1 := IpLayerWire.beNat_of_wire_length (IpLayerWire.wire S) 4 (by simp [IpLayerWire.wire, hlen])
  rw [hnat, IcmpChecksum.natBytes_wire] at h1
  have h2 := congrArg FictionetSpec.Ip.toWire h1
  rw [IcmpChecksum.toWire_wire, toWire_ipWire] at h2
  exact h2.symm

private theorem words16_append_even : ∀ (a b : Octets), a.length % 2 = 0 →
    Wire.words16 (a ++ b) = Wire.words16 a ++ Wire.words16 b
  | [], _, _ => rfl
  | [_], _, h => by simp at h
  | x :: y :: rest, b, h => by
    simp only [List.cons_append, Wire.words16]
    exact congrArg _ (words16_append_even rest b (by simp at h; omega))

/-- Sealing an even-aligned zeroed 16-bit checksum slot with `Wire.internetChecksum`
yields `Wire.onesSum = 65535` (`Holds`). -/
theorem onesSum_seal (pre post : Octets) (heven : pre.length % 2 = 0) :
    let z := pre ++ [0#u8, 0#u8] ++ post
    Holds (pre ++ Wire.beBytes 2 (Wire.internetChecksum z) ++ post) := by
  intro z
  have hfold_z : Wire.onesSum z =
      if (Wire.words16 z).sum = 0 then 0 else ((Wire.words16 z).sum - 1) % 65535 + 1 :=
    Wire.foldCarries_eq (Wire.words16 z).sum
  have hcs_lt : Wire.internetChecksum z < 65536 := by
    unfold Wire.internetChecksum; omega
  have hsum_z : (Wire.words16 z).sum = (Wire.words16 pre).sum + (Wire.words16 post).sum := by
    dsimp only [z]
    rw [List.append_assoc, words16_append_even pre _ heven, List.sum_append]
    simp [Wire.words16]
  have hsum_s : (Wire.words16 (pre ++ Wire.beBytes 2 (Wire.internetChecksum z) ++ post)).sum =
      (Wire.words16 z).sum + Wire.internetChecksum z := by
    rw [List.append_assoc, words16_append_even pre _ heven, List.sum_append, beBytes2_eq]
    simp only [List.cons_append, List.nil_append, Wire.words16, List.sum_cons, hsum_z]
    have hhi : (Wire.byte (Wire.internetChecksum z / 256)).val = Wire.internetChecksum z / 256 := by
      change (Wire.internetChecksum z / 256) % 256 = _; omega
    have hlo : (Wire.byte (Wire.internetChecksum z)).val = Wire.internetChecksum z % 256 := rfl
    rw [hhi, hlo]; omega
  unfold Holds Wire.onesSum
  rw [Wire.foldCarries_eq, hsum_s]
  unfold Wire.internetChecksum
  by_cases hS : (Wire.words16 z).sum = 0
  · have hones0 : Wire.onesSum z = 0 := by rw [hfold_z, ite_eq_left hS]
    rw [hS, hones0]
    decide
  · have honesPos : Wire.onesSum z = ((Wire.words16 z).sum - 1) % 65535 + 1 := by
      rw [hfold_z, ite_eq_right hS]
    rw [honesPos]
    have hne : (Wire.words16 z).sum + (65535 - (((Wire.words16 z).sum - 1) % 65535 + 1)) ≠ 0 := by omega
    rw [ite_eq_right hne]
    omega

/-- Any byte list equal to `withChecksum` at an even offset satisfies `Holds`. -/
theorem holds_of_withChecksum (m : Octets) (off : Nat) (heven : off % 2 = 0)
    (hle : off + 2 ≤ m.length)
    (h : IpLayerWire.wire m = FictionetSpec.Ip.withChecksum (IpLayerWire.wire m) off) :
    Holds m := by
  have htake : (m.take off).length = off := List.length_take_of_le (by omega)
  have hz : FictionetSpec.Ip.toWire (FictionetSpec.Ip.overwrite (IpLayerWire.wire m) off [0, 0]) =
      m.take off ++ [0#u8, 0#u8] ++ m.drop (off + 2) := by
    have h0 : ([0, 0] : List UInt8) =
        List.map (fun (x : U8) => UInt8.ofBitVec (UScalar.bv x)) [0#u8, 0#u8] := rfl
    change FictionetSpec.Ip.toWire
      (FictionetSpec.Ip.overwrite (List.map (fun (x : U8) => UInt8.ofBitVec (UScalar.bv x)) m) off [0, 0]) = _
    rw [h0, IcmpChecksum.overwrite_wire, IcmpChecksum.toWire_wire]
    rfl
  have hm : m = m.take off ++
      Wire.beBytes 2 (Wire.internetChecksum (m.take off ++ [0#u8, 0#u8] ++ m.drop (off + 2))) ++
      m.drop (off + 2) := by
    have h1 := congrArg FictionetSpec.Ip.toWire h
    rw [toWire_ipWire] at h1
    unfold FictionetSpec.Ip.withChecksum at h1
    dsimp only at h1
    rw [hz, IcmpChecksum.natBytes_wire] at h1
    have hov : FictionetSpec.Ip.overwrite (IpLayerWire.wire m) off [0, 0] =
        List.map (fun (x : U8) => UInt8.ofBitVec (UScalar.bv x))
          (m.take off ++ [0#u8, 0#u8] ++ m.drop (off + 2)) := by
      have h0 : ([0, 0] : List UInt8) =
          List.map (fun (x : U8) => UInt8.ofBitVec (UScalar.bv x)) [0#u8, 0#u8] := rfl
      change FictionetSpec.Ip.overwrite
        (List.map (fun (x : U8) => UInt8.ofBitVec (UScalar.bv x)) m) off [0, 0] = _
      rw [h0, IcmpChecksum.overwrite_wire]
      rfl
    rw [hov, IcmpChecksum.overwrite_wire, IcmpChecksum.toWire_wire] at h1
    unfold Ipv4Write.wr at h1
    have ht1 : (m.take off ++ [0#u8, 0#u8] ++ m.drop (off + 2)).take off = m.take off := by
      rw [List.append_assoc, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    have hd1 : (m.take off ++ [0#u8, 0#u8] ++ m.drop (off + 2)).drop
        (off + (Wire.beBytes 2
          (Wire.internetChecksum (m.take off ++ [0#u8, 0#u8] ++ m.drop (off + 2)))).length) =
        m.drop (off + 2) := by
      have hbl : (Wire.beBytes 2
          (Wire.internetChecksum (m.take off ++ [0#u8, 0#u8] ++ m.drop (off + 2)))).length = 2 :=
        Wire.length_beBytes 2 _
      rw [hbl]
      exact List.drop_left' (by simp [htake])
    rw [ht1, hd1] at h1
    exact h1
  rw [hm]
  exact onesSum_seal (m.take off) (m.drop (off + 2)) (by rw [htake]; exact heven)

/-! ## `ipv4.write` -> `View.Packet4` -/

/-- Whenever `ipv4.write` succeeds with `dont_fragment = false`, `ttl = 64`, `protocol = 1`,
and `identification = (v.numbered + 1) % 65536`, the result satisfies `View.Packet4`. -/
theorem ipv4_write_packet4 {R : Type} (v : View R) (out out' : Slice U8)
    (o : fictionet_proto_ip.ipv4.Outgoing)
    (hrun : fictionet_proto_ip.ipv4.write out o = ok (true, out'))
    (hdf : o.dont_fragment = false) (httl : o.ttl = 64#u8) (hproto : o.protocol = 1#u8)
    (hid : o.identification.val = (v.numbered + 1) % 65536) :
    20 ≤ out.length ∧ out.length ≤ 65535 ∧ out'.length = out.length ∧
    v.Packet4 o.tos.val (Wire.beBytes 4 o.source.val) (Wire.beBytes 4 o.destination.val)
      (out.val.drop 20) out'.val := by
  have hbounds : 20 ≤ out.length ∧ out.length ≤ 65535 := by
    by_contra hnot
    have hf := Ipv4Write.write_false out o hnot
    have := (Prod.mk.inj (Library.ok_inj (hrun.symm.trans hf))).1
    cases this
  obtain ⟨⟨_, r⟩, hok, _, hrlen, t1, t0, i1, i0, f1, f0, c0, c1, S, D,
    hrval, ht, hi, hf, hSlen, hDlen, hSnat, hDnat, hcs⟩ :=
    Library.ok_of_spec (Ipv4Write.write_spec out o hbounds.1 hbounds.2)
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj (hrun.symm.trans hok))
  have hS : S = Wire.beBytes 4 o.source.val := beBytes4_of_beNat S o.source hSlen hSnat
  have hD : D = Wire.beBytes 4 o.destination.val := beBytes4_of_beNat D o.destination hDlen hDnat
  have htEq : [t1, t0] = Wire.beBytes 2 (20 + (out.val.drop 20).length) := by
    apply pair_to_beBytes2
    have hlen : out.val.length = out.length := rfl
    rw [List.length_drop, hlen, ht]
    exact (Nat.add_sub_of_le hbounds.1).symm
  have hiEq : [i1, i0] = Wire.beBytes 2 (v.numbered + 1) := by
    rw [← beBytes2_mod (v.numbered + 1), ← hid]
    exact pair_to_beBytes2 i1 i0 o.identification.val hi
  have hfEq : [f1, f0] = [0#u8, 0#u8] := by
    rw [hdf] at hf; simp only [Bool.false_eq_true, ↓reduceIte] at hf
    have ⟨hf1z, hf0z⟩ := Nat.eq_zero_of_add_eq_zero hf
    have hf1 : f1.val = 0 := (Nat.mul_eq_zero.mp hf1z).resolve_right (by decide)
    simp only [List.cons.injEq, and_true]
    exact ⟨UScalar.eq_of_val_eq hf1, UScalar.eq_of_val_eq hf0z⟩
  have hcsEq : [c0, c1] = Wire.beBytes 2 (Wire.internetChecksum
      (Ipv4Encode.hdrList 69#u8 o.tos t1 t0 i1 i0 f1 f0 o.ttl o.protocol 0#u8 0#u8 S D [])) :=
    pair_to_beBytes2 c0 c1 _ hcs
  have hholds : Holds (Ipv4Encode.hdrList 69#u8 o.tos t1 t0 i1 i0 f1 f0 o.ttl o.protocol c0 c1 S D []) := by
    have hpre : [69#u8, o.tos, t1, t0, i1, i0, f1, f0, o.ttl, o.protocol].length % 2 = 0 := by simp
    have hs := onesSum_seal [69#u8, o.tos, t1, t0, i1, i0, f1, f0, o.ttl, o.protocol] (S ++ D) hpre
    have h1 : [69#u8, o.tos, t1, t0, i1, i0, f1, f0, o.ttl, o.protocol] ++ [0#u8, 0#u8] ++ (S ++ D) =
        Ipv4Encode.hdrList 69#u8 o.tos t1 t0 i1 i0 f1 f0 o.ttl o.protocol 0#u8 0#u8 S D [] := by
      simp [Ipv4Encode.hdrList]
    have h2 : [69#u8, o.tos, t1, t0, i1, i0, f1, f0, o.ttl, o.protocol] ++ [c0, c1] ++ (S ++ D) =
        Ipv4Encode.hdrList 69#u8 o.tos t1 t0 i1 i0 f1 f0 o.ttl o.protocol c0 c1 S D [] := by
      simp [Ipv4Encode.hdrList]
    rw [← h2, hcsEq, ← h1]
    exact hs
  have htos : Wire.byte o.tos.val = o.tos := by
    apply UScalar.eq_of_val_eq; change o.tos.val % 256 = o.tos.val; exact Nat.mod_eq_of_lt o.tos.hBounds
  refine ⟨hbounds.1, hbounds.2, hrlen, [c0, c1],
    Ipv4Encode.hdrList 69#u8 o.tos t1 t0 i1 i0 f1 f0 o.ttl o.protocol c0 c1 S D [],
    rfl, hholds, hrval, ?_⟩
  have hf1 : f1 = 0#u8 := (List.cons.inj hfEq).1
  have hf0 : f0 = 0#u8 := (List.cons.inj (List.cons.inj hfEq).2).1
  rw [Ipv4Encode.hdrList, List.append_nil, httl, hproto, hS, hD, htos, ← htEq, ← hiEq, hf1, hf0]
  simp only [List.cons_append, List.nil_append]

/-! ## `icmp.encode_v4` -> `Icmp false` -/

/-- Exact byte layout and checksum validity when `icmp.encode_v4` succeeds on an
8-byte-header IPv4 ICMP message whose buffer size is `8 + quote.length`. -/
theorem icmp_encode_v4_ok_spec (m : fictionet_proto_ip.icmp.Message) (quote body : Slice U8)
    (k c : U8)
    (hkc : fictionet_proto_ip.icmp.kind_and_code m = ok (.V4, k, c))
    (hsl : fictionet_proto_ip.icmp.sent_length m = ok (.Ok 8#usize))
    (hlen : body.length = 8 + quote.length) :
    fictionet_proto_ip.icmp.encode_v4 m quote body ⦃ res =>
      res.2.length = body.length ∧
      ∀ total, res.1 = .Ok total →
        ∃ sum, sum.length = 2 ∧
          res.2.val = [k, c] ++ sum ++ IcmpWrite.fieldsOf m ++ quote.val ∧
          Holds res.2.val ⦄ := by
  unfold fictionet_proto_ip.icmp.encode_v4
  simp only [hkc, bind_ok, uncurry_apply_pair]
  obtain ⟨r, hr⟩ : ∃ r, fictionet_proto_ip.icmp.check_sent_code .V4 k c = ok r := by
    unfold fictionet_proto_ip.icmp.check_sent_code
    dsimp only; split <;> (try split) <;> simp
  rw [hr, bind_ok]
  cases r with
  | Err _ =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_tc_ok, bind_ok, WP.spec_ok]
    exact ⟨trivial, fun _ h => by cases h⟩
  | Ok _ =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    obtain ⟨r1, hr1⟩ : ∃ r1, fictionet_proto_ip.icmp.check_next_hop_mtu m = ok r1 := by
      unfold fictionet_proto_ip.icmp.check_next_hop_mtu
      split <;> (try split) <;> (try split) <;> simp
    rw [hr1, bind_ok]
    cases r1 with
    | Err _ =>
      simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, bind_tc_ok, bind_ok, WP.spec_ok]
      exact ⟨trivial, fun _ h => by cases h⟩
    | Ok _ =>
      simp only [bind_ok, hsl]
      have hvd : ∃ b, fictionet_proto_ip.icmp.valid_v4_data m quote = ok b := by
        obtain ⟨res, hres, _⟩ := Library.ok_of_spec (Effect.Message.icmp_encode_v4_spec m quote body)
        unfold fictionet_proto_ip.icmp.encode_v4 at hres
        simp only [hkc, hr, hr1, hsl, core.result.Result.Insts.CoreOpsTry.branch,
          bind_ok, uncurry_apply_pair] at hres
        obtain ⟨b, hb, _⟩ := Library.bind_ok_inv hres
        exact ⟨b, hb⟩
      obtain ⟨bv, hbv⟩ := hvd
      rw [hbv, bind_ok]
      cases bv with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
        exact ⟨trivial, fun _ h => by cases h⟩
      | true =>
        simp only [↓reduceIte]
        have hnotlt : ¬ (Slice.len body < 8#usize) := by scalar_tac
        rw [ite_eq_right hnotlt]
        step as ⟨i3, hi3⟩
        have hnotgt : ¬ (Slice.len quote > i3) := by scalar_tac
        rw [ite_eq_right hnotgt]
        have hmax : body.length ≤ Usize.max := body.property
        step as ⟨total, htotal⟩
        have htot_eq : total.val = body.length := by scalar_tac
        step as ⟨s, back, _, hsls, hback⟩
        step with IcmpWrite.write_ok_cases { checksum := 0#u16, message := m } s
          as ⟨r3, s1, hr3⟩
        cases r3 with
        | Err _ =>
          simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from, bind_tc_ok, bind_ok, WP.spec_ok]
          refine ⟨?_, fun _ h => by cases h⟩
          show (back s1).val.length = body.val.length
          rw [hback]; simp [List.length_setSlice!]
        | Ok val1 =>
          simp only [bind_ok]
          obtain ⟨_, k', c', hkc', _, _, hsl', hflen, _, hs1_len, hs1_val⟩ := hr3
          have hkEq := Prod.mk.inj (Library.ok_inj (hkc.symm.trans hkc'))
          obtain ⟨_, hkEq'⟩ := hkEq
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hkEq'
          have hval1 : val1 = 8#usize := by
            have h := Library.ok_inj (hsl'.symm.trans hsl)
            cases h; rfl
          subst hval1
          have hfl4 : (IcmpWrite.fieldsOf m).length = 4 := by
            have h8 : (8#usize : Usize).val = 8 := rfl; omega
          have hback_s1 : (back s1).val = s1.val := by
            have hl : s1.val.length = body.val.length := by
              change s1.length = body.length; omega
            rw [hback, Ipv4Write.setSlice_wr _ _ 0 (by omega), Ipv4Write.wr, List.take_zero,
              List.nil_append, Nat.zero_add, hl, List.drop_length, List.append_nil]
          have hblen1 : (back s1).length = body.length := by
            show (back s1).val.length = body.length; rw [hback_s1]; change s1.length = _; omega
          step as ⟨s2, back1, _, hsl2, hback1⟩
          step with core.slice.Slice.copy_from_slice.step_spec _ s2 quote
            (by scalar_tac) as ⟨s3, hs3⟩
          have hmid_val : (back1 s3).val = [k, c, 0#u8, 0#u8] ++ IcmpWrite.fieldsOf m ++ quote.val := by
            have h8 : (8#usize : Usize).val = 8 := rfl
            have h0b : Wire.byte 0 = 0#u8 := rfl
            have hpre8 : ([k, c, 0#u8, 0#u8] ++ IcmpWrite.fieldsOf m).length = 8 := by simp [hfl4]
            have hs1_eq : s1.val = ([k, c, 0#u8, 0#u8] ++ IcmpWrite.fieldsOf m) ++ s.val.drop 8 := by
              have hcs0 : Wire.beBytes 2 0 = [0#u8, 0#u8] := by
                rw [beBytes2_eq]; exact congrArg₂ (fun a b => [a, b]) h0b h0b
              rw [hcs0, h8] at hs1_val
              simpa [List.append_assoc] using hs1_val
            rw [hback1, Slice.setSlice!_val, hs3, hback_s1,
              Ipv4Write.setSlice_wr _ _ 8 (by change 8 + quote.length ≤ s1.length; omega),
              Ipv4Write.wr, hs1_eq, List.take_append_of_le_length (by omega),
              List.take_of_length_le (by omega)]
            have hql : quote.val.length = quote.length := rfl
            have htot_s1 : (([k, c, 0#u8, 0#u8] ++ IcmpWrite.fieldsOf m) ++ s.val.drop 8).length =
                8 + quote.val.length := by
              rw [← hs1_eq]; change s1.length = 8 + quote.val.length; omega
            rw [List.drop_eq_nil_iff.mpr (by omega), List.append_nil]
          have hblen2 : (back1 s3).length = body.length := by
            show (back1 s3).val.length = body.length
            rw [hmid_val]
            have hql : quote.val.length = quote.length := rfl
            simp only [List.length_append, List.length_cons, List.length_nil, hfl4, hql]
            omega
          step as ⟨s4, back2, hs4, hsl4, hback2⟩
          step with IcmpChecksum.icmp4_seal s4 as ⟨_, s5, hs5_len, _, hs5_seal⟩
          have hs4_eq : s4.val = [k, c, 0#u8, 0#u8] ++ IcmpWrite.fieldsOf m ++ quote.val := by
            rw [hs4, List.slice, Nat.sub_zero, List.drop_zero, htot_eq,
              List.take_of_length_le (by change (back1 s3).length ≤ body.length; omega)]
            exact hmid_val
          obtain ⟨_, hwc, hother⟩ := hs5_seal (by omega)
          have hb2_eq : (back2 s5).val = s5.val := by
            have hl5 : s5.val.length = (back1 s3).val.length := by
              change s5.length = (back1 s3).length; omega
            rw [hback2, Ipv4Write.setSlice_wr _ _ 0 (by omega), Ipv4Write.wr, List.take_zero,
              List.nil_append, Nat.zero_add, hl5, List.drop_length, List.append_nil]
          have hlen_out : (back2 s5).length = body.length := by
            show (back2 s5).val.length = body.length; rw [hb2_eq]; change s5.length = _; omega
          have hholds : Holds s5.val :=
            holds_of_withChecksum s5.val 2 rfl (by change 2 + 2 ≤ s5.length; omega) hwc
          have hs5_lenv : s5.val.length = s4.val.length := hs5_len
          have hs5_byte : ∀ i, i ≠ 2 → i ≠ 3 → (hi : i < s4.val.length) →
              s5.val[i]'(hs5_lenv.symm ▸ hi) = s4.val[i]'hi := by
            intro i h2' h3' hi
            have hb := hother i h2' h3'
            unfold FictionetSpec.Ip.byteAt at hb
            rw [List.getElem?_map, List.getElem?_map,
              List.getElem?_eq_getElem (hs5_lenv.symm ▸ hi), List.getElem?_eq_getElem hi] at hb
            simp only [Option.map_some, Option.getD_some] at hb
            exact UScalar.eq_of_val_eq hb
          have hs5_eq : s5.val = [k, c] ++ [s5.val[2]'(by change 2 < s5.length; omega),
              s5.val[3]'(by change 3 < s5.length; omega)] ++ IcmpWrite.fieldsOf m ++ quote.val := by
            apply List.ext_getElem
            · calc s5.val.length = s4.val.length := hs5_lenv
                _ = ([k, c, 0#u8, 0#u8] ++ IcmpWrite.fieldsOf m ++ quote.val).length :=
                  congrArg List.length hs4_eq
                _ = _ := by simp [hfl4]
            · intro i hi1 _
              have hi4 : i < s4.val.length := hs5_lenv ▸ hi1
              by_cases h2' : i = 2
              · subst h2'; rfl
              · by_cases h3' : i = 3
                · subst h3'; rfl
                · rw [hs5_byte i h2' h3' hi4]
                  have h4e : s4.val[i]'hi4 =
                      ([k, c, 0#u8, 0#u8] ++ IcmpWrite.fieldsOf m ++ quote.val)[i]'(hs4_eq ▸ hi4) := by
                    simp only [hs4_eq]
                  rw [h4e]
                  match i with
                  | 0 => rfl
                  | 1 => rfl
                  | 2 => exact absurd rfl h2'
                  | 3 => exact absurd rfl h3'
                  | _ + 4 =>
                    simp only [List.cons_append, List.nil_append, List.getElem_cons_succ]
          refine ⟨hlen_out, fun _ _ => ⟨[s5.val[2]'(by change 2 < s5.length; omega),
              s5.val[3]'(by change 3 < s5.length; omega)], rfl, ?_, ?_⟩⟩
          · rw [hb2_eq]; exact hs5_eq
          · rw [hb2_eq]; exact hholds

/-! ## `message.message4` and `message.write4` -> `Icmp false` + `View.Packet4` -/

/-- `(type, code, rest)` written by `message.message4` for an IPv4 report. -/
def report4Fields : message.Report → Nat × Nat × Octets
  | .NoRoute => (3, 0, Wire.beBytes 4 0)
  | .OutOfHops => (11, 0, Wire.beBytes 4 0)
  | .NoAnswer => (3, 1, Wire.beBytes 4 0)
  | .StaysOnLink => (3, 0, Wire.beBytes 4 0)
  | .TooBig mtu => (3, 4, Wire.beBytes 4 (min mtu.val 65535))
  | .RouteFailed => (3, 5, Wire.beBytes 4 0)
  | .Wrong pointer => (12, 0, [pointer, 0#u8, 0#u8, 0#u8])
  | .OffRoute => (12, 0, [16#u8, 0#u8, 0#u8, 0#u8])
  | .Refused => (3, 13, Wire.beBytes 4 0)
  | .Redirect n =>
    match n.address with
    | .V4 gw => (5, 1, gw.val)
    | .V6 _ => (3, 0, Wire.beBytes 4 0)

private theorem beBytes4_byte_shift (p : U8) :
    Wire.beBytes 4 (p.val * 2 ^ 24) = [p, 0#u8, 0#u8, 0#u8] := by
  have hp : p.val < 256 := p.hBounds
  have h0 : (0#u8 : U8).val = 0 := rfl
  have h1 : (2 : Nat) ^ 24 = 16777216 := rfl
  have h2 : (256 : Nat) ^ 3 = 16777216 := rfl
  have h3 : (256 : Nat) ^ 2 = 65536 := rfl
  have h4 : (256 : Nat) ^ 1 = 256 := rfl
  have h5 : (256 : Nat) ^ 0 = 1 := rfl
  simp only [Wire.beBytes, List.cons.injEq, and_true]
  refine ⟨UScalar.eq_of_val_eq (by rw [Wire.byte_val, h1, h2]; omega),
    UScalar.eq_of_val_eq (by rw [Wire.byte_val, h0, h1, h3]; omega),
    UScalar.eq_of_val_eq (by rw [Wire.byte_val, h0, h1, h4]; omega),
    UScalar.eq_of_val_eq (by rw [Wire.byte_val, h0, h1, h5]; omega)⟩

theorem message4_fields (report : message.Report) :
    message.message4 report ⦃ m =>
      fictionet_proto_ip.icmp.kind_and_code m =
        ok (.V4, Wire.byte (report4Fields report).1, Wire.byte (report4Fields report).2.1) ∧
      fictionet_proto_ip.icmp.sent_length m = ok (.Ok 8#usize) ∧
      IcmpWrite.fieldsOf m = (report4Fields report).2.2 ⦄ := by
  unfold message.message4
  cases report with
  | NoRoute =>
    dsimp only; unfold message.unreachable4; simp only [WP.spec_ok]; exact ⟨rfl, rfl, rfl⟩
  | OutOfHops =>
    dsimp only; simp only [WP.spec_ok]; exact ⟨rfl, rfl, rfl⟩
  | NoAnswer =>
    dsimp only; unfold message.unreachable4; simp only [WP.spec_ok]; exact ⟨rfl, rfl, rfl⟩
  | StaysOnLink =>
    dsimp only; unfold message.unreachable4; simp only [WP.spec_ok]; exact ⟨rfl, rfl, rfl⟩
  | TooBig mtu =>
    dsimp only
    by_cases hgt : mtu > 65535#u32
    · rw [ite_eq_left hgt]; simp only [WP.spec_ok]
      have hm : min mtu.val 65535 = 65535 := by scalar_tac
      exact ⟨rfl, rfl, by simp [IcmpWrite.fieldsOf, report4Fields, hm]⟩
    · rw [ite_eq_right hgt]; simp only [lift, bind_ok, WP.spec_ok]
      have hcast : (UScalar.cast .U16 mtu : U16).val = min mtu.val 65535 := by scalar_tac
      exact ⟨rfl, rfl, by simp [IcmpWrite.fieldsOf, report4Fields, hcast]⟩
  | RouteFailed =>
    dsimp only; unfold message.unreachable4; simp only [WP.spec_ok]; exact ⟨rfl, rfl, rfl⟩
  | Wrong pointer =>
    dsimp only; simp only [WP.spec_ok]
    exact ⟨rfl, rfl, beBytes4_byte_shift pointer⟩
  | OffRoute =>
    dsimp only; simp only [WP.spec_ok]
    exact ⟨rfl, rfl, beBytes4_byte_shift 16#u8⟩
  | Refused =>
    dsimp only; unfold message.unreachable4; simp only [WP.spec_ok]; exact ⟨rfl, rfl, rfl⟩
  | Redirect n =>
    dsimp only
    cases hna : n.address with
    | V4 gw =>
      dsimp only; simp only [WP.spec_ok, report4Fields, hna]
      exact ⟨rfl, rfl, rfl⟩
    | V6 _ =>
      dsimp only; unfold message.unreachable4; simp only [WP.spec_ok, report4Fields, hna]
      exact ⟨rfl, rfl, rfl⟩

private theorem tos_u8_val (b : U8) :
    ((b &&& 30#u8) ||| 192#u8).val = b.val % 32 / 2 * 2 + 192 := by
  have h1 : (b &&& 30#u8).val = b.val % 32 / 2 * 2 := by
    rw [UScalar.val_and]
    change b.val &&& 30 = b.val % 32 / 2 * 2
    rw [show (30 : Nat) = (2 ^ 5 - 1) &&& 30 by decide, ← Nat.and_assoc,
      Nat.and_two_pow_sub_one_eq_mod]
    have h32 : ∀ x < 32, x &&& 30 = x / 2 * 2 := by decide
    exact h32 (b.val % 32) (Nat.mod_lt _ (by decide))
  rw [UScalar.val_or, h1]
  have : ∀ x < 32, x ||| 192 = x + 192 := by decide
  exact this (b.val % 32 / 2 * 2) (by omega)

/-- `WP.spec` form of `message.write4`: whenever it returns `true`, `out'` is a valid
IPv4 packet (`View.Packet4`) carrying an `Icmp false` message with the exact fields
of `report4Fields report` and the quoted prefix `octets.val.take (out.length - 28)`. -/
theorem write4_packet4_icmp_spec {R : Type} (v : View R)
    (octets : Slice U8) (report : message.Report) (src dst : U32) (id : U16) (out : Slice U8)
    (hoct : 2 ≤ octets.length) (h28 : 28 ≤ out.length) (hquote : out.length - 28 ≤ octets.length)
    (hid : id.val = (v.numbered + 1) % 65536) :
    message.write4 octets report (src, dst) id out ⦃ res =>
      res.2.length = out.length ∧
      (res.1 = true →
        out.length ≤ 65535 ∧
        ∃ msg,
          Icmp false (report4Fields report).1 (report4Fields report).2.1 (report4Fields report).2.2
            (octets.val.take (out.length - 28)) (Wire.beBytes 4 src.val) (Wire.beBytes 4 dst.val) msg ∧
          v.Packet4 (byte octets.val 1 % 32 / 2 * 2 + 192)
            (Wire.beBytes 4 src.val) (Wire.beBytes 4 dst.val) msg res.2.val) ⦄ := by
  have hh : (fictionet_proto_ip.ipv4.HEADER_MIN : Usize).val = 20 := by
    unfold fictionet_proto_ip.ipv4.HEADER_MIN; rfl
  have he : (message.ERROR : Usize).val = 8 := by unfold message.ERROR; rfl
  have hHops : message.HOPS = 64#u8 := by unfold message.HOPS; rfl
  have hIcmp : fictionet_proto_ip.ip.protocol.ICMP = 1#u8 := by
    unfold fictionet_proto_ip.ip.protocol.ICMP; rfl
  unfold message.write4
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  step as ⟨quote, hqv, _⟩
  step as ⟨body, back, _, hbl, hback⟩
  step with message4_fields report as ⟨m, hkc, hsl, hfields⟩
  have hleno : (Slice.len out).val = out.length := Slice.len_val out
  have hqval : quote.val = octets.val.take (out.length - 28) := by
    rw [hqv, List.slice, Nat.sub_zero, List.drop_zero]
    congr 1; omega
  have hqlen : quote.length = out.length - 28 := by
    show quote.val.length = _
    have hoctv : octets.val.length = octets.length := rfl
    rw [hqval, List.length_take_of_le (by omega)]
  have hblen0 : body.length = out.length - 20 := by
    rw [hbl, hh]
  step with icmp_encode_v4_ok_spec m quote body
      (Wire.byte (report4Fields report).1) (Wire.byte (report4Fields report).2.1)
      hkc hsl (by rw [hblen0, hqlen]; omega) as ⟨r, body1, hbl1, hbody1⟩
  cases r with
  | Err _ =>
    simp only [WP.spec_ok]
    refine ⟨?_, fun h => by cases h⟩
    show (back body1).val.length = out.val.length
    rw [hback]; simp [List.length_setSlice!]
  | Ok total =>
    obtain ⟨sum, hsumLen, hbody1Val, hbody1Holds⟩ := hbody1 total rfl
    have hout1Len : (back body1).length = out.length := by
      show (back body1).val.length = out.val.length
      rw [hback]; simp [List.length_setSlice!]
    have hout1Drop : (back body1).val.drop 20 = body1.val := by
      have houtv : out.val.length = out.length := rfl
      have hblv : body1.val.length = out.length - 20 := by
        change body1.length = out.length - 20; omega
      have ht20 : (out.val.take 20).length = 20 := List.length_take_of_le (by omega)
      have hdrop : out.val.drop (20 + body1.val.length) = [] :=
        List.drop_eq_nil_iff.mpr (by omega)
      rw [hback, hh, Ipv4Write.setSlice_wr _ _ 20 (by omega), Ipv4Write.wr,
        hdrop, List.append_nil]
      exact List.drop_left' ht20
    step as ⟨b1, hb1⟩
    simp only [lift, bind_ok]
    have hb1v : b1.val = byte octets.val 1 := by
      have hoctv : octets.val.length = octets.length := rfl
      simp only [hb1, byte, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by omega : 1 < octets.val.length), Option.getD_some]
    by_cases hmax : out.length ≤ 65535
    · obtain ⟨⟨fl, out'⟩, hok, hpost⟩ := Library.ok_of_spec
        (Ipv4Write.write_spec (back body1)
          { tos := (b1 &&& 30#u8) ||| 192#u8, identification := id, dont_fragment := false,
            ttl := message.HOPS, protocol := fictionet_proto_ip.ip.protocol.ICMP,
            source := src, destination := dst }
          (by rw [hout1Len]; omega) (by rw [hout1Len]; exact hmax))
      rw [hok, WP.spec_ok]
      have hfl : fl = true := hpost.1
      subst hfl
      obtain ⟨_, _, hout'Len, hpkt⟩ := ipv4_write_packet4 v (back body1) out' _ hok rfl hHops hIcmp hid
      rw [hout1Len] at hout'Len
      rw [hout1Drop] at hpkt
      have htosEq : ((b1 &&& 30#u8) ||| 192#u8).val = byte octets.val 1 % 32 / 2 * 2 + 192 := by
        rw [tos_u8_val, hb1v]
      rw [htosEq] at hpkt
      refine ⟨hout'Len, fun _ => ⟨hmax, body1.val, ?_, hpkt⟩⟩
      refine ⟨sum, hsumLen, ?_, hbody1Holds⟩
      rw [hbody1Val, hfields, hqval]
    · have hf := Ipv4Write.write_false (back body1)
        { tos := (b1 &&& 30#u8) ||| 192#u8, identification := id, dont_fragment := false,
          ttl := message.HOPS, protocol := fictionet_proto_ip.ip.protocol.ICMP,
          source := src, destination := dst }
        (by rw [hout1Len]; omega)
      rw [hf, WP.spec_ok]
      exact ⟨hout1Len, fun h => by cases h⟩


section ReportSection
open RouterProofs.Contained.Packets

private theorem array_setSlice_take (out : Array U8 1280#usize) (s1 : Slice U8) (len : Usize)
    (hsl : s1.length = len.val) (hlen : len.val ≤ 1280) :
    (out.val.setSlice! 0 s1.val).take len.val = s1.val := by
  have hsl' : s1.val.length = len.val := hsl
  have hout : out.val.length = 1280 := out.property
  have hmin : min s1.val.length (out.val.length - 0) = len.val := by omega
  simp only [List.setSlice!, List.take_zero, List.nil_append, Nat.zero_add, hmin]
  rw [List.take_of_length_le (le_of_eq hsl'),
    List.take_append_of_le_length (le_of_eq hsl'.symm), List.take_of_length_le (le_of_eq hsl')]

private theorem write6_error_branch {R : Type} (v : View R) (k : Kept)
    (octets : Slice U8) (report : message.Report)
    (src dst : Array U8 16#usize) (out : Array U8 1280#usize)
    (hnot4 : ¬ IsV4 k.octets) (hoct_eq : octets.val = k.octets)
    (hown : v.Own src.val (source k.octets))
    (hdst_eq : dst.val = source k.octets)
    (herr6 : v.Error6 k (report6Fields report).1 (report6Fields report).2.1 (report6Fields report).2.2) :
    (do
      let before ← fictionet_proto_ip.ipv6.HEADER + message.ERROR
      let i := Slice.len octets
      let i1 ← message.LONGEST6 - before
      let i2 ← message.quoted i i1
      let len ← before + i2
      let (s, index_mut_back) ←
        core.array.Array.index_mut (core.ops.index.IndexMutSlice
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) out
          { «end» := len }
      let (b, s1) ← message.write6 octets report
        (core.num.U128.from_be_bytes src) (core.num.U128.from_be_bytes dst) s
      let o ← message.written b len
      ok (o, index_mut_back s1)) ⦃ res =>
      ∀ len, res.1 = some len → len.val ≤ 1280 ∧ v.TellsError k (res.2.val.take len.val) ⦄ := by
  have hh : (fictionet_proto_ip.ipv6.HEADER : Usize).val = 40 := by
    unfold fictionet_proto_ip.ipv6.HEADER; rfl
  have he : (message.ERROR : Usize).val = 8 := by unfold message.ERROR; rfl
  have hl6 : (message.LONGEST6 : Usize).val = 1280 := by unfold message.LONGEST6; rfl
  step as ⟨before, hbefore⟩
  step as ⟨i1, hi1⟩
  step with RouterProofs.Effect.Message.quoted_spec (Slice.len octets) i1 as ⟨i2, hi2⟩
  step as ⟨len, hlen⟩
  step as ⟨s, back, _, hsl, hback⟩
  step with write6_semantic octets report
      (core.num.U128.from_be_bytes src) (core.num.U128.from_be_bytes dst) s
      (by omega) (by omega) (by scalar_tac)
    as ⟨b, s1, hb_true, hs1_len, hs1_le, quote, msg, hq_pre, _, hbody⟩
  step with RouterProofs.Effect.Message.written_spec b len as ⟨o, ho⟩
  intro n hn
  rw [ho, hb_true] at hn
  simp only [↓reduceIte, Option.some.injEq] at hn
  subst hn
  have htake : (back s1).val.take len.val = s1.val := by
    rw [hback]
    exact array_setSlice_take out s1 len (hs1_len.trans hsl) (by omega)
  have hsrc_be : Wire.beBytes 16 (core.num.U128.from_be_bytes src).val = src.val := by
    rw [CodecMeaning.u128_from_be_bytes]
    conv_rhs => rw [← Wire.beBytes_beNat src.val, show src.val.length = 16 from src.property]
  have hdst_be : Wire.beBytes 16 (core.num.U128.from_be_bytes dst).val = source k.octets := by
    rw [CodecMeaning.u128_from_be_bytes, ← hdst_eq]
    conv_rhs => rw [← Wire.beBytes_beNat dst.val, show dst.val.length = 16 from dst.property]
  rcases hrf : report6Fields report with ⟨ty, co, rest⟩
  rw [hrf] at hbody herr6
  obtain ⟨hicmp, hs1_val⟩ := hbody
  refine ⟨by omega, ?_⟩
  rw [htake]
  refine ⟨src.val, ty, co, rest, quote, msg, hown, hoct_eq ▸ hq_pre, ?_⟩
  simp only [hnot4, ↓reduceIte]
  rw [hsrc_be, hdst_be] at hicmp hs1_val
  exact ⟨herr6, hicmp, hs1_le, hs1_val⟩

/-- `message.write` for any non-Redirect report produces a valid `View.TellsError`
packet whenever it returns `some len`. -/
theorem message_write_error_spec {R : Type} (v : View R) (k : Kept)
    (octets : Slice U8) (report : message.Report)
    (srcAddr dstAddr : fictionet_core.addresses.Address)
    (mtu : Usize) (identification : U16) (out : Array U8 1280#usize)
    (hnot_redir : ∀ n, report ≠ .Redirect n)
    (hoct_eq : octets.val = k.octets) (hoct2 : 2 ≤ octets.length)
    (hown : v.Own (addrOctets srcAddr) (source k.octets))
    (hdst_eq : addrOctets dstAddr = source k.octets)
    (hfam : IsV4 k.octets ↔ (addrOctets dstAddr).length = 4)
    (hid : IsV4 k.octets → identification.val = (v.numbered + 1) % 65536)
    (herr4 : IsV4 k.octets →
      v.Error4 k (report4Fields report).1 (report4Fields report).2.1 (report4Fields report).2.2)
    (herr6 : ¬ IsV4 k.octets →
      v.Error6 k (report6Fields report).1 (report6Fields report).2.1 (report6Fields report).2.2) :
    message.write octets report (srcAddr, dstAddr) mtu identification out ⦃ res =>
      ∀ len, res.1 = some len → len.val ≤ 1280 ∧ v.TellsError k (res.2.val.take len.val) ⦄ := by
  have hh4 : (fictionet_proto_ip.ipv4.HEADER_MIN : Usize).val = 20 := by
    unfold fictionet_proto_ip.ipv4.HEADER_MIN; rfl
  have he : (message.ERROR : Usize).val = 8 := by unfold message.ERROR; rfl
  have hl4 : (message.LONGEST4 : Usize).val = 576 := by unfold message.LONGEST4; rfl
  unfold message.write
  cases srcAddr with
  | V4 src =>
    cases dstAddr with
    | V6 _ => simp [WP.spec_ok]
    | V4 dst =>
      have hv4 : IsV4 k.octets := hfam.mpr (addrOctets_len_v4 dst)
      step as ⟨before, hbefore⟩
      step with RouterProofs.Effect.Message.quoted_spec mtu message.LONGEST4 as ⟨longest, hlongest⟩
      simp only [lift, Std.bind_ok]
      have hsat : (core.num.Usize.saturating_sub longest before).val = longest.val - before.val :=
        Library.usize_saturating_sub_val longest before
      step with RouterProofs.Effect.Message.quoted_spec (Slice.len octets)
          (core.num.Usize.saturating_sub longest before) as ⟨i2, hi2⟩
      have hi2_le : i2.val ≤ 548 ∧ i2.val ≤ octets.length := by constructor <;> scalar_tac
      step as ⟨len, hlen⟩
      step as ⟨s, back, _, hsl, hback⟩
      step with write4_packet4_icmp_spec v octets report
          (core.num.U32.from_be_bytes src) (core.num.U32.from_be_bytes dst)
          identification s hoct2 (by omega) (by omega) (hid hv4)
        as ⟨b, s1, hs1_len, hs1_ok⟩
      step with RouterProofs.Effect.Message.written_spec b len as ⟨o, ho⟩
      intro n hn
      rw [ho] at hn
      cases hb : b with
      | false => simp [hb] at hn
      | true =>
        simp only [hb, ↓reduceIte, Option.some.injEq] at hn
        subst hn
        obtain ⟨_, msg, hicmp, hpkt4⟩ := hs1_ok hb
        have htake : (back s1).val.take len.val = s1.val := by
          rw [hback]
          exact array_setSlice_take out s1 len (hs1_len.trans hsl) (by omega)
        have hsrc_be : Wire.beBytes 4 (core.num.U32.from_be_bytes src).val = src.val := by
          rw [CodecMeaning.u32_from_be_bytes]
          conv_rhs => rw [← Wire.beBytes_beNat src.val, show src.val.length = 4 from src.property]
        have hdst_be : Wire.beBytes 4 (core.num.U32.from_be_bytes dst).val = source k.octets := by
          rw [CodecMeaning.u32_from_be_bytes]
          have hd : dst.val = source k.octets := hdst_eq
          rw [← hd]
          conv_rhs => rw [← Wire.beBytes_beNat dst.val, show dst.val.length = 4 from dst.property]
        refine ⟨by omega, ?_⟩
        rw [htake]
        refine ⟨src.val, (report4Fields report).1, (report4Fields report).2.1,
          (report4Fields report).2.2, octets.val.take (s.length - 28), msg,
          hown, hoct_eq ▸ List.take_prefix _ _, ?_⟩
        simp only [hv4, ↓reduceIte]
        rw [hsrc_be, hdst_be] at hicmp hpkt4
        have hs1_576 : s1.val.length ≤ 576 := by show s1.length ≤ 576; omega
        have htos : byte octets.val 1 % 32 / 2 * 2 + 192 = tos k := by
          rw [tos, hoct_eq]
        rw [htos] at hpkt4
        exact ⟨herr4 hv4, hicmp, hs1_576, hpkt4⟩
  | V6 src =>
    cases dstAddr with
    | V4 _ => simp [WP.spec_ok]
    | V6 dst =>
      have hnot4 : ¬ IsV4 k.octets := by
        intro h4
        have := hfam.mp h4
        rw [addrOctets_len_v6] at this; omega
      simp only [lift, Std.bind_ok]
      cases report with
      | NoRoute => exact write6_error_branch v k octets .NoRoute src dst out hnot4 hoct_eq hown hdst_eq (herr6 hnot4)
      | OutOfHops => exact write6_error_branch v k octets .OutOfHops src dst out hnot4 hoct_eq hown hdst_eq (herr6 hnot4)
      | NoAnswer => exact write6_error_branch v k octets .NoAnswer src dst out hnot4 hoct_eq hown hdst_eq (herr6 hnot4)
      | StaysOnLink => exact write6_error_branch v k octets .StaysOnLink src dst out hnot4 hoct_eq hown hdst_eq (herr6 hnot4)
      | TooBig m => exact write6_error_branch v k octets (.TooBig m) src dst out hnot4 hoct_eq hown hdst_eq (herr6 hnot4)
      | RouteFailed => exact write6_error_branch v k octets .RouteFailed src dst out hnot4 hoct_eq hown hdst_eq (herr6 hnot4)
      | Wrong p => exact write6_error_branch v k octets (.Wrong p) src dst out hnot4 hoct_eq hown hdst_eq (herr6 hnot4)
      | OffRoute => exact write6_error_branch v k octets .OffRoute src dst out hnot4 hoct_eq hown hdst_eq (herr6 hnot4)
      | Refused => exact write6_error_branch v k octets .Refused src dst out hnot4 hoct_eq hown hdst_eq (herr6 hnot4)
      | Redirect n => exact absurd rfl (hnot_redir n)

private theorem usize_and_not7_mod8 (x : Usize) :
    (x &&& ~~~ 7#usize).val ≤ x.val ∧ (x &&& ~~~ 7#usize).val % 8 = 0 := by
  have hle : (x &&& ~~~ 7#usize).val ≤ x.val := by
    rw [UScalar.val_and]; exact Nat.and_le_left
  have hnb : 3 ≤ UScalarTy.Usize.numBits := by
    cases System.Platform.numBits_eq <;> simp [UScalarTy.numBits, *]
  have hnot : (~~~ 7#usize).val = 2 ^ UScalarTy.Usize.numBits - 1 - 7 := by
    show (~~~ (7#usize).bv).toNat = _
    rw [BitVec.toNat_not]
    have h7 : (7#usize : Usize).val = 7 := by scalar_tac
    change 2 ^ UScalarTy.Usize.numBits - 1 - (7#usize).val = _
    rw [h7]
  have hpow : 2 ^ UScalarTy.Usize.numBits = 2 ^ (UScalarTy.Usize.numBits - 3) * 8 := by
    rw [show (8 : Nat) = 2 ^ 3 from rfl, ← Nat.pow_add, Nat.sub_add_cancel hnb]
  have hpos : 1 ≤ 2 ^ (UScalarTy.Usize.numBits - 3) := Nat.one_le_pow _ _ (by decide)
  have hdiv : (~~~ 7#usize).val % 8 = 0 := by omega
  have hmod : (x &&& ~~~ 7#usize).val % 8 = 0 := by
    rw [UScalar.val_and]
    have ht : ∀ j < 3, (x.val &&& (~~~ 7#usize).val).testBit j = false := by
      intro j hj
      rw [Nat.testBit_and]
      have h0 : (~~~ 7#usize).val.testBit j = false := by
        rw [Nat.testBit_eq_decide_div_mod_eq]
        match j, hj with
        | 0, _ | 1, _ | 2, _ => exact decide_eq_false (by omega)
        | _ + 3, h => exact absurd h (by omega)
      rw [h0, Bool.and_false]
    have h0 := ht 0 (by decide)
    have h1 := ht 1 (by decide)
    have h2 := ht 2 (by decide)
    rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not] at h0 h1 h2
    omega
  exact ⟨hle, hmod⟩

/-- `message.write` for `.Redirect better` produces a valid `View.TellsRedirect`
packet whenever it returns `some len`. -/
theorem message_write_redirect_spec {R : Type} (v : View R) (k : Kept) (hop : rules.Hop)
    (port : Usize) (octets : Slice U8) (better : message.Neighbor)
    (srcAddr dstAddr : fictionet_core.addresses.Address)
    (mtu : Usize) (identification : U16) (out : Array U8 1280#usize)
    (hoct_eq : octets.val = k.octets) (hoct2 : 2 ≤ octets.length)
    (hown : v.Own (addrOctets srcAddr) (source k.octets))
    (hdst_eq : addrOctets dstAddr = source k.octets)
    (hsrc_port : k.source = .Port port)
    (hout_hop : Out hop port.val (addrOctets better.address))
    (hbet_len : (addrOctets better.address).length = (source k.octets).length)
    (hfam : IsV4 k.octets ↔ (addrOctets dstAddr).length = 4)
    (hid : IsV4 k.octets → identification.val = (v.numbered + 1) % 65536)
    (hll6 : ¬ IsV4 k.octets → LinkLocal (addrOctets srcAddr))
    (hmac6 : ¬ IsV4 k.octets → ∀ mac, better.hardware = some mac →
      v.Reaches port.val (addrOctets better.address) mac.val) :
    message.write octets (.Redirect better) (srcAddr, dstAddr) mtu identification out ⦃ res =>
      ∀ len, res.1 = some len → len.val ≤ 1280 ∧ v.TellsRedirect k hop (res.2.val.take len.val) ⦄ := by
  have hh4 : (fictionet_proto_ip.ipv4.HEADER_MIN : Usize).val = 20 := by
    unfold fictionet_proto_ip.ipv4.HEADER_MIN; rfl
  have hh6 : (fictionet_proto_ip.ipv6.HEADER : Usize).val = 40 := by
    unfold fictionet_proto_ip.ipv6.HEADER; rfl
  have he : (message.ERROR : Usize).val = 8 := by unfold message.ERROR; rfl
  have hr : (message.REDIRECT : Usize).val = 40 := by unfold message.REDIRECT; rfl
  have ho : (message.OPTION : Usize).val = 8 := by unfold message.OPTION; rfl
  have hl4 : (message.LONGEST4 : Usize).val = 576 := by unfold message.LONGEST4; rfl
  have hl6 : (message.LONGEST6 : Usize).val = 1280 := by unfold message.LONGEST6; rfl
  unfold message.write
  cases srcAddr with
  | V4 src =>
    cases dstAddr with
    | V6 _ => simp [WP.spec_ok]
    | V4 dst =>
      have hv4 : IsV4 k.octets := hfam.mpr (addrOctets_len_v4 dst)
      cases hba : better.address with
      | V6 gw6 =>
        exfalso
        rw [hba, addrOctets_len_v6, ← hdst_eq, addrOctets_len_v4] at hbet_len
        omega
      | V4 gw4 =>
        step as ⟨before, hbefore⟩
        step with RouterProofs.Effect.Message.quoted_spec mtu message.LONGEST4 as ⟨longest, hlongest⟩
        simp only [lift, Std.bind_ok]
        have hsat : (core.num.Usize.saturating_sub longest before).val = longest.val - before.val :=
          Library.usize_saturating_sub_val longest before
        step with RouterProofs.Effect.Message.quoted_spec (Slice.len octets)
            (core.num.Usize.saturating_sub longest before) as ⟨i2, hi2⟩
        have hi2_le : i2.val ≤ 548 ∧ i2.val ≤ octets.length := by constructor <;> scalar_tac
        step as ⟨len, hlen⟩
        step as ⟨s, back, _, hsl, hback⟩
        step with write4_packet4_icmp_spec v octets (.Redirect better)
            (core.num.U32.from_be_bytes src) (core.num.U32.from_be_bytes dst)
            identification s hoct2 (by omega) (by omega) (hid hv4)
          as ⟨b, s1, hs1_len, hs1_ok⟩
        step with RouterProofs.Effect.Message.written_spec b len as ⟨o, ho_eq⟩
        intro n hn
        rw [ho_eq] at hn
        cases hb : b with
        | false => simp [hb] at hn
        | true =>
          simp only [hb, ↓reduceIte, Option.some.injEq] at hn
          subst hn
          obtain ⟨_, msg, hicmp, hpkt4⟩ := hs1_ok hb
          have htake : (back s1).val.take len.val = s1.val := by
            rw [hback]
            exact array_setSlice_take out s1 len (hs1_len.trans hsl) (by omega)
          have hsrc_be : Wire.beBytes 4 (core.num.U32.from_be_bytes src).val = src.val := by
            rw [CodecMeaning.u32_from_be_bytes]
            conv_rhs => rw [← Wire.beBytes_beNat src.val, show src.val.length = 4 from src.property]
          have hdst_be : Wire.beBytes 4 (core.num.U32.from_be_bytes dst).val = source k.octets := by
            rw [CodecMeaning.u32_from_be_bytes]
            have hd : dst.val = source k.octets := hdst_eq
            rw [← hd]
            conv_rhs => rw [← Wire.beBytes_beNat dst.val, show dst.val.length = 4 from dst.property]
          refine ⟨by omega, ?_⟩
          rw [htake]
          refine ⟨src.val, port, gw4.val, [], octets.val.take (s.length - 28), msg,
            hown, hoct_eq ▸ List.take_prefix _ _, hsrc_port, by rw [hba] at hout_hop; exact hout_hop,
            by rw [hba] at hbet_len; exact hbet_len, ?_⟩
          simp only [hv4, ↓reduceIte]
          simp only [report4Fields, hba] at hicmp
          rw [hsrc_be, hdst_be] at hicmp hpkt4
          have htos : byte octets.val 1 % 32 / 2 * 2 + 192 = tos k := by rw [tos, hoct_eq]
          rw [htos] at hpkt4
          exact ⟨hicmp, by show s1.length ≤ 576; omega, hpkt4⟩
  | V6 src =>
    cases dstAddr with
    | V4 _ => simp [WP.spec_ok]
    | V6 dst =>
      have hnot4 : ¬ IsV4 k.octets := by
        intro h4
        have := hfam.mp h4
        rw [addrOctets_len_v6] at this; omega
      simp only [lift, Std.bind_ok]
      apply WP.spec_bind (Pₘ := fun l : Usize => l.val = if better.hardware.isSome then 8 else 0)
      · cases better.hardware with
        | none =>
          simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true,
            ↓reduceIte, WP.spec_ok]; rfl
        | some _ =>
          simp only [core.option.Option.is_some, Option.isSome_some, ↓reduceIte, WP.spec_ok, ho]
      · intro link hlink_val
        have hlink_le : link.val ≤ 8 := by
          cases hhw : better.hardware with
          | none => simp only [hhw, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hlink_val; omega
          | some _ => simp only [hhw, Option.isSome_some, ↓reduceIte] at hlink_val; omega
        step as ⟨i, hi⟩
        step as ⟨i1, hi1⟩
        step as ⟨before, hbefore⟩
        step as ⟨i3, hi3⟩
        step with RouterProofs.Effect.Message.quoted_spec (Slice.len octets) i3 as ⟨i4, hi4⟩
        obtain ⟨hi6_le, hi6_mod⟩ := usize_and_not7_mod8 i4
        have hlen_le : before.val + (i4 &&& ~~~ 7#usize).val ≤ 1280 := by omega
        step as ⟨len, hlen⟩
        step as ⟨s, back, _, hsl, hback⟩
        have hmin_s : (if better.hardware.isSome then 96 else 88) ≤ s.length := by
          cases hhw : better.hardware with
          | none => simp only [hhw, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hlink_val ⊢; omega
          | some _ => simp only [hhw, Option.isSome_some, ↓reduceIte] at hlink_val ⊢; omega
        have halign_s : (s.length - (if better.hardware.isSome then 96 else 88)) % 8 = 0 := by
          cases hhw : better.hardware with
          | none => simp only [hhw, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hlink_val ⊢; omega
          | some _ => simp only [hhw, Option.isSome_some, ↓reduceIte] at hlink_val ⊢; omega
        have hq_s : s.length - (if better.hardware.isSome then 96 else 88) ≤ octets.length := by
          have hoct_len : (Slice.len octets).val = octets.length := Slice.len_val octets
          cases hhw : better.hardware with
          | none => simp only [hhw, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hlink_val ⊢; omega
          | some _ => simp only [hhw, Option.isSome_some, ↓reduceIte] at hlink_val ⊢; omega
        step with write_redirect_semantic octets better
            (core.num.U128.from_be_bytes src) (core.num.U128.from_be_bytes dst) s
            hmin_s (by omega) halign_s hq_s as ⟨b1, s1, hs1_len, hs1_ok⟩
        step with RouterProofs.Effect.Message.written_spec b1 len as ⟨o, ho_eq⟩
        intro n hn
        rw [ho_eq] at hn
        cases hb : b1 with
        | false => simp [hb] at hn
        | true =>
          simp only [hb, ↓reduceIte, Option.some.injEq] at hn
          subst hn
          obtain ⟨target, linkOct, quote, msg, hba, _, _, hq_pre, _, hlink_eq, hicmp, hs1_le, hs1_val⟩ :=
            hs1_ok hb
          have htake : (back s1).val.take len.val = s1.val := by
            rw [hback]
            exact array_setSlice_take out s1 len (hs1_len.trans hsl) (by omega)
          have hsrc_be : Wire.beBytes 16 (core.num.U128.from_be_bytes src).val = src.val := by
            rw [CodecMeaning.u128_from_be_bytes]
            conv_rhs => rw [← Wire.beBytes_beNat src.val, show src.val.length = 16 from src.property]
          have hdst_be : Wire.beBytes 16 (core.num.U128.from_be_bytes dst).val = source k.octets := by
            rw [CodecMeaning.u128_from_be_bytes]
            have hd : dst.val = source k.octets := hdst_eq
            rw [← hd]
            conv_rhs => rw [← Wire.beBytes_beNat dst.val, show dst.val.length = 16 from dst.property]
          refine ⟨by omega, ?_⟩
          rw [htake]
          refine ⟨src.val, port, target.val, linkOct, quote, msg,
            hown, hoct_eq ▸ hq_pre, hsrc_port, by rw [hba] at hout_hop; exact hout_hop,
            by rw [hba] at hbet_len; exact hbet_len, ?_⟩
          simp only [hnot4, ↓reduceIte]
          rw [hsrc_be, hdst_be] at hicmp hs1_val
          rw [hoct_eq] at hicmp
          refine ⟨hll6 hnot4, ?_, hicmp, hs1_le, hs1_val⟩
          cases hhw : better.hardware with
          | none => left; simpa [hhw] using hlink_eq
          | some mac =>
            right
            refine ⟨mac.val, ?_, by simpa [hhw] using hlink_eq⟩
            have hr := hmac6 hnot4 mac hhw
            rw [hba] at hr
            exact hr

end ReportSection
end RouterProofs.Contained.Messages
