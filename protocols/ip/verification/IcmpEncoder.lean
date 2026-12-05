import FictionetProtoIp
import Ip.Facts.ProtoSpec
import IpCodecWire
import IcmpHeaderRfc
import IcmpChecksum
import IcmpWrite
import CodecMeaning.Checksum

/-! # ICMP and ICMPv6 encoder contracts against RFC 792, RFC 1812 and RFC 4443

* `icmp4_bad_ihl_reportable`: `icmp::reportable_v4_bad_ihl` decides the RFC 1812
  section 5.2.2 router exception (`V4BadIhlReportable`).
* `icmp4_encoder_contract`: `icmp::write`, `icmp::put16`, `icmp::valid_v4_quote`,
  `icmp::reportable_v4_bad_ihl` and `checksum::Internet` realize an encoder
  meeting `Icmp4EncoderContract` (both soundness against `Icmp4Encodes` and
  completeness for every representable `Icmp4Message`, regardless of payload
  length).
* `icmp6_encoder_contract`: `icmp::write`, `icmp::put16`, `icmp::pseudo6` and
  `checksum::Internet` realize an encoder meeting `Icmp6EncoderContract` (both
  soundness against `Icmp6Encodes` and completeness for every representable
  `Icmp6Message`, regardless of payload length). -/

open Aeneas Aeneas.Std Result
open fictionet_proto_ip fictionet_codec CodecMeaning FictionetSpec.Ip
open Ipv4Write (wr wr_length)
open IcmpChecksum (toWire_wire natBytes_wire overwrite_wire wr_same wr_append byteAt_wr pseudo pseudo_wire
  pseudo_length pseudo_mod seal_form)
open IcmpWrite (fieldsOf write_ok_cases checksum_verifies_of_withChecksum be16_eq be32_eq
  beNat_append_left beNat_append_right be16_wire_beBytes be32_wire_beBytes be16_fields be32_fields
  sent_code_v4 sent_code_v6 byteAt_lt u8_val_lt u16_val_lt u32_val_lt wire_toWire)

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace IcmpEncoder

/-- The octets of translated bytes, as the spec reads them. -/
local notation:max "wire" l:arg => List.map (fun (x : U8) => UInt8.ofBitVec (UScalar.bv x)) l

theorem ok_of_spec {α : Type} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ v, m = ok v ∧ P v := by
  cases m <;> simp_all

theorem ok_inj {α : Type} {a b : α} (h : ok a = ok b) : a = b := by
  have h1 : ok b ⦃ x => x = a ⦄ := by rw [← h, WP.spec_ok]
  rw [WP.spec_ok] at h1
  exact h1.symm

/-! ## Quoted IPv4 header validation (RFC 792, RFC 1122 3.2.2, RFC 1812 5.2.2) -/

theorem land15_val (x : U8) : (x &&& 15#u8).val = x.val % 16 := by
  rw [UScalar.val_and]
  exact Nat.and_two_pow_sub_one_eq_mod x.val 4

theorem shr4_val (x : U8) : x >>> 4#i32 ⦃ v => v.val = x.val / 16 ⦄ := by
  step as ⟨v, hv, _⟩
  rw [hv, Nat.shiftRight_eq_div_pow]

/-- `icmp::valid_v4_quote` decides whether `quote` starts with a valid quoted
IPv4 header (version 4, IHL at least 5, and at least the header's length of
octets present). -/
theorem valid_v4_quote_spec (quote : Slice U8) :
    icmp.valid_v4_quote quote ⦃ b =>
      b = true ↔
        ((wire quote.val).length ≥ 20 ∧ v4Version (wire quote.val) = 4 ∧
          v4Ihl (wire quote.val) ≥ 5 ∧ (wire quote.val).length ≥ v4HeaderLen (wire quote.val)) ⦄ := by
  have hb : (wire quote.val).length = quote.length := by simp [Slice.length]
  unfold icmp.valid_v4_quote
  dsimp only
  split
  · rename_i hlt
    rw [WP.spec_ok]; simp only [Bool.false_eq_true, false_iff, not_and]
    intro h20; scalar_tac
  rename_i h20
  have h20' : 20 ≤ quote.length := by scalar_tac
  rw [IcmpHeaderRfc.idx_lit quote 0 (IcmpHeaderRfc.small _ (by norm_num)) (by omega), bind_ok]
  have hb0 : byteAt (wire quote.val) 0 = (quote.val[0]!).val := (IcmpHeaderRfc.idx_val quote 0 (by omega)).symm
  step with shr4_val quote.val[0]! as ⟨v, hv⟩
  split
  · rename_i hne
    rw [WP.spec_ok]; simp only [Bool.false_eq_true, false_iff, not_and]
    intro _ hvers
    have hv4 : v.val = 4 := by unfold v4Version at hvers; rw [hv, ← hb0]; exact hvers
    have : v = 4#u8 := UScalar.eq_of_val_eq (by rw [hv4]; rfl)
    simp [this] at hne
  rename_i hveq
  have hv4 : v4Version (wire quote.val) = 4 := by
    unfold v4Version; rw [hb0, ← hv]
    simpa using hveq
  simp only [lift, bind_ok]
  set ihl := quote.val[0]! &&& 15#u8
  have hihl : ihl.val = v4Ihl (wire quote.val) := by
    unfold v4Ihl; rw [hb0]; exact land15_val quote.val[0]!
  split
  · rename_i hlt5
    rw [WP.spec_ok]; simp only [Bool.false_eq_true, false_iff, not_and]
    intro _ _ hge5
    have : ihl.val < 5 := by scalar_tac
    omega
  rename_i hge5
  have hge5' : 5 ≤ v4Ihl (wire quote.val) := by rw [← hihl]; scalar_tac
  have hihl_le : ihl.val ≤ 15 := by rw [hihl]; unfold v4Ihl; omega
  have hcast : (UScalar.cast UScalarTy.Usize ihl).val = ihl.val := U8.cast_Usize_val_eq ihl
  step as ⟨hl, hlv⟩
  rw [hcast] at hlv
  have hhl : hl.val = v4HeaderLen (wire quote.val) := by
    unfold v4HeaderLen; rw [← hihl, hlv]
  have hge_iff : (decide (Slice.len quote ≥ hl) = true) ↔ quote.length ≥ hl.val := by
    simp only [decide_eq_true_eq, ge_iff_le, Slice.len, UScalar.le_equiv]
    rfl
  rw [hge_iff, hhl, hb]
  constructor
  · intro hlen; exact ⟨h20', hv4, hge5', hlen⟩
  · intro ⟨_, _, _, hlen⟩; exact hlen

/-- RFC 1812 section 5.2.2: `icmp::reportable_v4_bad_ihl` decides whether
`quote` meets the router exception for reporting a Parameter Problem on IHL 4
(`V4BadIhlReportable`). -/
theorem icmp4_bad_ihl_reportable (quote : Slice U8) :
    icmp.reportable_v4_bad_ihl quote ⦃ b => b = true ↔ V4BadIhlReportable (wire quote.val) ⦄ := by
  have hb : (wire quote.val).length = quote.length := by simp [Slice.length]
  unfold icmp.reportable_v4_bad_ihl
  dsimp only
  split
  · rename_i hlt
    rw [WP.spec_ok]; simp only [Bool.false_eq_true, false_iff]
    intro hrep; have := hrep.1; scalar_tac
  rename_i h16
  have h16' : 16 ≤ quote.length := by scalar_tac
  rw [IcmpHeaderRfc.idx_lit quote 0 (IcmpHeaderRfc.small _ (by norm_num)) (by omega), bind_ok]
  have hb0 : byteAt (wire quote.val) 0 = (quote.val[0]!).val := (IcmpHeaderRfc.idx_val quote 0 (by omega)).symm
  step with shr4_val quote.val[0]! as ⟨v, hv⟩
  split
  · rename_i hne
    rw [WP.spec_ok]; simp only [Bool.false_eq_true, false_iff]
    intro hrep
    have hv4 : v.val = 4 := by have := hrep.2.1; unfold v4Version at this; rw [hv, ← hb0]; exact this
    have : v = 4#u8 := UScalar.eq_of_val_eq (by rw [hv4]; rfl)
    simp [this] at hne
  rename_i hveq
  have hv4 : v4Version (wire quote.val) = 4 := by
    unfold v4Version; rw [hb0, ← hv]
    simpa using hveq
  simp only [lift, bind_ok]
  set ihl := quote.val[0]! &&& 15#u8
  have hihl : ihl.val = v4Ihl (wire quote.val) := by
    unfold v4Ihl; rw [hb0]; exact land15_val quote.val[0]!
  split
  · rename_i hne4
    rw [WP.spec_ok]; simp only [Bool.false_eq_true, false_iff]
    intro hrep
    have hi4 : ihl.val = 4 := by rw [hihl]; exact hrep.2.2.1
    have : ihl = 4#u8 := UScalar.eq_of_val_eq (by rw [hi4]; rfl)
    simp [this] at hne4
  rename_i hieq
  have hi4 : v4Ihl (wire quote.val) = 4 := by
    rw [← hihl]
    simpa using hieq
  obtain ⟨tl, htl, htlv⟩ := IcmpHeaderRfc.be16_ok quote 2#usize (by scalar_tac)
  rw [htl, bind_ok]
  have htl' : tl.val = v4TotalLength (wire quote.val) := by
    unfold v4TotalLength; simpa using htlv
  split
  · rename_i hlt16
    rw [WP.spec_ok]; simp only [Bool.false_eq_true, false_iff]
    intro hrep
    have := hrep.2.2.2.1
    have : tl.val < 16 := by scalar_tac
    omega
  rename_i hge16
  have htl16 : 16 ≤ v4TotalLength (wire quote.val) := by rw [← htl']; scalar_tac
  step as ⟨s, hs⟩
  have hsv : s.val = quote.val.take 16 := by
    rw [hs]; simp [List.slice]
  obtain ⟨cs, hcs, hcsv⟩ := ok_of_spec (IpCodecWire.checksum_verifies s)
  rw [hcs, bind_ok, WP.spec_ok]
  have hcs_iff : (decide (cs = 0#u16) = true) ↔ cs.val = 0 := by
    simp only [decide_eq_true_eq]
    exact ⟨fun h => by rw [h]; rfl, fun h => UScalar.eq_of_val_eq (by rw [h]; rfl)⟩
  rw [hcs_iff, hcsv]
  have htake : IpCodecWire.octets s.val = (wire quote.val).take 16 := by
    unfold IpCodecWire.octets; rw [hsv, List.map_take]
  rw [htake]
  unfold V4BadIhlReportable
  constructor
  · intro hcv; exact ⟨by omega, hv4, hi4, htl16, hcv⟩
  · intro ⟨_, _, _, _, hcv⟩; exact hcv

/-! ## Prefix invariance for 60-octet IPv4 header checks -/

theorem byteAt_take (q : FictionetSpec.Ip.Bytes) (n i : Nat) (hi : i < n) :
    byteAt (q.take n) i = byteAt q i := by
  unfold byteAt
  rw [List.getElem?_take]
  simp [hi]

theorem valid_v4_quote_take60 (q : FictionetSpec.Ip.Bytes) :
    ((q.take 60).length ≥ 20 ∧ v4Version (q.take 60) = 4 ∧ v4Ihl (q.take 60) ≥ 5 ∧
      (q.take 60).length ≥ v4HeaderLen (q.take 60)) ↔
    (q.length ≥ 20 ∧ v4Version q = 4 ∧ v4Ihl q ≥ 5 ∧ q.length ≥ v4HeaderLen q) := by
  have hb0 : byteAt (q.take 60) 0 = byteAt q 0 := byteAt_take q 60 0 (by omega)
  have hihl_le : v4HeaderLen q ≤ 60 := by
    unfold v4HeaderLen v4Ihl; omega
  have hv : v4Version (q.take 60) = v4Version q := by unfold v4Version; rw [hb0]
  have hi : v4Ihl (q.take 60) = v4Ihl q := by unfold v4Ihl; rw [hb0]
  have hl : v4HeaderLen (q.take 60) = v4HeaderLen q := by unfold v4HeaderLen; rw [hi]
  rw [hv, hi, hl, List.length_take]
  omega

theorem bad_ihl_take60 (q : FictionetSpec.Ip.Bytes) :
    V4BadIhlReportable (q.take 60) ↔ V4BadIhlReportable q := by
  unfold V4BadIhlReportable
  have hb0 : byteAt (q.take 60) 0 = byteAt q 0 := byteAt_take q 60 0 (by omega)
  have hb2 : byteAt (q.take 60) 2 = byteAt q 2 := byteAt_take q 60 2 (by omega)
  have hb3 : byteAt (q.take 60) 3 = byteAt q 3 := byteAt_take q 60 3 (by omega)
  have hv : v4Version (q.take 60) = v4Version q := by unfold v4Version; rw [hb0]
  have hi : v4Ihl (q.take 60) = v4Ihl q := by unfold v4Ihl; rw [hb0]
  have htl : v4TotalLength (q.take 60) = v4TotalLength q := by
    unfold v4TotalLength; rw [be16_eq, be16_eq, hb2, hb3]
  have htk : (q.take 60).take 16 = q.take 16 := by rw [List.take_take]; rfl
  rw [hv, hi, htl, htk, List.length_take]
  constructor <;> rintro ⟨h1, h2, h3, h4, h5⟩ <;> exact ⟨by omega, h2, h3, h4, h5⟩

/-! ## Streaming checksum over arbitrary-length messages -/

theorem foldlM_ibyte (bs : List U8) (st : fictionet_codec.checksum.Internet) :
    bs.foldlM fictionet_codec.checksum.Internet.Insts.Fictionet_codecParseBytewise.byte st =
      ok (bs.foldl CodecMeaning.ibyte st) := by
  induction bs generalizing st with
  | nil => rfl
  | cons b rest ih =>
    simp [List.foldlM_cons, CodecMeaning.byte_ok, ih]

theorem stream_v4_checksum (l : List U8) :
    (do
      let st ← fictionet_codec.checksum.Internet.new
      let st1 ← l.foldlM fictionet_codec.checksum.Internet.Insts.Fictionet_codecParseBytewise.byte st
      fictionet_codec.checksum.Internet.value st1) ⦃ v => v.val = Wire.internetChecksum l ⦄ := by
  rw [CodecMeaning.new_spec, bind_ok, foldlM_ibyte, bind_ok]
  exact CodecMeaning.value_holds _ _ (by simpa using CodecMeaning.holds_foldl l _ [] CodecMeaning.holds_new)

theorem stream_v6_checksum (s d : U128) (l : List U8) :
    (do
      let st ← icmp.pseudo6 s d (UScalar.mk (BitVec.ofNat 32 l.length))
      let st1 ← l.foldlM fictionet_codec.checksum.Internet.Insts.Fictionet_codecParseBytewise.byte st
      fictionet_codec.checksum.Internet.value st1) ⦃ v =>
        v.val = Wire.internetChecksum (pseudo s d l.length ++ l) ⦄ := by
  apply WP.spec_bind (IcmpChecksum.pseudo6_spec s d (UScalar.mk (BitVec.ofNat 32 l.length)))
  intro st hst
  have hval : (UScalar.mk (BitVec.ofNat 32 l.length) : U32).val = l.length % 4294967296 := by
    show (BitVec.ofNat 32 l.length).toNat = _
    rw [BitVec.toNat_ofNat]
  rw [hval, pseudo_mod] at hst
  rw [foldlM_ibyte, bind_ok]
  exact CodecMeaning.value_holds _ _ (CodecMeaning.holds_foldl l st _ hst)

theorem wr_append_right (a b w : List U8) (off : Nat) (h : off + w.length ≤ a.length) :
    wr a off w ++ b = wr (a ++ b) off w := by
  unfold wr
  have htake : (a ++ b).take off = a.take off := List.take_append_of_le_length (by omega)
  have hdrop : (a ++ b).drop (off + w.length) = a.drop (off + w.length) ++ b :=
    List.drop_append_of_le_length (by omega)
  rw [htake, hdrop]
  simp [List.append_assoc]

theorem take_wr_prefix (l w : List U8) (off n : Nat) (h1 : off + w.length ≤ n) (h2 : n ≤ l.length) :
    (wr l off w).take n = wr (l.take n) off w := by
  unfold wr
  have htake1 : (l.take n).take off = l.take off := by rw [List.take_take, Nat.min_eq_left (by omega)]
  have hdrop1 : (l.take n).drop (off + w.length) = (l.drop (off + w.length)).take (n - (off + w.length)) :=
    List.drop_take
  rw [htake1, hdrop1]
  have hlen1 : (l.take off).length = off := by simp; omega
  have hlen2 : (l.take off ++ w).length = off + w.length := by simp [hlen1]
  rw [List.take_append, List.take_of_length_le (by omega), hlen2]

theorem wr_zero2_eq (k c : U8) (rest : List U8) :
    wr ([k, c] ++ Wire.beBytes 2 0 ++ rest) 2 [0#u8, 0#u8] = [k, c] ++ Wire.beBytes 2 0 ++ rest := by
  have hz : Wire.beBytes 2 0 = [0#u8, 0#u8] := rfl
  simp [wr, hz]

theorem slice_take60_le (q : FictionetSpec.Ip.Bytes) : (toWire (q.take 60)).length ≤ Usize.max := by
  have h1 : (toWire (q.take 60)).length ≤ 60 := by simp [toWire]
  scalar_tac

theorem ofNat8_toNat (c : BitVec 8) : BitVec.ofNat 8 c.toNat = c := by
  apply BitVec.eq_of_toNat_eq; simp [Nat.mod_eq_of_lt c.isLt]

theorem ofNat16_toNat (c : BitVec 16) : BitVec.ofNat 16 c.toNat = c := by
  apply BitVec.eq_of_toNat_eq; simp [Nat.mod_eq_of_lt c.isLt]

theorem ofNat32_toNat (c : BitVec 32) : BitVec.ofNat 32 c.toNat = c := by
  apply BitVec.eq_of_toNat_eq; simp [Nat.mod_eq_of_lt c.isLt]

private theorem uscalar_mk_val {ty : UScalarTy} (v : BitVec ty.numBits) :
    (UScalar.mk (ty := ty) v).val = v.toNat := rfl

private theorem array_make_val {α : Type} {n : Usize} (l : List α) (h : l.length = n.val) :
    (Std.Array.make n l h).val = l := by
  simp [Std.Array.make]

private theorem u16_zero_val : (0#u16 : U16).val = 0 := rfl

private theorem be16_of_be32_lt {a b c d v : Nat} (hv : v < 65536)
    (h : ((a * 256 + b) * 256 + c) * 256 + d = v) : c * 256 + d = v := by
  have hlin : (a * 256 + b) * 65536 + (c * 256 + d) = v := by
    rw [← h, Nat.add_mul ((a * 256 + b) * 256) c 256, Nat.mul_assoc (a * 256 + b) 256 256, Nat.add_assoc]
  have hab : a * 256 + b = 0 := by
    cases hq : a * 256 + b with
    | zero => rfl
    | succ n =>
      rw [hq] at hlin
      have hge : 65536 ≤ (n + 1) * 65536 := Nat.le_mul_of_pos_left 65536 (Nat.succ_pos n)
      omega
  rw [hab, Nat.zero_mul, Nat.zero_add] at hlin
  exact hlin

private theorem bind_eq_of {α β : Type} {a : Result α} {x : α} {f : α → Result β} {b : Result β}
    (ha : a = ok x) (hb : f x = b) : (a >>= f) = b := by
  rw [ha]; exact (bind_ok x f).trans hb

/-! ## Header write + streaming seal helper lemmas -/

/-- When `check_sent_code`, `check_next_hop_mtu`, and `sent_length` all succeed
with `n ≤ 20`, `icmp.write` on the 20-byte zero buffer succeeds with `n`. -/
theorem write_zero_buffer_ok (m : icmp.Message) (fam : icmp.Family) (k c : U8) (n : Usize)
    (hkc : icmp.kind_and_code m = ok (fam, k, c))
    (hsc : icmp.check_sent_code fam k c = ok (.Ok ()))
    (hmtu : icmp.check_next_hop_mtu m = ok (.Ok ()))
    (hsl : icmp.sent_length m = ok (.Ok n))
    (hn20 : n.val ≤ 20) :
    ∃ buf,
      icmp.write { checksum := 0#u16, message := m }
        (Array.to_slice (Std.Array.repeat 20#usize 0#u8)) = ok (.Ok n, buf) ∧
      n.val = 4 + (fieldsOf m).length ∧
      buf.length = 20 ∧
      buf.val.take n.val = [k, c] ++ Wire.beBytes 2 0 ++ fieldsOf m := by
  set z20 : Slice U8 := Array.to_slice (Std.Array.repeat 20#usize 0#u8)
  have hz20_len : z20.length = 20 := by simp [z20, Array.to_slice, Slice.length]
  have hnf : n.val = 4 + (fieldsOf m).length := IcmpWrite.sent_fields m n hsl
  have hnotlt : ¬ (Slice.len z20 < n) := by
    simp only [Slice.len, UScalar.lt_equiv]; show ¬ (z20.length < n.val); omega
  obtain ⟨⟨r', o'⟩, ht, htp⟩ := ok_of_spec (IcmpWrite.write_tail z20 k c 0#u16 m n hnf)
  have hw : icmp.write { checksum := 0#u16, message := m } z20 = ok (r', o') := by
    unfold icmp.write
    rw [hkc, bind_ok]
    change (do
      let r ← icmp.check_sent_code fam k c
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | .Continue _ => do
        let r1 ← icmp.check_next_hop_mtu m
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf1 with
        | .Continue _ => do
          let r2 ← icmp.sent_length m
          let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
          match cf2 with
          | .Continue val =>
            if Slice.len z20 < val then ok (.Err .Length, z20)
            else do
              let out1 ← Slice.update z20 0#usize k
              let out2 ← Slice.update out1 1#usize c
              let out3 ← icmp.put16 out2 2#usize 0#u16
              let out4 ← icmp.put_fields m out3
              ok (.Ok val, out4)
          | .Break residual => do
            let r3 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              Usize (core.convert.FromSame icmp.Error) residual
            ok (r3, z20)
        | .Break residual => do
          let r2 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            Usize (core.convert.FromSame icmp.Error) residual
          ok (r2, z20)
      | .Break residual => do
        let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          Usize (core.convert.FromSame icmp.Error) residual
        ok (r1, z20)) = ok (r', o')
    rw [hsc, bind_ok]
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    rw [hmtu, bind_ok]
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    rw [hsl, bind_ok]
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    exact ht
  cases r' with
  | Err _ => exact absurd htp.2.1 (by omega)
  | Ok k' =>
    obtain ⟨hk', _, hlen, hval⟩ := htp
    rw [hk'] at hw
    refine ⟨o', hw, hnf, hlen.trans hz20_len, ?_⟩
    have hpre : ([k, c] ++ Wire.beBytes 2 0 ++ fieldsOf m).length = n.val := by
      simp [Wire.length_beBytes]; omega
    rw [hval, show (0#u16 : U16).val = 0 from rfl,
      List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]

/-- Running `icmp.write` on the 20-byte zero buffer with `checksum := 0`,
computing the ICMPv4 checksum via `Internet.new`/`byte`/`value`, and patching
bytes 2..3 via `icmp.put16` produces a sealed message whose header bytes match
`[k, c] ++ Wire.beBytes 2 cs ++ fieldsOf m` and whose payload is `body`. -/
theorem write_stream4_ok (m : icmp.Message) (body : FictionetSpec.Ip.Bytes)
    (fam : icmp.Family) (k c : U8) (n : Usize)
    (hkc : icmp.kind_and_code m = ok (fam, k, c))
    (hsc : icmp.check_sent_code fam k c = ok (.Ok ()))
    (hmtu : icmp.check_next_hop_mtu m = ok (.Ok ()))
    (hsl : icmp.sent_length m = ok (.Ok n))
    (hn20 : n.val ≤ 20) :
    ∃ buf cs buf',
      icmp.write { checksum := 0#u16, message := m }
        (Array.to_slice (Std.Array.repeat 20#usize 0#u8)) = ok (.Ok n, buf) ∧
      (do
        let st ← fictionet_codec.checksum.Internet.new
        let st1 ← (buf.val.take n.val ++ toWire body).foldlM
          fictionet_codec.checksum.Internet.Insts.Fictionet_codecParseBytewise.byte st
        fictionet_codec.checksum.Internet.value st1) = ok cs ∧
      icmp.put16 buf 2#usize cs = ok buf' ∧
      let out := (wire (buf'.val.take n.val)) ++ body
      out.length = n.val + body.length ∧
      out = withChecksum out 2 ∧
      ChecksumVerifies out ∧
      out.drop n.val = body ∧
      byteAt out 0 = k.val ∧
      byteAt out 1 = c.val ∧
      (∀ j, 4 ≤ j → byteAt out j = byteAt (wire ([k, c] ++ Wire.beBytes 2 0 ++ fieldsOf m ++ toWire body)) j) := by
  obtain ⟨buf, hw, hnf, hbuflen, htake⟩ := write_zero_buffer_ok m fam k c n hkc hsc hmtu hsl hn20
  set msg0 : List U8 := buf.val.take n.val ++ toWire body
  have htake_len : (buf.val.take n.val).length = n.val := by
    rw [htake]; simp [Wire.length_beBytes]; omega
  have hlen_msg0 : msg0.length = n.val + body.length := by
    simp [msg0, htake_len, toWire]
  obtain ⟨cs, hcs, hcsv⟩ := ok_of_spec (stream_v4_checksum msg0)
  obtain ⟨buf', hput, hputval, _⟩ := ok_of_spec
    (IcmpChecksum.put16_spec buf 2#usize cs (by simp only [show (2#usize : Usize).val = 2 from rfl]; omega))
  refine ⟨buf, cs, buf', hw, hcs, hput, ?_⟩
  have htake' : buf'.val.take n.val = wr (buf.val.take n.val) 2 (Wire.beBytes 2 cs.val) := by
    rw [hputval]
    exact take_wr_prefix buf.val (Wire.beBytes 2 cs.val) 2 n.val
      (by simp [Wire.length_beBytes]; omega) (by rw [show buf.val.length = buf.length from rfl, hbuflen]; omega)
  have hout_eq : (wire (buf'.val.take n.val)) ++ body =
      wire (wr msg0 2 (Wire.beBytes 2 cs.val)) := by
    rw [← wire_toWire body, ← List.map_append, htake',
      wr_append_right _ _ _ 2 (by simp [htake_len, Wire.length_beBytes]; omega)]
  have hmsg0_z : wr msg0 2 [0#u8, 0#u8] = msg0 := by
    change wr (buf.val.take n.val ++ toWire body) 2 [0#u8, 0#u8] = buf.val.take n.val ++ toWire body
    rw [htake, List.append_assoc]
    exact wr_zero2_eq k c (fieldsOf m ++ toWire body)
  have hcs' : cs.val = Wire.internetChecksum (wr msg0 2 [0#u8, 0#u8]) := by
    rw [hmsg0_z]; exact hcsv
  have hwc : (wire (buf'.val.take n.val)) ++ body = withChecksum ((wire (buf'.val.take n.val)) ++ body) 2 := by
    rw [hout_eq, hcs']
    exact seal_form msg0 2 (by omega)
  have hlen_out : ((wire (buf'.val.take n.val)) ++ body).length = n.val + body.length := by
    rw [hout_eq, List.length_map, wr_length _ _ _ (by simp [Wire.length_beBytes]; omega), hlen_msg0]
  have hcv : ChecksumVerifies ((wire (buf'.val.take n.val)) ++ body) :=
    checksum_verifies_of_withChecksum _ 2 rfl (by omega) hwc
  have hdrop : ((wire (buf'.val.take n.val)) ++ body).drop n.val = body := by
    have hlt' : (wire (buf'.val.take n.val)).length = n.val := by
      rw [List.length_map, htake', wr_length _ _ _ (by rw [htake_len, Wire.length_beBytes]; omega), htake_len]
    exact List.drop_left' hlt'
  have hmsg0_eq : msg0 = [k, c] ++ Wire.beBytes 2 0 ++ fieldsOf m ++ toWire body := by
    change buf.val.take n.val ++ toWire body = _
    rw [htake]
  have h2_le : 2 + (Wire.beBytes 2 cs.val).length ≤ msg0.length := by
    rw [Wire.length_beBytes, hlen_msg0]; omega
  have hbyte : ∀ j, j ≠ 2 → j ≠ 3 →
      byteAt ((wire (buf'.val.take n.val)) ++ body) j =
        byteAt (wire ([k, c] ++ Wire.beBytes 2 0 ++ fieldsOf m ++ toWire body)) j := by
    intro j hj2 hj3
    have hji : j < 2 ∨ 2 + (Wire.beBytes 2 cs.val).length ≤ j := by
      rw [Wire.length_beBytes]; omega
    rw [hout_eq, byteAt_wr _ _ _ _ h2_le hji, hmsg0_eq]
  refine ⟨hlen_out, hwc, hcv, hdrop, ?_, ?_, fun j hj => hbyte j (by omega) (by omega)⟩
  · rw [hbyte 0 (by omega) (by omega)]; simp [byteAt]
  · rw [hbyte 1 (by omega) (by omega)]; simp [byteAt]

/-- Same as `write_stream4_ok` for ICMPv6, using `icmp.pseudo6`. -/
theorem write_stream6_ok (s d : U128) (m : icmp.Message) (body : FictionetSpec.Ip.Bytes)
    (fam : icmp.Family) (k c : U8) (n : Usize)
    (hkc : icmp.kind_and_code m = ok (fam, k, c))
    (hsc : icmp.check_sent_code fam k c = ok (.Ok ()))
    (hmtu : icmp.check_next_hop_mtu m = ok (.Ok ()))
    (hsl : icmp.sent_length m = ok (.Ok n))
    (hn20 : n.val ≤ 20) :
    ∃ buf cs buf',
      icmp.write { checksum := 0#u16, message := m }
        (Array.to_slice (Std.Array.repeat 20#usize 0#u8)) = ok (.Ok n, buf) ∧
      (do
        let st ← icmp.pseudo6 s d (UScalar.mk (BitVec.ofNat 32 (n.val + body.length)))
        let st1 ← (buf.val.take n.val ++ toWire body).foldlM
          fictionet_codec.checksum.Internet.Insts.Fictionet_codecParseBytewise.byte st
        fictionet_codec.checksum.Internet.value st1) = ok cs ∧
      icmp.put16 buf 2#usize cs = ok buf' ∧
      let out := (wire (buf'.val.take n.val)) ++ body
      out.length = n.val + body.length ∧
      pseudoHeader6 s.bv d.bv out.length nhIcmpv6 ++ out =
        withChecksum (pseudoHeader6 s.bv d.bv out.length nhIcmpv6 ++ out) 42 ∧
      Icmp6ChecksumVerifies s.bv d.bv out ∧
      out.drop n.val = body ∧
      byteAt out 0 = k.val ∧
      byteAt out 1 = c.val ∧
      (∀ j, 4 ≤ j → byteAt out j = byteAt (wire ([k, c] ++ Wire.beBytes 2 0 ++ fieldsOf m ++ toWire body)) j) := by
  obtain ⟨buf, hw, hnf, hbuflen, htake⟩ := write_zero_buffer_ok m fam k c n hkc hsc hmtu hsl hn20
  set msg0 : List U8 := buf.val.take n.val ++ toWire body
  have htake_len : (buf.val.take n.val).length = n.val := by
    rw [htake]; simp [Wire.length_beBytes]; omega
  have hlen_msg0 : msg0.length = n.val + body.length := by
    simp [msg0, htake_len, toWire]
  obtain ⟨cs, hcs, hcsv⟩ := ok_of_spec (stream_v6_checksum s d msg0)
  rw [hlen_msg0] at hcs hcsv
  obtain ⟨buf', hput, hputval, _⟩ := ok_of_spec
    (IcmpChecksum.put16_spec buf 2#usize cs (by simp only [show (2#usize : Usize).val = 2 from rfl]; omega))
  refine ⟨buf, cs, buf', hw, hcs, hput, ?_⟩
  have htake' : buf'.val.take n.val = wr (buf.val.take n.val) 2 (Wire.beBytes 2 cs.val) := by
    rw [hputval]
    exact take_wr_prefix buf.val (Wire.beBytes 2 cs.val) 2 n.val
      (by simp [Wire.length_beBytes]; omega) (by rw [show buf.val.length = buf.length from rfl, hbuflen]; omega)
  have hout_eq : (wire (buf'.val.take n.val)) ++ body =
      wire (wr msg0 2 (Wire.beBytes 2 cs.val)) := by
    rw [← wire_toWire body, ← List.map_append, htake',
      wr_append_right _ _ _ 2 (by simp [htake_len, Wire.length_beBytes]; omega)]
  have hmsg0_z : wr msg0 2 [0#u8, 0#u8] = msg0 := by
    change wr (buf.val.take n.val ++ toWire body) 2 [0#u8, 0#u8] = buf.val.take n.val ++ toWire body
    rw [htake, List.append_assoc]
    exact wr_zero2_eq k c (fieldsOf m ++ toWire body)
  have hcs' : cs.val = Wire.internetChecksum (wr (pseudo s d msg0.length ++ msg0) 42 [0#u8, 0#u8]) := by
    have h42 : (pseudo s d msg0.length).length + 2 = 42 := by rw [pseudo_length]
    rw [← h42, ← wr_append, hmsg0_z, hlen_msg0]
    exact hcsv
  have hlen_out : ((wire (buf'.val.take n.val)) ++ body).length = n.val + body.length := by
    rw [hout_eq, List.length_map, wr_length _ _ _ (by simp [Wire.length_beBytes]; omega), hlen_msg0]
  have hwc : pseudoHeader6 s.bv d.bv ((wire (buf'.val.take n.val)) ++ body).length nhIcmpv6 ++
        ((wire (buf'.val.take n.val)) ++ body) =
      withChecksum (pseudoHeader6 s.bv d.bv ((wire (buf'.val.take n.val)) ++ body).length nhIcmpv6 ++
        ((wire (buf'.val.take n.val)) ++ body)) 42 := by
    rw [hlen_out, ← hlen_msg0, pseudo_wire, hout_eq, ← List.map_append, hcs', wr_append, pseudo_length]
    exact seal_form (pseudo s d msg0.length ++ msg0) 42 (by rw [List.length_append, pseudo_length]; omega)
  have hcv : Icmp6ChecksumVerifies s.bv d.bv ((wire (buf'.val.take n.val)) ++ body) := by
    unfold Icmp6ChecksumVerifies
    have hplen : (pseudoHeader6 s.bv d.bv ((wire (buf'.val.take n.val)) ++ body).length nhIcmpv6).length = 40 := by
      rw [pseudo_wire, List.length_map, pseudo_length]
    exact checksum_verifies_of_withChecksum _ 42 rfl (by rw [List.length_append, hplen]; omega) hwc
  have hdrop : ((wire (buf'.val.take n.val)) ++ body).drop n.val = body := by
    have hlt' : (wire (buf'.val.take n.val)).length = n.val := by
      rw [List.length_map, htake', wr_length _ _ _ (by rw [htake_len, Wire.length_beBytes]; omega), htake_len]
    exact List.drop_left' hlt'
  have hmsg0_eq : msg0 = [k, c] ++ Wire.beBytes 2 0 ++ fieldsOf m ++ toWire body := by
    change buf.val.take n.val ++ toWire body = _
    rw [htake]
  have h2_le : 2 + (Wire.beBytes 2 cs.val).length ≤ msg0.length := by
    rw [Wire.length_beBytes, hlen_msg0]; omega
  have hbyte : ∀ j, j ≠ 2 → j ≠ 3 →
      byteAt ((wire (buf'.val.take n.val)) ++ body) j =
        byteAt (wire ([k, c] ++ Wire.beBytes 2 0 ++ fieldsOf m ++ toWire body)) j := by
    intro j hj2 hj3
    have hji : j < 2 ∨ 2 + (Wire.beBytes 2 cs.val).length ≤ j := by
      rw [Wire.length_beBytes]; omega
    rw [hout_eq, byteAt_wr _ _ _ _ h2_le hji, hmsg0_eq]
  refine ⟨hlen_out, hwc, hcv, hdrop, ?_, ?_, fun j hj => hbyte j (by omega) (by omega)⟩
  · rw [hbyte 0 (by omega) (by omega)]; simp [byteAt]
  · rw [hbyte 1 (by omega) (by omega)]; simp [byteAt]

/-! ## Helper lemmas for `Icmp4Encodes` and `Icmp6Encodes` soundness & completeness -/

private theorem be16_of_byteAt_eq (a b : FictionetSpec.Ip.Bytes) (j : Nat)
    (h : ∀ i, 4 ≤ i → byteAt a i = byteAt b i) (hj : 4 ≤ j) : be16 a j = be16 b j := by
  rw [be16_eq, be16_eq, h j hj, h (j + 1) (by omega)]

private theorem be32_of_byteAt_eq (a b : FictionetSpec.Ip.Bytes) (j : Nat)
    (h : ∀ i, 4 ≤ i → byteAt a i = byteAt b i) (hj : 4 ≤ j) : be32 a j = be32 b j := by
  rw [be32_eq, be32_eq, h j hj, h (j + 1) (by omega), h (j + 2) (by omega), h (j + 3) (by omega)]

private theorem icmp4_meaning_code0 {m : FictionetSpec.Ip.Bytes} {t : Nat}
    (hnoerr : ∀ e, ¬ Icmp4HasError m e)
    (hlen : ¬ m.length < icmp4MinLength t) (ht : icmpType m = t)
    (htz : icmp4CodeZeroTypes t = true) : icmpCode m = 0 := by
  by_contra hne
  have h4 : 4 ≤ icmp4MinLength t := by unfold icmp4MinLength; split_ifs <;> omega
  exact hnoerr .undefinedCode ⟨by omega, by rw [ht]; exact htz, hne⟩

private theorem icmp6_meaning_code0 {s d : BitVec 128} {m : FictionetSpec.Ip.Bytes} {t : Nat}
    (hnoerr : ∀ e, ¬ Icmp6HasError s d m e)
    (hlen : ¬ m.length < (if icmp6IsKnown t then 8 else 4)) (ht : icmpType m = t)
    (htz : t = 128 ∨ t = 129) : icmpCode m = 0 := by
  by_contra hne
  have h4 : 4 ≤ (if icmp6IsKnown t then 8 else 4) := by split_ifs <;> omega
  exact hnoerr .undefinedCode ⟨by omega, by rw [ht]; exact htz, hne⟩

/-- Helper for `check_sent_code` completeness on IPv4. -/
private theorem check_sent_code_v4_ok (k c : U8)
    (h : (k.val = 3 ∧ c.val ≤ 15) ∨ (k.val = 5 ∧ c.val ≤ 3) ∨
      ((k.val = 11 ∨ k.val = 12) ∧ c.val ≤ 1) ∨
      ((k.val = 0 ∨ k.val = 8 ∨ k.val = 13 ∨ k.val = 14 ∨ k.val = 15 ∨ k.val = 16) ∧ c.val = 0)) :
    icmp.check_sent_code .V4 k c = ok (.Ok ()) := by
  rcases h with ⟨hk, hc⟩ | ⟨hk, hc⟩ | ⟨hk, hc⟩ | ⟨hk, hc⟩
  · have : k = 3#u8 := UScalar.eq_of_val_eq (by rw [hk]; rfl); subst this
    change (if c ≤ 15#u8 then ok (core.result.Result.Ok ()) else ok (core.result.Result.Err icmp.Error.Code)) = _
    simp [show c ≤ 15#u8 by scalar_tac]
  · have : k = 5#u8 := UScalar.eq_of_val_eq (by rw [hk]; rfl); subst this
    change (if c ≤ 3#u8 then ok (core.result.Result.Ok ()) else ok (core.result.Result.Err icmp.Error.Code)) = _
    simp [show c ≤ 3#u8 by scalar_tac]
  · rcases hk with hk | hk
    · have : k = 11#u8 := UScalar.eq_of_val_eq (by rw [hk]; rfl); subst this
      change (if c ≤ 1#u8 then ok (core.result.Result.Ok ()) else ok (core.result.Result.Err icmp.Error.Code)) = _
      simp [show c ≤ 1#u8 by scalar_tac]
    · have : k = 12#u8 := UScalar.eq_of_val_eq (by rw [hk]; rfl); subst this
      change (if c ≤ 1#u8 then ok (core.result.Result.Ok ()) else ok (core.result.Result.Err icmp.Error.Code)) = _
      simp [show c ≤ 1#u8 by scalar_tac]
  · have hc0 : c ≤ 0#u8 := by scalar_tac
    rcases hk with hk | hk | hk | hk | hk | hk
    · have : k = 0#u8 := UScalar.eq_of_val_eq (by rw [hk]; rfl); subst this
      change (if c ≤ 0#u8 then ok (core.result.Result.Ok ()) else ok (core.result.Result.Err icmp.Error.Code)) = _
      simp [hc0]
    · have : k = 8#u8 := UScalar.eq_of_val_eq (by rw [hk]; rfl); subst this
      change (if c ≤ 0#u8 then ok (core.result.Result.Ok ()) else ok (core.result.Result.Err icmp.Error.Code)) = _
      simp [hc0]
    · have : k = 13#u8 := UScalar.eq_of_val_eq (by rw [hk]; rfl); subst this
      change (if c ≤ 0#u8 then ok (core.result.Result.Ok ()) else ok (core.result.Result.Err icmp.Error.Code)) = _
      simp [hc0]
    · have : k = 14#u8 := UScalar.eq_of_val_eq (by rw [hk]; rfl); subst this
      change (if c ≤ 0#u8 then ok (core.result.Result.Ok ()) else ok (core.result.Result.Err icmp.Error.Code)) = _
      simp [hc0]
    · have : k = 15#u8 := UScalar.eq_of_val_eq (by rw [hk]; rfl); subst this
      change (if c ≤ 0#u8 then ok (core.result.Result.Ok ()) else ok (core.result.Result.Err icmp.Error.Code)) = _
      simp [hc0]
    · have : k = 16#u8 := UScalar.eq_of_val_eq (by rw [hk]; rfl); subst this
      change (if c ≤ 0#u8 then ok (core.result.Result.Ok ()) else ok (core.result.Result.Err icmp.Error.Code)) = _
      simp [hc0]

private theorem check_sent_code_v6_unknown_most (k : U8) :
    k.val ≠ 1 ∧ k.val ≠ 2 ∧ k.val ≠ 3 ∧ k.val ≠ 4 ∧ k.val ≠ 128 ∧ k.val ≠ 129 →
    (match k with
      | 4#uscalar => ok 3#u8
      | 3#uscalar => ok 1#u8
      | 1#uscalar => ok 6#u8
      | 2#uscalar => ok 0#u8
      | 128#uscalar => ok 0#u8
      | 129#uscalar => ok 0#u8
      | _ => ok 255#u8) = ok 255#u8 := by
  split
  · intro h; exact absurd rfl h.2.2.2.1
  · intro h; exact absurd rfl h.2.2.1
  · intro h; exact absurd rfl h.1
  · intro h; exact absurd rfl h.2.1
  · intro h; exact absurd rfl h.2.2.2.2.1
  · intro h; exact absurd rfl h.2.2.2.2.2
  · intro _; rfl

/-- Helper for `check_sent_code` completeness on IPv6. -/
private theorem check_sent_code_v6_ok (k c : U8)
    (h : (k.val = 1 ∧ c.val ≤ 6) ∨ (k.val = 2 ∧ c.val = 0) ∨
      (k.val = 3 ∧ c.val ≤ 1) ∨ (k.val = 4 ∧ c.val ≤ 3) ∨
      ((k.val = 128 ∨ k.val = 129) ∧ c.val = 0) ∨
      (icmp6IsKnown k.val = false)) :
    icmp.check_sent_code .V6 k c = ok (.Ok ()) := by
  unfold icmp.check_sent_code
  rcases h with ⟨hk, hc⟩ | ⟨hk, hc⟩ | ⟨hk, hc⟩ | ⟨hk, hc⟩ | ⟨hk, hc⟩ | hunk
  · have : k = 1#u8 := UScalar.eq_of_val_eq (by rw [hk]; rfl); subst this
    exact bind_eq_of rfl (by simp [show c ≤ 6#u8 by scalar_tac])
  · have : k = 2#u8 := UScalar.eq_of_val_eq (by rw [hk]; rfl); subst this
    exact bind_eq_of rfl (by simp [show c ≤ 0#u8 by scalar_tac])
  · have : k = 3#u8 := UScalar.eq_of_val_eq (by rw [hk]; rfl); subst this
    exact bind_eq_of rfl (by simp [show c ≤ 1#u8 by scalar_tac])
  · have : k = 4#u8 := UScalar.eq_of_val_eq (by rw [hk]; rfl); subst this
    exact bind_eq_of rfl (by simp [show c ≤ 3#u8 by scalar_tac])
  · have hc0 : c ≤ 0#u8 := by scalar_tac
    rcases hk with hk | hk
    · have : k = 128#u8 := UScalar.eq_of_val_eq (by rw [hk]; rfl); subst this
      exact bind_eq_of rfl (by simp [hc0])
    · have : k = 129#u8 := UScalar.eq_of_val_eq (by rw [hk]; rfl); subst this
      exact bind_eq_of rfl (by simp [hc0])
  · simp only [icmp6IsKnown, decide_eq_false_iff_not, not_or] at hunk
    exact bind_eq_of (check_sent_code_v6_unknown_most k hunk) (by simp [show c ≤ 255#u8 by scalar_tac])

private theorem ite_pos {α : Sort _} {p : Prop} [Decidable p] {a b : α} (h : p) :
    (if p then a else b) = a := by
  simp [h]

private theorem ite_neg {α : Sort _} {p : Prop} [Decidable p] {a b : α} (h : ¬ p) :
    (if p then a else b) = b := by
  simp [h]

private theorem icmp4Meaning_type_eq {m : FictionetSpec.Ip.Bytes} {x : Icmp4Message}
    (h : icmp4Meaning m = some x) :
    match x with
    | .echoReply .. => icmpType m = 0
    | .echo .. => icmpType m = 8
    | .destinationUnreachable .. => icmpType m = 3
    | .timestamp .. => icmpType m = 13
    | .timestampReply .. => icmpType m = 14
    | .informationRequest .. => icmpType m = 15
    | .informationReply .. => icmpType m = 16
    | _ => True := by
  unfold icmp4Meaning at h; dsimp only at h
  by_cases hl : m.length < icmp4MinLength (icmpType m); · rw [ite_pos hl] at h; cases h
  rw [ite_neg hl] at h
  by_cases h0 : icmpType m = 0; · rw [ite_pos h0] at h; cases h; exact h0
  rw [ite_neg h0] at h
  by_cases h8 : icmpType m = 8; · rw [ite_pos h8] at h; cases h; exact h8
  rw [ite_neg h8] at h
  by_cases h3 : icmpType m = 3; · rw [ite_pos h3] at h; cases h; exact h3
  rw [ite_neg h3] at h
  by_cases h4 : icmpType m = 4; · rw [ite_pos h4] at h; cases h; trivial
  rw [ite_neg h4] at h
  by_cases h5 : icmpType m = 5; · rw [ite_pos h5] at h; cases h; trivial
  rw [ite_neg h5] at h
  by_cases h11 : icmpType m = 11; · rw [ite_pos h11] at h; cases h; trivial
  rw [ite_neg h11] at h
  by_cases h12 : icmpType m = 12; · rw [ite_pos h12] at h; cases h; trivial
  rw [ite_neg h12] at h
  by_cases h13 : icmpType m = 13; · rw [ite_pos h13] at h; cases h; exact h13
  rw [ite_neg h13] at h
  by_cases h14 : icmpType m = 14; · rw [ite_pos h14] at h; cases h; exact h14
  rw [ite_neg h14] at h
  by_cases h15 : icmpType m = 15; · rw [ite_pos h15] at h; cases h; exact h15
  rw [ite_neg h15] at h
  by_cases h16 : icmpType m = 16; · rw [ite_pos h16] at h; cases h; exact h16
  rw [ite_neg h16] at h; cases h; trivial

private theorem icmp6Meaning_type_eq {m : FictionetSpec.Ip.Bytes} {x : Icmp6Message}
    (h : icmp6Meaning m = some x) :
    match x with
    | .destinationUnreachable .. => icmpType m = 1
    | .timeExceeded .. => icmpType m = 3
    | .parameterProblem .. => icmpType m = 4
    | .echoRequest .. => icmpType m = 128
    | .echoReply .. => icmpType m = 129
    | _ => True := by
  unfold icmp6Meaning at h; dsimp only at h
  by_cases hl : m.length < (if icmp6IsKnown (icmpType m) then 8 else 4); · rw [ite_pos hl] at h; cases h
  rw [ite_neg hl] at h
  by_cases h1 : icmpType m = 1; · rw [ite_pos h1] at h; cases h; exact h1
  rw [ite_neg h1] at h
  by_cases h2 : icmpType m = 2; · rw [ite_pos h2] at h; cases h; trivial
  rw [ite_neg h2] at h
  by_cases h3 : icmpType m = 3; · rw [ite_pos h3] at h; cases h; exact h3
  rw [ite_neg h3] at h
  by_cases h4 : icmpType m = 4; · rw [ite_pos h4] at h; cases h; exact h4
  rw [ite_neg h4] at h
  by_cases h128 : icmpType m = 128; · rw [ite_pos h128] at h; cases h; exact h128
  rw [ite_neg h128] at h
  by_cases h129 : icmpType m = 129; · rw [ite_pos h129] at h; cases h; exact h129
  rw [ite_neg h129] at h
  by_cases hlt : icmpType m < 128; · rw [ite_pos hlt] at h; cases h; trivial
  rw [ite_neg hlt] at h; cases h; trivial

private theorem icmp4Meaning_type_0 {m : FictionetSpec.Ip.Bytes} {c id sq data}
    (h : icmp4Meaning m = some (.echoReply c id sq data)) : icmpType m = 0 := icmp4Meaning_type_eq h

private theorem icmp4Meaning_type_3 {m : FictionetSpec.Ip.Bytes} {c mtu orig}
    (h : icmp4Meaning m = some (.destinationUnreachable c mtu orig)) : icmpType m = 3 := icmp4Meaning_type_eq h

private theorem icmp4Meaning_type_8 {m : FictionetSpec.Ip.Bytes} {c id sq data}
    (h : icmp4Meaning m = some (.echo c id sq data)) : icmpType m = 8 := icmp4Meaning_type_eq h

private theorem icmp4Meaning_type_13 {m : FictionetSpec.Ip.Bytes} {c id sq o r t}
    (h : icmp4Meaning m = some (.timestamp c id sq o r t)) : icmpType m = 13 := icmp4Meaning_type_eq h

private theorem icmp4Meaning_type_14 {m : FictionetSpec.Ip.Bytes} {c id sq o r t}
    (h : icmp4Meaning m = some (.timestampReply c id sq o r t)) : icmpType m = 14 := icmp4Meaning_type_eq h

private theorem icmp4Meaning_type_15 {m : FictionetSpec.Ip.Bytes} {c id sq}
    (h : icmp4Meaning m = some (.informationRequest c id sq)) : icmpType m = 15 := icmp4Meaning_type_eq h

private theorem icmp4Meaning_type_16 {m : FictionetSpec.Ip.Bytes} {c id sq}
    (h : icmp4Meaning m = some (.informationReply c id sq)) : icmpType m = 16 := icmp4Meaning_type_eq h

private theorem icmp6Meaning_type_1 {m : FictionetSpec.Ip.Bytes} {c inv}
    (h : icmp6Meaning m = some (.destinationUnreachable c inv)) : icmpType m = 1 := icmp6Meaning_type_eq h

private theorem icmp6Meaning_type_3 {m : FictionetSpec.Ip.Bytes} {c inv}
    (h : icmp6Meaning m = some (.timeExceeded c inv)) : icmpType m = 3 := icmp6Meaning_type_eq h

private theorem icmp6Meaning_type_4 {m : FictionetSpec.Ip.Bytes} {c ptr inv}
    (h : icmp6Meaning m = some (.parameterProblem c ptr inv)) : icmpType m = 4 := icmp6Meaning_type_eq h

private theorem icmp6Meaning_type_128 {m : FictionetSpec.Ip.Bytes} {c id sq data}
    (h : icmp6Meaning m = some (.echoRequest c id sq data)) : icmpType m = 128 := icmp6Meaning_type_eq h

private theorem icmp6Meaning_type_129 {m : FictionetSpec.Ip.Bytes} {c id sq data}
    (h : icmp6Meaning m = some (.echoReply c id sq data)) : icmpType m = 129 := icmp6Meaning_type_eq h

/-! ## Per-message specifications of the ICMPv4 and ICMPv6 encoder pipelines -/

private def finishEncode4 (msg : icmp.Message) (body : FictionetSpec.Ip.Bytes) :
    Result (Option FictionetSpec.Ip.Bytes) := do
  let (r, buf) ← icmp.write { checksum := 0#u16, message := msg }
    (Array.to_slice (Std.Array.repeat 20#usize 0#u8))
  match r with
  | .Err _ => ok none
  | .Ok n => do
    let cs ← (do
      let st ← fictionet_codec.checksum.Internet.new
      let st1 ← (buf.val.take n.val ++ toWire body).foldlM
        fictionet_codec.checksum.Internet.Insts.Fictionet_codecParseBytewise.byte st
      fictionet_codec.checksum.Internet.value st1)
    let buf' ← icmp.put16 buf 2#usize cs
    ok (some ((wire (buf'.val.take n.val)) ++ body))

private theorem finishEncode4_err {msg : icmp.Message} {body : FictionetSpec.Ip.Bytes}
    {e : icmp.Error} {buf : Slice U8}
    (hw : icmp.write { checksum := 0#u16, message := msg }
      (Array.to_slice (Std.Array.repeat 20#usize 0#u8)) = ok (.Err e, buf)) :
    finishEncode4 msg body = ok none := by
  unfold finishEncode4
  exact bind_eq_of hw rfl

private theorem finishEncode4_ok {msg : icmp.Message} {body : FictionetSpec.Ip.Bytes}
    {n : Usize} {buf buf' : Slice U8} {cs : U16}
    (hw : icmp.write { checksum := 0#u16, message := msg }
      (Array.to_slice (Std.Array.repeat 20#usize 0#u8)) = ok (.Ok n, buf))
    (hcs : (do
      let st ← fictionet_codec.checksum.Internet.new
      let st1 ← (buf.val.take n.val ++ toWire body).foldlM
        fictionet_codec.checksum.Internet.Insts.Fictionet_codecParseBytewise.byte st
      fictionet_codec.checksum.Internet.value st1) = ok cs)
    (hput : icmp.put16 buf 2#usize cs = ok buf') :
    finishEncode4 msg body = ok (some ((wire (buf'.val.take n.val)) ++ body)) := by
  unfold finishEncode4
  exact bind_eq_of hw (bind_eq_of hcs (bind_eq_of hput rfl))

private def finishEncode6 (s d : BitVec 128) (msg : icmp.Message) (body : FictionetSpec.Ip.Bytes) :
    Result (Option FictionetSpec.Ip.Bytes) := do
  let (r, buf) ← icmp.write { checksum := 0#u16, message := msg }
    (Array.to_slice (Std.Array.repeat 20#usize 0#u8))
  match r with
  | .Err _ => ok none
  | .Ok n => do
    let cs ← (do
      let st ← icmp.pseudo6 (UScalar.mk s) (UScalar.mk d)
        (UScalar.mk (BitVec.ofNat 32 (n.val + body.length)))
      let st1 ← (buf.val.take n.val ++ toWire body).foldlM
        fictionet_codec.checksum.Internet.Insts.Fictionet_codecParseBytewise.byte st
      fictionet_codec.checksum.Internet.value st1)
    let buf' ← icmp.put16 buf 2#usize cs
    ok (some ((wire (buf'.val.take n.val)) ++ body))

private theorem finishEncode6_err {s d : BitVec 128} {msg : icmp.Message} {body : FictionetSpec.Ip.Bytes}
    {e : icmp.Error} {buf : Slice U8}
    (hw : icmp.write { checksum := 0#u16, message := msg }
      (Array.to_slice (Std.Array.repeat 20#usize 0#u8)) = ok (.Err e, buf)) :
    finishEncode6 s d msg body = ok none := by
  unfold finishEncode6
  exact bind_eq_of hw rfl

private theorem finishEncode6_ok {s d : BitVec 128} {msg : icmp.Message} {body : FictionetSpec.Ip.Bytes}
    {n : Usize} {buf buf' : Slice U8} {cs : U16}
    (hw : icmp.write { checksum := 0#u16, message := msg }
      (Array.to_slice (Std.Array.repeat 20#usize 0#u8)) = ok (.Ok n, buf))
    (hcs : (do
      let st ← icmp.pseudo6 (UScalar.mk s) (UScalar.mk d)
        (UScalar.mk (BitVec.ofNat 32 (n.val + body.length)))
      let st1 ← (buf.val.take n.val ++ toWire body).foldlM
        fictionet_codec.checksum.Internet.Insts.Fictionet_codecParseBytewise.byte st
      fictionet_codec.checksum.Internet.value st1) = ok cs)
    (hput : icmp.put16 buf 2#usize cs = ok buf') :
    finishEncode6 s d msg body = ok (some ((wire (buf'.val.take n.val)) ++ body)) := by
  unfold finishEncode6
  exact bind_eq_of hw (bind_eq_of hcs (bind_eq_of hput rfl))

private def runEncode4 (x : Icmp4Message) : Result (Option FictionetSpec.Ip.Bytes) := do
  let prepared : Option (icmp.Message × FictionetSpec.Ip.Bytes) ←
    match x with
    | .echoReply c id sq data =>
      ok (if c = 0 then some (.V4EchoReply { identifier := UScalar.mk id, sequence := UScalar.mk sq }, data)
        else none)
    | .destinationUnreachable c mtu orig => do
      let okq ← icmp.valid_v4_quote (Slice.from (toWire (orig.take 60)) (slice_take60_le orig))
      ok (if okq then
        some (.V4DestinationUnreachable (UScalar.mk c)
          (match mtu with | none => .Unused | some v => .Mtu (UScalar.mk v)), orig)
        else none)
    | .sourceQuench _ orig => ok (some (.V4SourceQuench, orig))
    | .redirect c gw orig => do
      let okq ← icmp.valid_v4_quote (Slice.from (toWire (orig.take 60)) (slice_take60_le orig))
      ok (if okq then
        some (.V4Redirect (UScalar.mk c)
          (Std.Array.make 4#usize (Wire.beBytes 4 gw.toNat) (by simp [Wire.length_beBytes])), orig)
        else none)
    | .echo c id sq data =>
      ok (if c = 0 then some (.V4EchoRequest { identifier := UScalar.mk id, sequence := UScalar.mk sq }, data)
        else none)
    | .timeExceeded c orig => do
      let okq ← icmp.valid_v4_quote (Slice.from (toWire (orig.take 60)) (slice_take60_le orig))
      ok (if okq then some (.V4TimeExceeded (UScalar.mk c), orig) else none)
    | .parameterProblem c ptr orig => do
      let qslice := Slice.from (toWire (orig.take 60)) (slice_take60_le orig)
      let okq ← icmp.valid_v4_quote qslice
      if okq then ok (some (.V4ParameterProblem (UScalar.mk c) (UScalar.mk ptr), orig))
      else if c = 0 ∧ ptr = 0 then do
        let okr ← icmp.reportable_v4_bad_ihl qslice
        ok (if okr then some (.V4ParameterProblem (UScalar.mk c) (UScalar.mk ptr), orig) else none)
      else ok none
    | .timestamp c id sq o r t =>
      ok (if c = 0 then
        some (.V4TimestampRequest
          { echo := { identifier := UScalar.mk id, sequence := UScalar.mk sq },
            originate := UScalar.mk o, receive := UScalar.mk r, transmit := UScalar.mk t }, [])
        else none)
    | .timestampReply c id sq o r t =>
      ok (if c = 0 then
        some (.V4TimestampReply
          { echo := { identifier := UScalar.mk id, sequence := UScalar.mk sq },
            originate := UScalar.mk o, receive := UScalar.mk r, transmit := UScalar.mk t }, [])
        else none)
    | .informationRequest c id sq =>
      ok (if c = 0 then
        some (.V4InformationRequest { identifier := UScalar.mk id, sequence := UScalar.mk sq }, [])
        else none)
    | .informationReply c id sq =>
      ok (if c = 0 then
        some (.V4InformationReply { identifier := UScalar.mk id, sequence := UScalar.mk sq }, [])
        else none)
    | .unknown t c body => ok (some (.V4Unknown (UScalar.mk t) (UScalar.mk c), body))
  match prepared with
  | none => ok none
  | some (msg, body) => finishEncode4 msg body

private theorem runEncode4_spec_echo (isReq : Bool) (c : BitVec 8) (id sq : BitVec 16)
    (data : FictionetSpec.Ip.Bytes) :
    let x := match isReq with | true => Icmp4Message.echo c id sq data | false => Icmp4Message.echoReply c id sq data
    runEncode4 x ⦃ res =>
      (∀ b, res = some b → Icmp4Encodes x b) ∧
      ((∃ b, Icmp4Encodes x b) → ∃ b, res = some b) ⦄ := by
  cases isReq
  · dsimp only
    unfold runEncode4; dsimp only
    by_cases hc0 : c = 0
    · subst hc0
      obtain ⟨buf, cs, buf', hw, hcs, hput, hlen, hwc, hcv, hdrop, hb0, hb1, hbe⟩ :=
        write_stream4_ok (.V4EchoReply { identifier := UScalar.mk id, sequence := UScalar.mk sq })
          data .V4 0#u8 0#u8 8#usize rfl
          (check_sent_code_v4_ok 0#u8 0#u8 (Or.inr (Or.inr (Or.inr ⟨Or.inl rfl, rfl⟩))))
          rfl rfl (by scalar_tac)
      rw [ite_pos rfl, bind_ok]
      change finishEncode4 _ _ ⦃ _ ⦄
      rw [finishEncode4_ok hw hcs hput, WP.spec_ok]
      refine ⟨fun b hb => ?_, fun _ => ⟨_, rfl⟩⟩
      cases hb
      generalize (wire (buf'.val.take (8#usize).val)) ++ data = out at hlen hwc hcv hdrop hb0 hb1 hbe ⊢
      have hb0' : byteAt out 0 = 0 := hb0
      have hb1' : byteAt out 1 = 0 := hb1
      have hlen8 : out.length = 8 + data.length := hlen
      have hdrop8 : out.drop 8 = data := hdrop
      have hid : be16 out 4 = id.toNat := by
        rw [be16_of_byteAt_eq _ _ 4 hbe (by omega)]
        have h := be16_fields 0#u8 0#u8 0#u16 [] (Wire.beBytes 2 sq.toNat ++ toWire data) id.toNat id.isLt
        simpa only [fieldsOf, u16_zero_val, uscalar_mk_val, List.nil_append, List.length_nil, Nat.add_zero,
          List.append_assoc] using h
      have hsq : be16 out 6 = sq.toNat := by
        rw [be16_of_byteAt_eq _ _ 6 hbe (by omega)]
        have h := be16_fields 0#u8 0#u8 0#u16 (Wire.beBytes 2 id.toNat) (toWire data) sq.toNat sq.isLt
        simpa only [fieldsOf, u16_zero_val, uscalar_mk_val, Wire.length_beBytes, Nat.reduceAdd,
          List.append_assoc] using h
      refine ⟨fun err herr => ?_, ?_, hwc, by simp [icmpType, icmpCode, hb0', hb1', icmp4UnusedOctets], trivial, trivial⟩
      · cases err <;> simp [Icmp4HasError, icmpType, icmpCode, hb0', hb1', icmp4MinLength, icmp4FixedLength,
          icmp4CodeZeroTypes, hcv] at herr; omega
      · unfold icmp4Meaning
        simp [icmpType, icmpCode, hb0', hb1', icmp4MinLength, show ¬ out.length < 8 by omega, hid, hsq, hdrop8,
          ofNat16_toNat]
    · rw [ite_neg hc0, bind_ok]; rw [WP.spec_ok]
      refine ⟨fun _ h => (by cases h), ?_⟩
      rintro ⟨m, hnoerr, hmean, _⟩
      have hnotshort : ¬ m.length < icmp4MinLength (icmpType m) := hnoerr .truncated
      have ht : icmpType m = 0 := icmp4Meaning_type_0 hmean
      have hcode0 := icmp4_meaning_code0 hnoerr (by rw [← ht]; exact hnotshort) ht (by decide)
      unfold icmp4Meaning at hmean; simp only [hnotshort, ↓reduceIte] at hmean
      simp only [ht, ↓reduceIte, Option.some.injEq, Icmp4Message.echoReply.injEq] at hmean
      exact absurd (by rw [← hmean.1, hcode0]; rfl) hc0
  · dsimp only
    unfold runEncode4; dsimp only
    by_cases hc0 : c = 0
    · subst hc0
      obtain ⟨buf, cs, buf', hw, hcs, hput, hlen, hwc, hcv, hdrop, hb0, hb1, hbe⟩ :=
        write_stream4_ok (.V4EchoRequest { identifier := UScalar.mk id, sequence := UScalar.mk sq })
          data .V4 8#u8 0#u8 8#usize rfl
          (check_sent_code_v4_ok 8#u8 0#u8 (Or.inr (Or.inr (Or.inr ⟨Or.inr (Or.inl rfl), rfl⟩))))
          rfl rfl (by scalar_tac)
      rw [ite_pos rfl, bind_ok]
      change finishEncode4 _ _ ⦃ _ ⦄
      rw [finishEncode4_ok hw hcs hput, WP.spec_ok]
      refine ⟨fun b hb => ?_, fun _ => ⟨_, rfl⟩⟩
      cases hb
      generalize (wire (buf'.val.take (8#usize).val)) ++ data = out at hlen hwc hcv hdrop hb0 hb1 hbe ⊢
      have hb0' : byteAt out 0 = 8 := hb0
      have hb1' : byteAt out 1 = 0 := hb1
      have hlen8 : out.length = 8 + data.length := hlen
      have hdrop8 : out.drop 8 = data := hdrop
      have hid : be16 out 4 = id.toNat := by
        rw [be16_of_byteAt_eq _ _ 4 hbe (by omega)]
        have h := be16_fields 8#u8 0#u8 0#u16 [] (Wire.beBytes 2 sq.toNat ++ toWire data) id.toNat id.isLt
        simpa only [fieldsOf, u16_zero_val, uscalar_mk_val, List.nil_append, List.length_nil, Nat.add_zero,
          List.append_assoc] using h
      have hsq : be16 out 6 = sq.toNat := by
        rw [be16_of_byteAt_eq _ _ 6 hbe (by omega)]
        have h := be16_fields 8#u8 0#u8 0#u16 (Wire.beBytes 2 id.toNat) (toWire data) sq.toNat sq.isLt
        simpa only [fieldsOf, u16_zero_val, uscalar_mk_val, Wire.length_beBytes, Nat.reduceAdd,
          List.append_assoc] using h
      refine ⟨fun err herr => ?_, ?_, hwc, by simp [icmpType, icmpCode, hb0', hb1', icmp4UnusedOctets], trivial, trivial⟩
      · cases err <;> simp [Icmp4HasError, icmpType, icmpCode, hb0', hb1', icmp4MinLength, icmp4FixedLength,
          icmp4CodeZeroTypes, hcv] at herr; omega
      · unfold icmp4Meaning
        simp [icmpType, icmpCode, hb0', hb1', icmp4MinLength, show ¬ out.length < 8 by omega, hid, hsq, hdrop8,
          ofNat16_toNat]
    · rw [ite_neg hc0, bind_ok]; rw [WP.spec_ok]
      refine ⟨fun _ h => (by cases h), ?_⟩
      rintro ⟨m, hnoerr, hmean, _⟩
      have hnotshort : ¬ m.length < icmp4MinLength (icmpType m) := hnoerr .truncated
      have ht : icmpType m = 8 := icmp4Meaning_type_8 hmean
      have hcode0 := icmp4_meaning_code0 hnoerr (by rw [← ht]; exact hnotshort) ht (by decide)
      unfold icmp4Meaning at hmean; simp only [hnotshort, ↓reduceIte] at hmean
      simp only [ht, ↓reduceIte, OfNat.ofNat_ne_zero, Option.some.injEq, Icmp4Message.echo.injEq] at hmean
      exact absurd (by rw [← hmean.1, hcode0]; rfl) hc0

private theorem runEncode4_spec_fixed (x : Icmp4Message)
    (hfix : (∃ c id sq o r t, x = .timestamp c id sq o r t ∨ x = .timestampReply c id sq o r t) ∨
      (∃ c id sq, x = .informationRequest c id sq ∨ x = .informationReply c id sq)) :
    runEncode4 x ⦃ res =>
      (∀ b, res = some b → Icmp4Encodes x b) ∧
      ((∃ b, Icmp4Encodes x b) → ∃ b, res = some b) ⦄ := by
  rcases hfix with ⟨c, id, sq, o, r, t, rfl | rfl⟩ | ⟨c, id, sq, rfl | rfl⟩
  · unfold runEncode4; dsimp only
    by_cases hc0 : c = 0
    · subst hc0
      obtain ⟨buf, cs, buf', hw, hcs, hput, hlen, hwc, hcv, _, hb0, hb1, hbe⟩ :=
        write_stream4_ok (.V4TimestampRequest
          { echo := { identifier := UScalar.mk id, sequence := UScalar.mk sq },
            originate := UScalar.mk o, receive := UScalar.mk r, transmit := UScalar.mk t })
          [] .V4 13#u8 0#u8 20#usize rfl
          (check_sent_code_v4_ok 13#u8 0#u8 (Or.inr (Or.inr (Or.inr ⟨Or.inr (Or.inr (Or.inl rfl)), rfl⟩))))
          rfl rfl (by scalar_tac)
      rw [ite_pos rfl, bind_ok]
      change finishEncode4 _ _ ⦃ _ ⦄
      rw [finishEncode4_ok hw hcs hput, WP.spec_ok]
      refine ⟨fun b hb => ?_, fun _ => ⟨_, rfl⟩⟩; cases hb
      generalize (wire (buf'.val.take (20#usize).val)) ++ [] = out at hlen hwc hcv hb0 hb1 hbe ⊢
      have hb0' : byteAt out 0 = 13 := hb0
      have hb1' : byteAt out 1 = 0 := hb1
      have hlen20 : out.length = 20 := hlen
      have hid : be16 out 4 = id.toNat := by
        rw [be16_of_byteAt_eq _ _ 4 hbe (by omega)]
        have h := be16_fields 13#u8 0#u8 0#u16 []
          (Wire.beBytes 2 sq.toNat ++ Wire.beBytes 4 o.toNat ++ Wire.beBytes 4 r.toNat ++ Wire.beBytes 4 t.toNat ++ [])
          id.toNat id.isLt
        simpa only [fieldsOf, u16_zero_val, uscalar_mk_val, toWire, List.map_nil, List.nil_append, List.length_nil,
          Nat.add_zero, List.append_assoc] using h
      have hsq : be16 out 6 = sq.toNat := by
        rw [be16_of_byteAt_eq _ _ 6 hbe (by omega)]
        have h := be16_fields 13#u8 0#u8 0#u16 (Wire.beBytes 2 id.toNat)
          (Wire.beBytes 4 o.toNat ++ Wire.beBytes 4 r.toNat ++ Wire.beBytes 4 t.toNat ++ [])
          sq.toNat sq.isLt
        simpa only [fieldsOf, u16_zero_val, uscalar_mk_val, toWire, List.map_nil, Wire.length_beBytes, Nat.reduceAdd,
          List.append_assoc] using h
      have ho : be32 out 8 = o.toNat := by
        rw [be32_of_byteAt_eq _ _ 8 hbe (by omega)]
        have h := be32_fields 13#u8 0#u8 0#u16 (Wire.beBytes 2 id.toNat ++ Wire.beBytes 2 sq.toNat)
          (Wire.beBytes 4 r.toNat ++ Wire.beBytes 4 t.toNat ++ []) o.toNat o.isLt
        simpa only [fieldsOf, u16_zero_val, uscalar_mk_val, toWire, List.map_nil, List.length_append,
          Wire.length_beBytes, Nat.reduceAdd, List.append_assoc] using h
      have hr : be32 out 12 = r.toNat := by
        rw [be32_of_byteAt_eq _ _ 12 hbe (by omega)]
        have h := be32_fields 13#u8 0#u8 0#u16
          (Wire.beBytes 2 id.toNat ++ Wire.beBytes 2 sq.toNat ++ Wire.beBytes 4 o.toNat)
          (Wire.beBytes 4 t.toNat ++ []) r.toNat r.isLt
        simpa only [fieldsOf, u16_zero_val, uscalar_mk_val, toWire, List.map_nil, List.length_append,
          Wire.length_beBytes, Nat.reduceAdd, List.append_assoc] using h
      have ht : be32 out 16 = t.toNat := by
        rw [be32_of_byteAt_eq _ _ 16 hbe (by omega)]
        have h := be32_fields 13#u8 0#u8 0#u16
          (Wire.beBytes 2 id.toNat ++ Wire.beBytes 2 sq.toNat ++ Wire.beBytes 4 o.toNat ++ Wire.beBytes 4 r.toNat)
          [] t.toNat t.isLt
        simpa only [fieldsOf, u16_zero_val, uscalar_mk_val, toWire, List.map_nil, List.length_append,
          Wire.length_beBytes, Nat.reduceAdd, List.append_assoc] using h
      refine ⟨fun err herr => ?_, ?_, hwc, by simp [icmpType, icmpCode, hb0', hb1', icmp4UnusedOctets], trivial, trivial⟩
      · cases err <;> simp [Icmp4HasError, icmpType, icmpCode, hb0', hb1', icmp4MinLength, icmp4FixedLength,
          icmp4CodeZeroTypes, hlen20, hcv] at herr
      · unfold icmp4Meaning
        simp [icmpType, icmpCode, hb0', hb1', icmp4MinLength, hlen20, hid, hsq, ho, hr, ht,
          ofNat16_toNat, ofNat32_toNat]
    · rw [ite_neg hc0, bind_ok]; rw [WP.spec_ok]
      refine ⟨fun _ h => (by cases h), ?_⟩
      rintro ⟨m, hnoerr, hmean, _⟩
      have hnotshort : ¬ m.length < icmp4MinLength (icmpType m) := hnoerr .truncated
      have ht : icmpType m = 13 := icmp4Meaning_type_13 hmean
      have hcode0 := icmp4_meaning_code0 hnoerr (by rw [← ht]; exact hnotshort) ht (by decide)
      unfold icmp4Meaning at hmean; simp only [hnotshort, ↓reduceIte] at hmean
      simp only [ht, ↓reduceIte, OfNat.ofNat_ne_zero, Nat.reduceEqDiff, Option.some.injEq,
        Icmp4Message.timestamp.injEq] at hmean
      exact absurd (by rw [← hmean.1, hcode0]; rfl) hc0
  · unfold runEncode4; dsimp only
    by_cases hc0 : c = 0
    · subst hc0
      obtain ⟨buf, cs, buf', hw, hcs, hput, hlen, hwc, hcv, _, hb0, hb1, hbe⟩ :=
        write_stream4_ok (.V4TimestampReply
          { echo := { identifier := UScalar.mk id, sequence := UScalar.mk sq },
            originate := UScalar.mk o, receive := UScalar.mk r, transmit := UScalar.mk t })
          [] .V4 14#u8 0#u8 20#usize rfl
          (check_sent_code_v4_ok 14#u8 0#u8 (Or.inr (Or.inr (Or.inr ⟨Or.inr (Or.inr (Or.inr (Or.inl rfl))), rfl⟩))))
          rfl rfl (by scalar_tac)
      rw [ite_pos rfl, bind_ok]
      change finishEncode4 _ _ ⦃ _ ⦄
      rw [finishEncode4_ok hw hcs hput, WP.spec_ok]
      refine ⟨fun b hb => ?_, fun _ => ⟨_, rfl⟩⟩; cases hb
      generalize (wire (buf'.val.take (20#usize).val)) ++ [] = out at hlen hwc hcv hb0 hb1 hbe ⊢
      have hb0' : byteAt out 0 = 14 := hb0
      have hb1' : byteAt out 1 = 0 := hb1
      have hlen20 : out.length = 20 := hlen
      have hid : be16 out 4 = id.toNat := by
        rw [be16_of_byteAt_eq _ _ 4 hbe (by omega)]
        have h := be16_fields 14#u8 0#u8 0#u16 []
          (Wire.beBytes 2 sq.toNat ++ Wire.beBytes 4 o.toNat ++ Wire.beBytes 4 r.toNat ++ Wire.beBytes 4 t.toNat ++ [])
          id.toNat id.isLt
        simpa only [fieldsOf, u16_zero_val, uscalar_mk_val, toWire, List.map_nil, List.nil_append, List.length_nil,
          Nat.add_zero, List.append_assoc] using h
      have hsq : be16 out 6 = sq.toNat := by
        rw [be16_of_byteAt_eq _ _ 6 hbe (by omega)]
        have h := be16_fields 14#u8 0#u8 0#u16 (Wire.beBytes 2 id.toNat)
          (Wire.beBytes 4 o.toNat ++ Wire.beBytes 4 r.toNat ++ Wire.beBytes 4 t.toNat ++ [])
          sq.toNat sq.isLt
        simpa only [fieldsOf, u16_zero_val, uscalar_mk_val, toWire, List.map_nil, Wire.length_beBytes, Nat.reduceAdd,
          List.append_assoc] using h
      have ho : be32 out 8 = o.toNat := by
        rw [be32_of_byteAt_eq _ _ 8 hbe (by omega)]
        have h := be32_fields 14#u8 0#u8 0#u16 (Wire.beBytes 2 id.toNat ++ Wire.beBytes 2 sq.toNat)
          (Wire.beBytes 4 r.toNat ++ Wire.beBytes 4 t.toNat ++ []) o.toNat o.isLt
        simpa only [fieldsOf, u16_zero_val, uscalar_mk_val, toWire, List.map_nil, List.length_append,
          Wire.length_beBytes, Nat.reduceAdd, List.append_assoc] using h
      have hr : be32 out 12 = r.toNat := by
        rw [be32_of_byteAt_eq _ _ 12 hbe (by omega)]
        have h := be32_fields 14#u8 0#u8 0#u16
          (Wire.beBytes 2 id.toNat ++ Wire.beBytes 2 sq.toNat ++ Wire.beBytes 4 o.toNat)
          (Wire.beBytes 4 t.toNat ++ []) r.toNat r.isLt
        simpa only [fieldsOf, u16_zero_val, uscalar_mk_val, toWire, List.map_nil, List.length_append,
          Wire.length_beBytes, Nat.reduceAdd, List.append_assoc] using h
      have ht : be32 out 16 = t.toNat := by
        rw [be32_of_byteAt_eq _ _ 16 hbe (by omega)]
        have h := be32_fields 14#u8 0#u8 0#u16
          (Wire.beBytes 2 id.toNat ++ Wire.beBytes 2 sq.toNat ++ Wire.beBytes 4 o.toNat ++ Wire.beBytes 4 r.toNat)
          [] t.toNat t.isLt
        simpa only [fieldsOf, u16_zero_val, uscalar_mk_val, toWire, List.map_nil, List.length_append,
          Wire.length_beBytes, Nat.reduceAdd, List.append_assoc] using h
      refine ⟨fun err herr => ?_, ?_, hwc, by simp [icmpType, icmpCode, hb0', hb1', icmp4UnusedOctets], trivial, trivial⟩
      · cases err <;> simp [Icmp4HasError, icmpType, icmpCode, hb0', hb1', icmp4MinLength, icmp4FixedLength,
          icmp4CodeZeroTypes, hlen20, hcv] at herr
      · unfold icmp4Meaning
        simp [icmpType, icmpCode, hb0', hb1', icmp4MinLength, hlen20, hid, hsq, ho, hr, ht,
          ofNat16_toNat, ofNat32_toNat]
    · rw [ite_neg hc0, bind_ok]; rw [WP.spec_ok]
      refine ⟨fun _ h => (by cases h), ?_⟩
      rintro ⟨m, hnoerr, hmean, _⟩
      have hnotshort : ¬ m.length < icmp4MinLength (icmpType m) := hnoerr .truncated
      have ht : icmpType m = 14 := icmp4Meaning_type_14 hmean
      have hcode0 := icmp4_meaning_code0 hnoerr (by rw [← ht]; exact hnotshort) ht (by decide)
      unfold icmp4Meaning at hmean; simp only [hnotshort, ↓reduceIte] at hmean
      simp only [ht, ↓reduceIte, OfNat.ofNat_ne_zero, Nat.reduceEqDiff, Option.some.injEq,
        Icmp4Message.timestampReply.injEq] at hmean
      exact absurd (by rw [← hmean.1, hcode0]; rfl) hc0
  · unfold runEncode4; dsimp only
    by_cases hc0 : c = 0
    · subst hc0
      obtain ⟨buf, cs, buf', hw, hcs, hput, hlen, hwc, hcv, _, hb0, hb1, hbe⟩ :=
        write_stream4_ok (.V4InformationRequest { identifier := UScalar.mk id, sequence := UScalar.mk sq })
          [] .V4 15#u8 0#u8 8#usize rfl
          (check_sent_code_v4_ok 15#u8 0#u8 (Or.inr (Or.inr (Or.inr ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), rfl⟩))))
          rfl rfl (by scalar_tac)
      rw [ite_pos rfl, bind_ok]
      change finishEncode4 _ _ ⦃ _ ⦄
      rw [finishEncode4_ok hw hcs hput, WP.spec_ok]
      refine ⟨fun b hb => ?_, fun _ => ⟨_, rfl⟩⟩; cases hb
      generalize (wire (buf'.val.take (8#usize).val)) ++ [] = out at hlen hwc hcv hb0 hb1 hbe ⊢
      have hb0' : byteAt out 0 = 15 := hb0
      have hb1' : byteAt out 1 = 0 := hb1
      have hlen8 : out.length = 8 := hlen
      have hid : be16 out 4 = id.toNat := by
        rw [be16_of_byteAt_eq _ _ 4 hbe (by omega)]
        have h := be16_fields 15#u8 0#u8 0#u16 [] (Wire.beBytes 2 sq.toNat ++ []) id.toNat id.isLt
        simpa only [fieldsOf, u16_zero_val, uscalar_mk_val, toWire, List.map_nil, List.nil_append, List.length_nil,
          Nat.add_zero, List.append_assoc] using h
      have hsq : be16 out 6 = sq.toNat := by
        rw [be16_of_byteAt_eq _ _ 6 hbe (by omega)]
        have h := be16_fields 15#u8 0#u8 0#u16 (Wire.beBytes 2 id.toNat) [] sq.toNat sq.isLt
        simpa only [fieldsOf, u16_zero_val, uscalar_mk_val, toWire, List.map_nil, Wire.length_beBytes, Nat.reduceAdd,
          List.append_assoc] using h
      refine ⟨fun err herr => ?_, ?_, hwc, by simp [icmpType, icmpCode, hb0', hb1', icmp4UnusedOctets], trivial, trivial⟩
      · cases err <;> simp [Icmp4HasError, icmpType, icmpCode, hb0', hb1', icmp4MinLength, icmp4FixedLength,
          icmp4CodeZeroTypes, hlen8, hcv] at herr
      · unfold icmp4Meaning
        simp [icmpType, icmpCode, hb0', hb1', icmp4MinLength, hlen8, hid, hsq, ofNat16_toNat]
    · rw [ite_neg hc0, bind_ok]; rw [WP.spec_ok]
      refine ⟨fun _ h => (by cases h), ?_⟩
      rintro ⟨m, hnoerr, hmean, _⟩
      have hnotshort : ¬ m.length < icmp4MinLength (icmpType m) := hnoerr .truncated
      have ht : icmpType m = 15 := icmp4Meaning_type_15 hmean
      have hcode0 := icmp4_meaning_code0 hnoerr (by rw [← ht]; exact hnotshort) ht (by decide)
      unfold icmp4Meaning at hmean; simp only [hnotshort, ↓reduceIte] at hmean
      simp only [ht, ↓reduceIte, OfNat.ofNat_ne_zero, Nat.reduceEqDiff, Option.some.injEq,
        Icmp4Message.informationRequest.injEq] at hmean
      exact absurd (by rw [← hmean.1, hcode0]; rfl) hc0
  · unfold runEncode4; dsimp only
    by_cases hc0 : c = 0
    · subst hc0
      obtain ⟨buf, cs, buf', hw, hcs, hput, hlen, hwc, hcv, _, hb0, hb1, hbe⟩ :=
        write_stream4_ok (.V4InformationReply { identifier := UScalar.mk id, sequence := UScalar.mk sq })
          [] .V4 16#u8 0#u8 8#usize rfl
          (check_sent_code_v4_ok 16#u8 0#u8 (Or.inr (Or.inr (Or.inr ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))), rfl⟩))))
          rfl rfl (by scalar_tac)
      rw [ite_pos rfl, bind_ok]
      change finishEncode4 _ _ ⦃ _ ⦄
      rw [finishEncode4_ok hw hcs hput, WP.spec_ok]
      refine ⟨fun b hb => ?_, fun _ => ⟨_, rfl⟩⟩; cases hb
      generalize (wire (buf'.val.take (8#usize).val)) ++ [] = out at hlen hwc hcv hb0 hb1 hbe ⊢
      have hb0' : byteAt out 0 = 16 := hb0
      have hb1' : byteAt out 1 = 0 := hb1
      have hlen8 : out.length = 8 := hlen
      have hid : be16 out 4 = id.toNat := by
        rw [be16_of_byteAt_eq _ _ 4 hbe (by omega)]
        have h := be16_fields 16#u8 0#u8 0#u16 [] (Wire.beBytes 2 sq.toNat ++ []) id.toNat id.isLt
        simpa only [fieldsOf, u16_zero_val, uscalar_mk_val, toWire, List.map_nil, List.nil_append, List.length_nil,
          Nat.add_zero, List.append_assoc] using h
      have hsq : be16 out 6 = sq.toNat := by
        rw [be16_of_byteAt_eq _ _ 6 hbe (by omega)]
        have h := be16_fields 16#u8 0#u8 0#u16 (Wire.beBytes 2 id.toNat) [] sq.toNat sq.isLt
        simpa only [fieldsOf, u16_zero_val, uscalar_mk_val, toWire, List.map_nil, Wire.length_beBytes, Nat.reduceAdd,
          List.append_assoc] using h
      refine ⟨fun err herr => ?_, ?_, hwc, by simp [icmpType, icmpCode, hb0', hb1', icmp4UnusedOctets], trivial, trivial⟩
      · cases err <;> simp [Icmp4HasError, icmpType, icmpCode, hb0', hb1', icmp4MinLength, icmp4FixedLength,
          icmp4CodeZeroTypes, hlen8, hcv] at herr
      · unfold icmp4Meaning
        simp [icmpType, icmpCode, hb0', hb1', icmp4MinLength, hlen8, hid, hsq, ofNat16_toNat]
    · rw [ite_neg hc0, bind_ok]; rw [WP.spec_ok]
      refine ⟨fun _ h => (by cases h), ?_⟩
      rintro ⟨m, hnoerr, hmean, _⟩
      have hnotshort : ¬ m.length < icmp4MinLength (icmpType m) := hnoerr .truncated
      have ht : icmpType m = 16 := icmp4Meaning_type_16 hmean
      have hcode0 := icmp4_meaning_code0 hnoerr (by rw [← ht]; exact hnotshort) ht (by decide)
      unfold icmp4Meaning at hmean; simp only [hnotshort, ↓reduceIte] at hmean
      simp only [ht, ↓reduceIte, OfNat.ofNat_ne_zero, Nat.reduceEqDiff, Option.some.injEq,
        Icmp4Message.informationReply.injEq] at hmean
      exact absurd (by rw [← hmean.1, hcode0]; rfl) hc0

private theorem runEncode4_spec_error (x : Icmp4Message)
    (herr : (∃ c mtu orig, x = .destinationUnreachable c mtu orig) ∨
      (∃ c gw orig, x = .redirect c gw orig) ∨
      (∃ c orig, x = .timeExceeded c orig) ∨
      (∃ c ptr orig, x = .parameterProblem c ptr orig)) :
    runEncode4 x ⦃ res =>
      (∀ b, res = some b → Icmp4Encodes x b) ∧
      ((∃ b, Icmp4Encodes x b) → ∃ b, res = some b) ⦄ := by
  rcases herr with ⟨c, mtu, orig, rfl⟩ | ⟨c, gw, orig, rfl⟩ | ⟨c, orig, rfl⟩ | ⟨c, ptr, orig, rfl⟩
  · unfold runEncode4; dsimp only
    obtain ⟨qv, hqv, hqvp⟩ := ok_of_spec (valid_v4_quote_spec (Slice.from (toWire (orig.take 60)) (slice_take60_le orig)))
    rw [hqv, bind_ok]
    cases qv with
    | false =>
      rw [ite_neg Bool.false_ne_true, bind_ok, WP.spec_ok]
      refine ⟨fun _ h => (by cases h), ?_⟩
      rintro ⟨m, _, _, _, _, hq, _⟩
      exact absurd (hqvp.mpr (by rw [Slice.from_val, wire_toWire]; exact (valid_v4_quote_take60 orig).mpr hq))
        Bool.false_ne_true
    | true =>
      have hq : orig.length ≥ 20 ∧ v4Version orig = 4 ∧ v4Ihl orig ≥ 5 ∧ orig.length ≥ v4HeaderLen orig := by
        have h1 := hqvp.mp rfl; rw [Slice.from_val, wire_toWire] at h1; exact (valid_v4_quote_take60 orig).mp h1
      set nmtu : icmp.NextHopMtu := match mtu with | none => .Unused | some v => .Mtu (UScalar.mk v)
      simp only [↓reduceIte, bind_ok]
      change finishEncode4 _ _ ⦃ _ ⦄
      obtain ⟨⟨r, buf0⟩, hw0, hwp0⟩ := ok_of_spec (write_ok_cases
        { checksum := 0#u16, message := .V4DestinationUnreachable (UScalar.mk c) nmtu }
        (Array.to_slice (Std.Array.repeat 20#usize 0#u8)))
      cases r with
      | Err _ =>
        rw [finishEncode4_err hw0, WP.spec_ok]
        refine ⟨fun _ h => (by cases h), ?_⟩
        rintro ⟨m, hnoerr, hmean, _, _, _, hc15⟩
        have hnotshort : ¬ m.length < icmp4MinLength (icmpType m) := hnoerr .truncated
        have ht : icmpType m = 3 := icmp4Meaning_type_3 hmean
        unfold icmp4Meaning at hmean; simp only [hnotshort, ↓reduceIte] at hmean
        simp only [ht, ↓reduceIte, OfNat.ofNat_ne_zero, Nat.reduceEqDiff, Option.some.injEq,
          Icmp4Message.destinationUnreachable.injEq] at hmean
        have hcode_val : icmpCode m = c.toNat := by
          have hlt256 : icmpCode m < 256 := byteAt_lt m 1
          rw [← hmean.1]; simp [Nat.mod_eq_of_lt hlt256]
        have hmtu_ok : icmp.check_next_hop_mtu (.V4DestinationUnreachable (UScalar.mk c) nmtu) = ok (.Ok ()) := by
          cases mtu with
          | none =>
            have hne4 : icmpCode m ≠ 4 := fun e => by have h2 := hmean.2.1; simp [e] at h2
            have hne4' : (UScalar.mk c : U8) ≠ 4#u8 := fun e => hne4 (by rw [hcode_val]; exact congrArg UScalar.val e)
            simp [nmtu, icmp.check_next_hop_mtu, hne4']
          | some v =>
            have heq4 : icmpCode m = 4 := by by_contra hne; have h2 := hmean.2.1; simp [hne] at h2
            have heq4' : (UScalar.mk c : U8) = 4#u8 := UScalar.eq_of_val_eq (by show c.toNat = 4; omega)
            simp [nmtu, icmp.check_next_hop_mtu, heq4']
        obtain ⟨buf1, hw1, _⟩ := write_zero_buffer_ok (.V4DestinationUnreachable (UScalar.mk c) nmtu)
          .V4 3#u8 (UScalar.mk c) 8#usize rfl
          (check_sent_code_v4_ok 3#u8 (UScalar.mk c) (Or.inl ⟨rfl, hc15⟩)) hmtu_ok rfl (by scalar_tac)
        rw [hw1] at hw0
        have := (Prod.mk.inj (ok_inj hw0)).1
        cases this
      | Ok n =>
        obtain ⟨fam, k, c', hkc, hsc, hmtu, hsl, _, _, _, _⟩ := hwp0
        simp [icmp.kind_and_code] at hkc; obtain ⟨rfl, rfl, rfl⟩ := hkc
        simp [icmp.sent_length] at hsl; subst hsl
        have hc15 : c.toNat ≤ 15 := (sent_code_v4 3#u8 (UScalar.mk c) hsc).2.1 rfl
        have hc4_iff : c.toNat = 4 ↔ mtu.isSome := by
          cases mtu with
          | none =>
            simp only [Option.isSome_none, Bool.false_eq_true, iff_false]
            intro e; have : (UScalar.mk c : U8) = 4#u8 := UScalar.eq_of_val_eq e
            simp [nmtu, icmp.check_next_hop_mtu, this] at hmtu
          | some v =>
            simp only [Option.isSome_some, iff_true]
            by_cases hc4 : (UScalar.mk c : U8) = 4#u8
            · exact congrArg UScalar.val hc4
            · simp [nmtu, icmp.check_next_hop_mtu, hc4] at hmtu
        obtain ⟨buf, cs, buf', hw, hcs, hput, hlen, hwc, hcv, hdrop, hb0, hb1, hbe⟩ :=
          write_stream4_ok (.V4DestinationUnreachable (UScalar.mk c) nmtu) orig
            .V4 3#u8 (UScalar.mk c) 8#usize rfl hsc hmtu rfl (by scalar_tac)
        rw [finishEncode4_ok hw hcs hput, WP.spec_ok]
        refine ⟨fun b hb => ?_, fun _ => ⟨_, rfl⟩⟩; cases hb
        generalize (wire (buf'.val.take (8#usize).val)) ++ orig = out at hlen hwc hcv hdrop hb0 hb1 hbe ⊢
        have hb0' : byteAt out 0 = 3 := hb0
        have hb1' : byteAt out 1 = c.toNat := hb1
        have hlen8 : out.length = 8 + orig.length := hlen
        have hdrop8 : out.drop 8 = orig := hdrop
        have hw4 : be32 out 4 =
            match mtu with | none => 0 | some v => v.toNat := by
          rw [be32_of_byteAt_eq _ _ 4 hbe (by omega)]
          cases mtu with
          | none =>
            have h := be32_fields 3#u8 (UScalar.mk c) 0#u16 [] (toWire orig) 0 (by norm_num)
            simpa only [nmtu, fieldsOf, u16_zero_val, uscalar_mk_val, List.nil_append, List.length_nil,
              Nat.add_zero, List.append_assoc] using h
          | some v =>
            have h := be32_fields 3#u8 (UScalar.mk c) 0#u16 [] (toWire orig) v.toNat (by have := v.isLt; omega)
            simpa only [nmtu, fieldsOf, u16_zero_val, uscalar_mk_val, List.nil_append, List.length_nil,
              Nat.add_zero, List.append_assoc] using h
        have hq20 := hq.1; have hqhl := hq.2.2.2
        refine ⟨fun err herr => ?_, ?_, hwc, ?_, hq, hc15⟩
        · cases err <;> simp [Icmp4HasError, icmpType, icmpCode, hb0', hb1', icmp4MinLength, icmp4FixedLength,
            icmp4CodeZeroTypes, hcv, hdrop8] at herr <;> omega
        · unfold icmp4Meaning
          have hns : ¬ out.length < icmp4MinLength 3 := by
            simp [icmp4MinLength]; omega
          simp only [icmpType, icmpCode, hb0', hb1', hdrop8, hns, ↓reduceIte,
            OfNat.ofNat_ne_zero, Nat.reduceEqDiff, ofNat8_toNat]
          cases mtu with
          | none =>
            have hne : c.toNat ≠ 4 := fun e => Bool.false_ne_true (hc4_iff.mp e)
            simp [hne]
          | some v =>
            have heq : c.toNat = 4 := hc4_iff.mpr rfl
            rw [be32_eq] at hw4
            change ((byteAt out 4 * 256 + byteAt out 5) * 256 + byteAt out 6) * 256 + byteAt out 7 = v.toNat at hw4
            have hbe6 : be16 out 6 = v.toNat := by
              rw [be16_eq]; change byteAt out 6 * 256 + byteAt out 7 = v.toNat
              exact be16_of_be32_lt v.isLt hw4
            simp [heq, hbe6, ofNat16_toNat]
        · intro k' hk'
          simp only [icmpType, icmpCode, hb0', hb1', icmp4UnusedOctets] at hk'
          rw [be32_eq] at hw4
          simp only [Nat.reduceAdd] at hw4
          have := byteAt_lt out 4; have := byteAt_lt out 5; have := byteAt_lt out 6; have := byteAt_lt out 7
          cases mtu with
          | none =>
            have hne : c.toNat ≠ 4 := fun e => Bool.false_ne_true (hc4_iff.mp e)
            dsimp only at hw4
            simp [hne] at hk'; rcases hk' with rfl | rfl | rfl | rfl <;> omega
          | some v =>
            have heq : c.toNat = 4 := hc4_iff.mpr rfl
            dsimp only at hw4
            have hvlt := v.isLt
            simp [heq] at hk'; rcases hk' with rfl | rfl <;> omega
  · unfold runEncode4; dsimp only
    obtain ⟨qv, hqv, hqvp⟩ := ok_of_spec (valid_v4_quote_spec (Slice.from (toWire (orig.take 60)) (slice_take60_le orig)))
    rw [hqv, bind_ok]
    cases qv with
    | false =>
      rw [ite_neg Bool.false_ne_true, bind_ok, WP.spec_ok]
      refine ⟨fun _ h => (by cases h), ?_⟩
      rintro ⟨m, _, _, _, _, hq, _⟩
      exact absurd (hqvp.mpr (by rw [Slice.from_val, wire_toWire]; exact (valid_v4_quote_take60 orig).mpr hq))
        Bool.false_ne_true
    | true =>
      have hq : orig.length ≥ 20 ∧ v4Version orig = 4 ∧ v4Ihl orig ≥ 5 ∧ orig.length ≥ v4HeaderLen orig := by
        have h1 := hqvp.mp rfl; rw [Slice.from_val, wire_toWire] at h1; exact (valid_v4_quote_take60 orig).mp h1
      set garr := Std.Array.make 4#usize (Wire.beBytes 4 gw.toNat) (by simp [Wire.length_beBytes])
      simp only [↓reduceIte, bind_ok]
      change finishEncode4 _ _ ⦃ _ ⦄
      obtain ⟨⟨r, buf0⟩, hw0, hwp0⟩ := ok_of_spec (write_ok_cases
        { checksum := 0#u16, message := .V4Redirect (UScalar.mk c) garr }
        (Array.to_slice (Std.Array.repeat 20#usize 0#u8)))
      cases r with
      | Err _ =>
        rw [finishEncode4_err hw0, WP.spec_ok]
        refine ⟨fun _ h => (by cases h), ?_⟩
        rintro ⟨m, _, _, _, _, _, hc3⟩
        obtain ⟨buf1, hw1, _⟩ := write_zero_buffer_ok (.V4Redirect (UScalar.mk c) garr)
          .V4 5#u8 (UScalar.mk c) 8#usize rfl
          (check_sent_code_v4_ok 5#u8 (UScalar.mk c) (Or.inr (Or.inl ⟨rfl, hc3⟩))) rfl rfl (by scalar_tac)
        rw [hw1] at hw0; cases (Prod.mk.inj (ok_inj hw0)).1
      | Ok n =>
        obtain ⟨fam, k, c', hkc, hsc, hmtu, hsl, _, _, _, _⟩ := hwp0
        simp [icmp.kind_and_code] at hkc; obtain ⟨rfl, rfl, rfl⟩ := hkc
        simp [icmp.sent_length] at hsl; subst hsl
        have hc3 : c.toNat ≤ 3 := (sent_code_v4 5#u8 (UScalar.mk c) hsc).2.2.1 rfl
        obtain ⟨buf, cs, buf', hw, hcs, hput, hlen, hwc, hcv, hdrop, hb0, hb1, hbe⟩ :=
          write_stream4_ok (.V4Redirect (UScalar.mk c) garr) orig
            .V4 5#u8 (UScalar.mk c) 8#usize rfl hsc hmtu rfl (by scalar_tac)
        rw [finishEncode4_ok hw hcs hput, WP.spec_ok]
        refine ⟨fun b hb => ?_, fun _ => ⟨_, rfl⟩⟩; cases hb
        generalize (wire (buf'.val.take (8#usize).val)) ++ orig = out at hlen hwc hcv hdrop hb0 hb1 hbe ⊢
        have hb0' : byteAt out 0 = 5 := hb0
        have hb1' : byteAt out 1 = c.toNat := hb1
        have hlen8 : out.length = 8 + orig.length := hlen
        have hdrop8 : out.drop 8 = orig := hdrop
        have hgw : be32 out 4 = gw.toNat := by
          rw [be32_of_byteAt_eq _ _ 4 hbe (by omega)]
          have h := be32_fields 5#u8 (UScalar.mk c) 0#u16 [] (toWire orig) gw.toNat gw.isLt
          simpa only [garr, fieldsOf, u16_zero_val, uscalar_mk_val, array_make_val, List.nil_append,
            List.length_nil, Nat.add_zero, List.append_assoc] using h
        have hq20 := hq.1; have hqhl := hq.2.2.2
        refine ⟨fun err herr => ?_, ?_, hwc, by simp [icmpType, icmpCode, hb0', hb1', icmp4UnusedOctets], hq, hc3⟩
        · cases err <;> simp [Icmp4HasError, icmpType, icmpCode, hb0', hb1', icmp4MinLength, icmp4FixedLength,
            icmp4CodeZeroTypes, hcv, hdrop8] at herr <;> omega
        · unfold icmp4Meaning
          simp [icmpType, icmpCode, hb0', hb1', icmp4MinLength, show ¬ out.length < 8 by omega, hdrop8, hgw,
            ofNat8_toNat, ofNat32_toNat]
  · unfold runEncode4; dsimp only
    obtain ⟨qv, hqv, hqvp⟩ := ok_of_spec (valid_v4_quote_spec (Slice.from (toWire (orig.take 60)) (slice_take60_le orig)))
    rw [hqv, bind_ok]
    cases qv with
    | false =>
      rw [ite_neg Bool.false_ne_true, bind_ok, WP.spec_ok]
      refine ⟨fun _ h => (by cases h), ?_⟩
      rintro ⟨m, _, _, _, _, hq, _⟩
      exact absurd (hqvp.mpr (by rw [Slice.from_val, wire_toWire]; exact (valid_v4_quote_take60 orig).mpr hq))
        Bool.false_ne_true
    | true =>
      have hq : orig.length ≥ 20 ∧ v4Version orig = 4 ∧ v4Ihl orig ≥ 5 ∧ orig.length ≥ v4HeaderLen orig := by
        have h1 := hqvp.mp rfl; rw [Slice.from_val, wire_toWire] at h1; exact (valid_v4_quote_take60 orig).mp h1
      simp only [↓reduceIte, bind_ok]
      change finishEncode4 _ _ ⦃ _ ⦄
      obtain ⟨⟨r, buf0⟩, hw0, hwp0⟩ := ok_of_spec (write_ok_cases
        { checksum := 0#u16, message := .V4TimeExceeded (UScalar.mk c) }
        (Array.to_slice (Std.Array.repeat 20#usize 0#u8)))
      cases r with
      | Err _ =>
        rw [finishEncode4_err hw0, WP.spec_ok]
        refine ⟨fun _ h => (by cases h), ?_⟩
        rintro ⟨m, _, _, _, _, _, hc1⟩
        obtain ⟨buf1, hw1, _⟩ := write_zero_buffer_ok (.V4TimeExceeded (UScalar.mk c))
          .V4 11#u8 (UScalar.mk c) 8#usize rfl
          (check_sent_code_v4_ok 11#u8 (UScalar.mk c) (Or.inr (Or.inr (Or.inl ⟨Or.inl rfl, hc1⟩)))) rfl rfl (by scalar_tac)
        rw [hw1] at hw0; cases (Prod.mk.inj (ok_inj hw0)).1
      | Ok n =>
        obtain ⟨fam, k, c', hkc, hsc, hmtu, hsl, _, _, _, _⟩ := hwp0
        simp [icmp.kind_and_code] at hkc; obtain ⟨rfl, rfl, rfl⟩ := hkc
        simp [icmp.sent_length] at hsl; subst hsl
        have hc1 : c.toNat ≤ 1 := (sent_code_v4 11#u8 (UScalar.mk c) hsc).2.2.2.1 (Or.inl rfl)
        obtain ⟨buf, cs, buf', hw, hcs, hput, hlen, hwc, hcv, hdrop, hb0, hb1, hbe⟩ :=
          write_stream4_ok (.V4TimeExceeded (UScalar.mk c)) orig
            .V4 11#u8 (UScalar.mk c) 8#usize rfl hsc hmtu rfl (by scalar_tac)
        rw [finishEncode4_ok hw hcs hput, WP.spec_ok]
        refine ⟨fun b hb => ?_, fun _ => ⟨_, rfl⟩⟩; cases hb
        generalize (wire (buf'.val.take (8#usize).val)) ++ orig = out at hlen hwc hcv hdrop hb0 hb1 hbe ⊢
        have hb0' : byteAt out 0 = 11 := hb0
        have hb1' : byteAt out 1 = c.toNat := hb1
        have hlen8 : out.length = 8 + orig.length := hlen
        have hdrop8 : out.drop 8 = orig := hdrop
        have hw4 : be32 out 4 = 0 := by
          rw [be32_of_byteAt_eq _ _ 4 hbe (by omega)]
          have h := be32_fields 11#u8 (UScalar.mk c) 0#u16 [] (toWire orig) 0 (by norm_num)
          simpa only [fieldsOf, u16_zero_val, uscalar_mk_val, List.nil_append, List.length_nil,
            Nat.add_zero, List.append_assoc] using h
        have hq20 := hq.1; have hqhl := hq.2.2.2
        refine ⟨fun err herr => ?_, ?_, hwc, ?_, hq, hc1⟩
        · cases err <;> simp [Icmp4HasError, icmpType, icmpCode, hb0', hb1', icmp4MinLength, icmp4FixedLength,
            icmp4CodeZeroTypes, hcv, hdrop8] at herr <;> omega
        · unfold icmp4Meaning
          simp [icmpType, icmpCode, hb0', hb1', icmp4MinLength, show ¬ out.length < 8 by omega, hdrop8, ofNat8_toNat]
        · intro k' hk'
          simp only [icmpType, icmpCode, hb0', hb1', icmp4UnusedOctets] at hk'
          rw [be32_eq] at hw4; simp only [Nat.reduceAdd] at hw4
          have := byteAt_lt out 4; have := byteAt_lt out 5; have := byteAt_lt out 6; have := byteAt_lt out 7
          simp at hk'; rcases hk' with rfl | rfl | rfl | rfl <;> omega
  · unfold runEncode4; dsimp only
    set qslice := Slice.from (toWire (orig.take 60)) (slice_take60_le orig)
    have htail :
        ((orig.length ≥ 20 ∧ v4Version orig = 4 ∧ v4Ihl orig ≥ 5 ∧ orig.length ≥ v4HeaderLen orig) ∨
          (c.toNat = 0 ∧ ptr.toNat = 0 ∧ V4BadIhlReportable orig)) →
        finishEncode4 (.V4ParameterProblem (UScalar.mk c) (UScalar.mk ptr)) orig ⦃ res =>
          (∀ b, res = some b → Icmp4Encodes (.parameterProblem c ptr orig) b) ∧
          ((∃ b, Icmp4Encodes (.parameterProblem c ptr orig) b) → ∃ b, res = some b) ⦄ := by
      intro hdata
      obtain ⟨⟨r, buf0⟩, hw0, hwp0⟩ := ok_of_spec (write_ok_cases
        { checksum := 0#u16, message := .V4ParameterProblem (UScalar.mk c) (UScalar.mk ptr) }
        (Array.to_slice (Std.Array.repeat 20#usize 0#u8)))
      cases r with
      | Err _ =>
        rw [finishEncode4_err hw0, WP.spec_ok]
        refine ⟨fun _ h => (by cases h), ?_⟩
        rintro ⟨m, _, _, _, _, _, hc1⟩
        obtain ⟨buf1, hw1, _⟩ := write_zero_buffer_ok (.V4ParameterProblem (UScalar.mk c) (UScalar.mk ptr))
          .V4 12#u8 (UScalar.mk c) 8#usize rfl
          (check_sent_code_v4_ok 12#u8 (UScalar.mk c) (Or.inr (Or.inr (Or.inl ⟨Or.inr rfl, hc1⟩)))) rfl rfl (by scalar_tac)
        rw [hw1] at hw0; cases (Prod.mk.inj (ok_inj hw0)).1
      | Ok n =>
        obtain ⟨fam, k, c', hkc, hsc, hmtu, hsl, _, _, _, _⟩ := hwp0
        simp [icmp.kind_and_code] at hkc; obtain ⟨rfl, rfl, rfl⟩ := hkc
        simp [icmp.sent_length] at hsl; subst hsl
        have hc1 : c.toNat ≤ 1 := (sent_code_v4 12#u8 (UScalar.mk c) hsc).2.2.2.1 (Or.inr rfl)
        obtain ⟨buf, cs, buf', hw, hcs, hput, hlen, hwc, hcv, hdrop, hb0, hb1, hbe⟩ :=
          write_stream4_ok (.V4ParameterProblem (UScalar.mk c) (UScalar.mk ptr)) orig
            .V4 12#u8 (UScalar.mk c) 8#usize rfl hsc hmtu rfl (by scalar_tac)
        rw [finishEncode4_ok hw hcs hput, WP.spec_ok]
        refine ⟨fun b hb => ?_, fun _ => ⟨_, rfl⟩⟩; cases hb
        generalize (wire (buf'.val.take (8#usize).val)) ++ orig = out at hlen hwc hcv hdrop hb0 hb1 hbe ⊢
        have hb0' : byteAt out 0 = 12 := hb0
        have hb1' : byteAt out 1 = c.toNat := hb1
        have hlen8 : out.length = 8 + orig.length := hlen
        have hdrop8 : out.drop 8 = orig := hdrop
        have hw4 : be32 out 4 = ptr.toNat * 2 ^ 24 := by
          rw [be32_of_byteAt_eq _ _ 4 hbe (by omega)]
          have h := be32_fields 12#u8 (UScalar.mk c) 0#u16 [] (toWire orig) (ptr.toNat * 2 ^ 24)
            (by have := ptr.isLt; omega)
          simpa only [fieldsOf, u16_zero_val, uscalar_mk_val, List.nil_append, List.length_nil,
            Nat.add_zero, List.append_assoc] using h
        have h4 : byteAt out 4 = ptr.toNat ∧ byteAt out 5 = 0 ∧ byteAt out 6 = 0 ∧ byteAt out 7 = 0 := by
          rw [be32_eq] at hw4; simp only [Nat.reduceAdd] at hw4
          have := byteAt_lt out 4; have := byteAt_lt out 5; have := byteAt_lt out 6; have := byteAt_lt out 7
          have := ptr.isLt
          refine ⟨by omega, by omega, by omega, by omega⟩
        refine ⟨fun err herr => ?_, ?_, hwc, ?_, hdata, hc1⟩
        · cases err <;> simp [Icmp4HasError, icmpType, icmpCode, hb0', hb1', icmp4MinLength, icmp4FixedLength,
            icmp4CodeZeroTypes, hcv, hdrop8, h4.1] at herr
          · omega
          · rcases hdata with ⟨hq20, _, _, hqhl⟩ | ⟨hc0, hp0, hbad⟩
            · split at herr <;> omega
            · simp [hc0, hp0, hbad.2.2.1] at herr; have := hbad.1; omega
        · unfold icmp4Meaning
          simp [icmpType, icmpCode, hb0', hb1', icmp4MinLength, show ¬ out.length < 8 by omega, hdrop8, h4.1,
            ofNat8_toNat]
        · intro k' hk'
          simp [icmpType, icmpCode, hb0', hb1', icmp4UnusedOctets] at hk'
          rcases hk' with rfl | rfl | rfl <;> simp [h4]
    obtain ⟨qv, hqv, hqvp⟩ := ok_of_spec (valid_v4_quote_spec qslice)
    rw [hqv, bind_ok]
    cases qv with
    | true =>
      have hq : orig.length ≥ 20 ∧ v4Version orig = 4 ∧ v4Ihl orig ≥ 5 ∧ orig.length ≥ v4HeaderLen orig := by
        have h1 := hqvp.mp rfl; rw [Slice.from_val, wire_toWire] at h1; exact (valid_v4_quote_take60 orig).mp h1
      simp only [↓reduceIte, bind_ok]
      exact htail (Or.inl hq)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hcp : c = 0 ∧ ptr = 0
      · obtain ⟨rfl, rfl⟩ := hcp
        simp only [and_self, ↓reduceIte]
        obtain ⟨rv, hrv, hrvp⟩ := ok_of_spec (icmp4_bad_ihl_reportable qslice)
        rw [hrv, bind_ok]
        cases rv with
        | true =>
          have hbad : V4BadIhlReportable orig := by
            have h1 := hrvp.mp rfl; rw [Slice.from_val, wire_toWire] at h1; exact (bad_ihl_take60 orig).mp h1
          simp only [↓reduceIte, bind_ok]
          exact htail (Or.inr ⟨rfl, rfl, hbad⟩)
        | false =>
          rw [ite_neg Bool.false_ne_true, bind_ok, WP.spec_ok]
          refine ⟨fun _ h => (by cases h), ?_⟩
          rintro ⟨m, _, _, _, _, hq | ⟨_, _, hbad⟩, _⟩
          · exact absurd (hqvp.mpr (by rw [Slice.from_val, wire_toWire]; exact (valid_v4_quote_take60 orig).mpr hq))
              Bool.false_ne_true
          · exact absurd (hrvp.mpr (by rw [Slice.from_val, wire_toWire]; exact (bad_ihl_take60 orig).mpr hbad))
              Bool.false_ne_true
      · simp only [hcp, ↓reduceIte, bind_ok, WP.spec_ok]
        refine ⟨fun _ h => (by cases h), ?_⟩
        rintro ⟨m, _, _, _, _, hq | ⟨hc0, hp0, _⟩, _⟩
        · exact absurd (hqvp.mpr (by rw [Slice.from_val, wire_toWire]; exact (valid_v4_quote_take60 orig).mpr hq))
            Bool.false_ne_true
        · exact absurd ⟨BitVec.eq_of_toNat_eq hc0, BitVec.eq_of_toNat_eq hp0⟩ hcp

private theorem runEncode4_spec (x : Icmp4Message) :
    runEncode4 x ⦃ res =>
      (∀ b, res = some b → Icmp4Encodes x b) ∧
      ((∃ b, Icmp4Encodes x b) → ∃ b, res = some b) ⦄ := by
  cases x with
  | echoReply c id sq data => exact runEncode4_spec_echo false c id sq data
  | echo c id sq data => exact runEncode4_spec_echo true c id sq data
  | destinationUnreachable c mtu orig =>
    exact runEncode4_spec_error _ (Or.inl ⟨c, mtu, orig, rfl⟩)
  | redirect c gw orig =>
    exact runEncode4_spec_error _ (Or.inr (Or.inl ⟨c, gw, orig, rfl⟩))
  | timeExceeded c orig =>
    exact runEncode4_spec_error _ (Or.inr (Or.inr (Or.inl ⟨c, orig, rfl⟩)))
  | parameterProblem c ptr orig =>
    exact runEncode4_spec_error _ (Or.inr (Or.inr (Or.inr ⟨c, ptr, orig, rfl⟩)))
  | timestamp c id sq o r t =>
    exact runEncode4_spec_fixed _ (Or.inl ⟨c, id, sq, o, r, t, Or.inl rfl⟩)
  | timestampReply c id sq o r t =>
    exact runEncode4_spec_fixed _ (Or.inl ⟨c, id, sq, o, r, t, Or.inr rfl⟩)
  | informationRequest c id sq =>
    exact runEncode4_spec_fixed _ (Or.inr ⟨c, id, sq, Or.inl rfl⟩)
  | informationReply c id sq =>
    exact runEncode4_spec_fixed _ (Or.inr ⟨c, id, sq, Or.inr rfl⟩)
  | sourceQuench c orig =>
    unfold runEncode4; dsimp only
    simp only [bind_ok]
    change finishEncode4 _ _ ⦃ _ ⦄
    obtain ⟨⟨r, o⟩, h1, h2⟩ := ok_of_spec (write_ok_cases
      { checksum := 0#u16, message := .V4SourceQuench }
      (Array.to_slice (Std.Array.repeat 20#usize 0#u8)))
    cases r with
    | Err _ =>
      rw [finishEncode4_err h1, WP.spec_ok]
      exact ⟨fun _ h => (by cases h), fun ⟨_, _, _, _, _, _, hc⟩ => hc.elim⟩
    | Ok n =>
      obtain ⟨_, _, _, hkc, hsc, _⟩ := h2
      simp [icmp.kind_and_code] at hkc; obtain ⟨rfl, rfl, rfl⟩ := hkc
      exact ((sent_code_v4 4#u8 0#u8 hsc).1 rfl).elim
  | unknown t c body =>
    unfold runEncode4; dsimp only
    simp only [bind_ok]
    change finishEncode4 _ _ ⦃ _ ⦄
    obtain ⟨⟨r, o⟩, h1, h2⟩ := ok_of_spec (write_ok_cases
      { checksum := 0#u16, message := .V4Unknown (UScalar.mk t) (UScalar.mk c) }
      (Array.to_slice (Std.Array.repeat 20#usize 0#u8)))
    cases r with
    | Err _ =>
      rw [finishEncode4_err h1, WP.spec_ok]
      exact ⟨fun _ h => (by cases h), fun ⟨_, _, _, _, _, _, hc⟩ => hc.elim⟩
    | Ok n =>
      obtain ⟨_, _, _, _, _, _, hsl, _⟩ := h2
      simp [icmp.sent_length] at hsl

private def runEncode6 (s d : BitVec 128) (x : Icmp6Message) : Result (Option FictionetSpec.Ip.Bytes) := do
  let prepared : Option (icmp.Message × FictionetSpec.Ip.Bytes) :=
    match x with
    | .destinationUnreachable c inv => some (.V6DestinationUnreachable (UScalar.mk c), inv)
    | .packetTooBig mtu inv => some (.V6PacketTooBig (UScalar.mk mtu), inv)
    | .timeExceeded c inv => some (.V6TimeExceeded (UScalar.mk c), inv)
    | .parameterProblem c ptr inv => some (.V6ParameterProblem (UScalar.mk c) (UScalar.mk ptr), inv)
    | .echoRequest c id sq data =>
      if c = 0 then some (.V6EchoRequest { identifier := UScalar.mk id, sequence := UScalar.mk sq }, data)
      else none
    | .echoReply c id sq data =>
      if c = 0 then some (.V6EchoReply { identifier := UScalar.mk id, sequence := UScalar.mk sq }, data)
      else none
    | .otherError t c body =>
      if t.toNat < 128 then some (.V6Unknown (UScalar.mk t) (UScalar.mk c), body)
      else none
    | .otherInformational t c body =>
      if 128 ≤ t.toNat then some (.V6Unknown (UScalar.mk t) (UScalar.mk c), body)
      else none
  match prepared with
  | none => ok none
  | some (msg, body) => finishEncode6 s d msg body

private theorem runEncode6_spec_known (s d : BitVec 128) (x : Icmp6Message)
    (hk : (∃ c inv, x = .destinationUnreachable c inv) ∨
      (∃ mtu inv, x = .packetTooBig mtu inv) ∨
      (∃ c inv, x = .timeExceeded c inv) ∨
      (∃ c ptr inv, x = .parameterProblem c ptr inv)) :
    runEncode6 s d x ⦃ res =>
      (∀ b, res = some b → Icmp6Encodes s d x b) ∧
      ((∃ b, Icmp6Encodes s d x b) → ∃ b, res = some b) ⦄ := by
  rcases hk with ⟨c, inv, rfl⟩ | ⟨mtu, inv, rfl⟩ | ⟨c, inv, rfl⟩ | ⟨c, ptr, inv, rfl⟩
  · unfold runEncode6; dsimp only
    obtain ⟨⟨r, buf0⟩, hw0, hwp0⟩ := ok_of_spec (write_ok_cases
      { checksum := 0#u16, message := .V6DestinationUnreachable (UScalar.mk c) }
      (Array.to_slice (Std.Array.repeat 20#usize 0#u8)))
    cases r with
    | Err _ =>
      rw [finishEncode6_err hw0, WP.spec_ok]; refine ⟨fun _ h => (by cases h), ?_⟩
      rintro ⟨m, hnoerr, hmean, _, _, _, hc1, _, _⟩
      have hnotshort : ¬ m.length < (if icmp6IsKnown (icmpType m) then 8 else 4) := hnoerr .truncated
      have ht : icmpType m = 1 := icmp6Meaning_type_1 hmean
      unfold icmp6Meaning at hmean; simp only [hnotshort, ↓reduceIte] at hmean
      simp only [ht, ↓reduceIte, Option.some.injEq, Icmp6Message.destinationUnreachable.injEq] at hmean
      have hc6 : c.toNat ≤ 6 := by
        have := hc1 ht; have hlt256 : icmpCode m < 256 := byteAt_lt m 1
        rw [← hmean.1]; simp [Nat.mod_eq_of_lt hlt256]; omega
      obtain ⟨_, hw1, _⟩ := write_zero_buffer_ok (.V6DestinationUnreachable (UScalar.mk c))
        .V6 1#u8 (UScalar.mk c) 8#usize rfl
        (check_sent_code_v6_ok 1#u8 (UScalar.mk c) (Or.inl ⟨rfl, hc6⟩)) rfl rfl (by scalar_tac)
      rw [hw1] at hw0; cases (Prod.mk.inj (ok_inj hw0)).1
    | Ok n =>
      obtain ⟨fam, k, c', hkc, hsc, hmtu, hsl, _, _, _, _⟩ := hwp0
      simp [icmp.kind_and_code] at hkc; obtain ⟨rfl, rfl, rfl⟩ := hkc
      simp [icmp.sent_length] at hsl; subst hsl
      have hc6 : c.toNat ≤ 6 := (sent_code_v6 1#u8 (UScalar.mk c) hsc).1 rfl
      obtain ⟨buf, cs, buf', hw, hcs, hput, hlen, hwc, hcv, hdrop, hb0, hb1, hbe⟩ :=
        write_stream6_ok (UScalar.mk s) (UScalar.mk d) (.V6DestinationUnreachable (UScalar.mk c)) inv
          .V6 1#u8 (UScalar.mk c) 8#usize rfl hsc hmtu rfl (by scalar_tac)
      rw [finishEncode6_ok hw hcs hput, WP.spec_ok]
      refine ⟨fun b hb => ?_, fun _ => ⟨_, rfl⟩⟩; cases hb
      generalize (wire (buf'.val.take (8#usize).val)) ++ inv = out at hlen hwc hcv hdrop hb0 hb1 hbe ⊢
      have hb0' : byteAt out 0 = 1 := hb0
      have hb1' : byteAt out 1 = c.toNat := hb1
      have hlen8 : out.length = 8 + inv.length := hlen
      have hdrop8 : out.drop 8 = inv := hdrop
      have hw4 : be32 out 4 = 0 := by
        rw [be32_of_byteAt_eq _ _ 4 hbe (by omega)]
        have h := be32_fields 1#u8 (UScalar.mk c) 0#u16 [] (toWire inv) 0 (by norm_num)
        simpa only [fieldsOf, u16_zero_val, uscalar_mk_val, List.nil_append, List.length_nil,
          Nat.add_zero, List.append_assoc] using h
      refine ⟨fun err herr => ?_, ?_, hwc, by simp [icmpType, hb0', hw4], by simp [icmpType, hb0'],
        by simp [icmpType, icmpCode, hb0', hb1', hc6], by simp [icmpType, hb0'], by simp [icmpType, hb0']⟩
      · cases err <;> simp [Icmp6HasError, icmpType, icmpCode, hb0', hb1', icmp6IsKnown, hcv] at herr; omega
      · unfold icmp6Meaning
        simp [icmpType, icmpCode, hb0', hb1', icmp6IsKnown, show ¬ out.length < 8 by omega, hdrop8, ofNat8_toNat]
  · unfold runEncode6; dsimp only
    obtain ⟨buf, cs, buf', hw, hcs, hput, hlen, hwc, hcv, hdrop, hb0, hb1, hbe⟩ :=
      write_stream6_ok (UScalar.mk s) (UScalar.mk d) (.V6PacketTooBig (UScalar.mk mtu)) inv
        .V6 2#u8 0#u8 8#usize rfl (check_sent_code_v6_ok 2#u8 0#u8 (Or.inr (Or.inl ⟨rfl, rfl⟩)))
        rfl rfl (by scalar_tac)
    rw [finishEncode6_ok hw hcs hput, WP.spec_ok]
    refine ⟨fun b hb => ?_, fun _ => ⟨_, rfl⟩⟩; cases hb
    generalize (wire (buf'.val.take (8#usize).val)) ++ inv = out at hlen hwc hcv hdrop hb0 hb1 hbe ⊢
    have hb0' : byteAt out 0 = 2 := hb0
    have hb1' : byteAt out 1 = 0 := hb1
    have hlen8 : out.length = 8 + inv.length := hlen
    have hdrop8 : out.drop 8 = inv := hdrop
    have hw4 : be32 out 4 = mtu.toNat := by
      rw [be32_of_byteAt_eq _ _ 4 hbe (by omega)]
      have h := be32_fields 2#u8 0#u8 0#u16 [] (toWire inv) mtu.toNat mtu.isLt
      simpa only [fieldsOf, u16_zero_val, uscalar_mk_val, List.nil_append, List.length_nil,
        Nat.add_zero, List.append_assoc] using h
    refine ⟨fun err herr => ?_, ?_, hwc, by simp [icmpType, hb0'], by simp [icmpType, icmpCode, hb0', hb1'],
      by simp [icmpType, hb0'], by simp [icmpType, hb0'], by simp [icmpType, hb0']⟩
    · cases err <;> simp [Icmp6HasError, icmpType, icmpCode, hb0', hb1', icmp6IsKnown, hcv] at herr; omega
    · unfold icmp6Meaning
      simp [icmpType, icmpCode, hb0', hb1', icmp6IsKnown, show ¬ out.length < 8 by omega, hdrop8, hw4, ofNat32_toNat]
  · unfold runEncode6; dsimp only
    obtain ⟨⟨r, buf0⟩, hw0, hwp0⟩ := ok_of_spec (write_ok_cases
      { checksum := 0#u16, message := .V6TimeExceeded (UScalar.mk c) }
      (Array.to_slice (Std.Array.repeat 20#usize 0#u8)))
    cases r with
    | Err _ =>
      rw [finishEncode6_err hw0, WP.spec_ok]; refine ⟨fun _ h => (by cases h), ?_⟩
      rintro ⟨m, hnoerr, hmean, _, _, _, _, hc3, _⟩
      have hnotshort : ¬ m.length < (if icmp6IsKnown (icmpType m) then 8 else 4) := hnoerr .truncated
      have ht : icmpType m = 3 := icmp6Meaning_type_3 hmean
      unfold icmp6Meaning at hmean; simp only [hnotshort, ↓reduceIte] at hmean
      simp only [ht, ↓reduceIte, Nat.reduceEqDiff, Option.some.injEq, Icmp6Message.timeExceeded.injEq] at hmean
      have hc1' : c.toNat ≤ 1 := by
        have := hc3 ht; have hlt256 : icmpCode m < 256 := byteAt_lt m 1
        rw [← hmean.1]; simp [Nat.mod_eq_of_lt hlt256]; omega
      obtain ⟨_, hw1, _⟩ := write_zero_buffer_ok (.V6TimeExceeded (UScalar.mk c))
        .V6 3#u8 (UScalar.mk c) 8#usize rfl
        (check_sent_code_v6_ok 3#u8 (UScalar.mk c) (Or.inr (Or.inr (Or.inl ⟨rfl, hc1'⟩)))) rfl rfl (by scalar_tac)
      rw [hw1] at hw0; cases (Prod.mk.inj (ok_inj hw0)).1
    | Ok n =>
      obtain ⟨fam, k, c', hkc, hsc, hmtu, hsl, _, _, _, _⟩ := hwp0
      simp [icmp.kind_and_code] at hkc; obtain ⟨rfl, rfl, rfl⟩ := hkc
      simp [icmp.sent_length] at hsl; subst hsl
      have hc1 : c.toNat ≤ 1 := (sent_code_v6 3#u8 (UScalar.mk c) hsc).2.2.1 rfl
      obtain ⟨buf, cs, buf', hw, hcs, hput, hlen, hwc, hcv, hdrop, hb0, hb1, hbe⟩ :=
        write_stream6_ok (UScalar.mk s) (UScalar.mk d) (.V6TimeExceeded (UScalar.mk c)) inv
          .V6 3#u8 (UScalar.mk c) 8#usize rfl hsc hmtu rfl (by scalar_tac)
      rw [finishEncode6_ok hw hcs hput, WP.spec_ok]
      refine ⟨fun b hb => ?_, fun _ => ⟨_, rfl⟩⟩; cases hb
      generalize (wire (buf'.val.take (8#usize).val)) ++ inv = out at hlen hwc hcv hdrop hb0 hb1 hbe ⊢
      have hb0' : byteAt out 0 = 3 := hb0
      have hb1' : byteAt out 1 = c.toNat := hb1
      have hlen8 : out.length = 8 + inv.length := hlen
      have hdrop8 : out.drop 8 = inv := hdrop
      have hw4 : be32 out 4 = 0 := by
        rw [be32_of_byteAt_eq _ _ 4 hbe (by omega)]
        have h := be32_fields 3#u8 (UScalar.mk c) 0#u16 [] (toWire inv) 0 (by norm_num)
        simpa only [fieldsOf, u16_zero_val, uscalar_mk_val, List.nil_append, List.length_nil,
          Nat.add_zero, List.append_assoc] using h
      refine ⟨fun err herr => ?_, ?_, hwc, by simp [icmpType, hb0', hw4], by simp [icmpType, hb0'],
        by simp [icmpType, hb0'], by simp [icmpType, icmpCode, hb0', hb1', hc1], by simp [icmpType, hb0']⟩
      · cases err <;> simp [Icmp6HasError, icmpType, icmpCode, hb0', hb1', icmp6IsKnown, hcv] at herr; omega
      · unfold icmp6Meaning
        simp [icmpType, icmpCode, hb0', hb1', icmp6IsKnown, show ¬ out.length < 8 by omega, hdrop8, ofNat8_toNat]
  · unfold runEncode6; dsimp only
    obtain ⟨⟨r, buf0⟩, hw0, hwp0⟩ := ok_of_spec (write_ok_cases
      { checksum := 0#u16, message := .V6ParameterProblem (UScalar.mk c) (UScalar.mk ptr) }
      (Array.to_slice (Std.Array.repeat 20#usize 0#u8)))
    cases r with
    | Err _ =>
      rw [finishEncode6_err hw0, WP.spec_ok]; refine ⟨fun _ h => (by cases h), ?_⟩
      rintro ⟨m, hnoerr, hmean, _, _, _, _, _, hc4⟩
      have hnotshort : ¬ m.length < (if icmp6IsKnown (icmpType m) then 8 else 4) := hnoerr .truncated
      have ht : icmpType m = 4 := icmp6Meaning_type_4 hmean
      unfold icmp6Meaning at hmean; simp only [hnotshort, ↓reduceIte] at hmean
      simp only [ht, ↓reduceIte, Nat.reduceEqDiff, Option.some.injEq, Icmp6Message.parameterProblem.injEq] at hmean
      have hc3' : c.toNat ≤ 3 := by
        have := hc4 ht; have hlt256 : icmpCode m < 256 := byteAt_lt m 1
        rw [← hmean.1]; simp [Nat.mod_eq_of_lt hlt256]; omega
      obtain ⟨_, hw1, _⟩ := write_zero_buffer_ok (.V6ParameterProblem (UScalar.mk c) (UScalar.mk ptr))
        .V6 4#u8 (UScalar.mk c) 8#usize rfl
        (check_sent_code_v6_ok 4#u8 (UScalar.mk c) (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hc3'⟩))))) rfl rfl (by scalar_tac)
      rw [hw1] at hw0; cases (Prod.mk.inj (ok_inj hw0)).1
    | Ok n =>
      obtain ⟨fam, k, c', hkc, hsc, hmtu, hsl, _, _, _, _⟩ := hwp0
      simp [icmp.kind_and_code] at hkc; obtain ⟨rfl, rfl, rfl⟩ := hkc
      simp [icmp.sent_length] at hsl; subst hsl
      have hc3 : c.toNat ≤ 3 := (sent_code_v6 4#u8 (UScalar.mk c) hsc).2.2.2.1 rfl
      obtain ⟨buf, cs, buf', hw, hcs, hput, hlen, hwc, hcv, hdrop, hb0, hb1, hbe⟩ :=
        write_stream6_ok (UScalar.mk s) (UScalar.mk d) (.V6ParameterProblem (UScalar.mk c) (UScalar.mk ptr)) inv
          .V6 4#u8 (UScalar.mk c) 8#usize rfl hsc hmtu rfl (by scalar_tac)
      rw [finishEncode6_ok hw hcs hput, WP.spec_ok]
      refine ⟨fun b hb => ?_, fun _ => ⟨_, rfl⟩⟩; cases hb
      generalize (wire (buf'.val.take (8#usize).val)) ++ inv = out at hlen hwc hcv hdrop hb0 hb1 hbe ⊢
      have hb0' : byteAt out 0 = 4 := hb0
      have hb1' : byteAt out 1 = c.toNat := hb1
      have hlen8 : out.length = 8 + inv.length := hlen
      have hdrop8 : out.drop 8 = inv := hdrop
      have hw4 : be32 out 4 = ptr.toNat := by
        rw [be32_of_byteAt_eq _ _ 4 hbe (by omega)]
        have h := be32_fields 4#u8 (UScalar.mk c) 0#u16 [] (toWire inv) ptr.toNat ptr.isLt
        simpa only [fieldsOf, u16_zero_val, uscalar_mk_val, List.nil_append, List.length_nil,
          Nat.add_zero, List.append_assoc] using h
      refine ⟨fun err herr => ?_, ?_, hwc, by simp [icmpType, hb0'], by simp [icmpType, hb0'],
        by simp [icmpType, hb0'], by simp [icmpType, hb0'], by simp [icmpType, icmpCode, hb0', hb1', hc3]⟩
      · cases err <;> simp [Icmp6HasError, icmpType, icmpCode, hb0', hb1', icmp6IsKnown, hcv] at herr; omega
      · unfold icmp6Meaning
        simp [icmpType, icmpCode, hb0', hb1', icmp6IsKnown, show ¬ out.length < 8 by omega, hdrop8, hw4,
          ofNat8_toNat, ofNat32_toNat]

private theorem runEncode6_spec_rest (s d : BitVec 128) (x : Icmp6Message)
    (hr : (∃ c id sq data, x = .echoRequest c id sq data ∨ x = .echoReply c id sq data) ∨
      (∃ t c body, x = .otherError t c body ∨ x = .otherInformational t c body)) :
    runEncode6 s d x ⦃ res =>
      (∀ b, res = some b → Icmp6Encodes s d x b) ∧
      ((∃ b, Icmp6Encodes s d x b) → ∃ b, res = some b) ⦄ := by
  rcases hr with ⟨c, id, sq, data, rfl | rfl⟩ | ⟨t, c, body, rfl | rfl⟩
  · unfold runEncode6; dsimp only
    by_cases hc0 : c = 0
    · subst hc0
      obtain ⟨buf, cs, buf', hw, hcs, hput, hlen, hwc, hcv, hdrop, hb0, hb1, hbe⟩ :=
        write_stream6_ok (UScalar.mk s) (UScalar.mk d)
          (.V6EchoRequest { identifier := UScalar.mk id, sequence := UScalar.mk sq }) data
          .V6 128#u8 0#u8 8#usize rfl
          (check_sent_code_v6_ok 128#u8 0#u8 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨Or.inl rfl, rfl⟩))))))
          rfl rfl (by scalar_tac)
      rw [ite_pos rfl]
      change finishEncode6 _ _ _ _ ⦃ _ ⦄
      rw [finishEncode6_ok hw hcs hput, WP.spec_ok]
      refine ⟨fun b hb => ?_, fun _ => ⟨_, rfl⟩⟩; cases hb
      generalize (wire (buf'.val.take (8#usize).val)) ++ data = out at hlen hwc hcv hdrop hb0 hb1 hbe ⊢
      have hb0' : byteAt out 0 = 128 := hb0
      have hb1' : byteAt out 1 = 0 := hb1
      have hlen8 : out.length = 8 + data.length := hlen
      have hdrop8 : out.drop 8 = data := hdrop
      have hid : be16 out 4 = id.toNat := by
        rw [be16_of_byteAt_eq _ _ 4 hbe (by omega)]
        have h := be16_fields 128#u8 0#u8 0#u16 [] (Wire.beBytes 2 sq.toNat ++ toWire data) id.toNat id.isLt
        simpa only [fieldsOf, u16_zero_val, uscalar_mk_val, List.nil_append, List.length_nil,
          Nat.add_zero, List.append_assoc] using h
      have hsq : be16 out 6 = sq.toNat := by
        rw [be16_of_byteAt_eq _ _ 6 hbe (by omega)]
        have h := be16_fields 128#u8 0#u8 0#u16 (Wire.beBytes 2 id.toNat) (toWire data) sq.toNat sq.isLt
        simpa only [fieldsOf, u16_zero_val, uscalar_mk_val, Wire.length_beBytes, Nat.reduceAdd,
          List.append_assoc] using h
      refine ⟨fun err herr => ?_, ?_, hwc, by simp [icmpType, hb0'], by simp [icmpType, hb0'],
        by simp [icmpType, hb0'], by simp [icmpType, hb0'], by simp [icmpType, hb0']⟩
      · cases err <;> simp [Icmp6HasError, icmpType, icmpCode, hb0', hb1', icmp6IsKnown, hcv] at herr; omega
      · unfold icmp6Meaning
        simp [icmpType, icmpCode, hb0', hb1', icmp6IsKnown, show ¬ out.length < 8 by omega, hdrop8, hid, hsq,
          ofNat16_toNat]
    · rw [ite_neg hc0, WP.spec_ok]
      refine ⟨fun _ h => (by cases h), ?_⟩
      rintro ⟨m, hnoerr, hmean, _⟩
      have hnotshort : ¬ m.length < (if icmp6IsKnown (icmpType m) then 8 else 4) := hnoerr .truncated
      have ht : icmpType m = 128 := icmp6Meaning_type_128 hmean
      have hcode0 := icmp6_meaning_code0 hnoerr (by rw [← ht]; exact hnotshort) ht (Or.inl rfl)
      unfold icmp6Meaning at hmean; simp only [hnotshort, ↓reduceIte] at hmean
      simp only [ht, ↓reduceIte, Nat.reduceEqDiff, Option.some.injEq, Icmp6Message.echoRequest.injEq] at hmean
      exact absurd (by rw [← hmean.1, hcode0]; rfl) hc0
  · unfold runEncode6; dsimp only
    by_cases hc0 : c = 0
    · subst hc0
      obtain ⟨buf, cs, buf', hw, hcs, hput, hlen, hwc, hcv, hdrop, hb0, hb1, hbe⟩ :=
        write_stream6_ok (UScalar.mk s) (UScalar.mk d)
          (.V6EchoReply { identifier := UScalar.mk id, sequence := UScalar.mk sq }) data
          .V6 129#u8 0#u8 8#usize rfl
          (check_sent_code_v6_ok 129#u8 0#u8 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨Or.inr rfl, rfl⟩))))))
          rfl rfl (by scalar_tac)
      rw [ite_pos rfl]
      change finishEncode6 _ _ _ _ ⦃ _ ⦄
      rw [finishEncode6_ok hw hcs hput, WP.spec_ok]
      refine ⟨fun b hb => ?_, fun _ => ⟨_, rfl⟩⟩; cases hb
      generalize (wire (buf'.val.take (8#usize).val)) ++ data = out at hlen hwc hcv hdrop hb0 hb1 hbe ⊢
      have hb0' : byteAt out 0 = 129 := hb0
      have hb1' : byteAt out 1 = 0 := hb1
      have hlen8 : out.length = 8 + data.length := hlen
      have hdrop8 : out.drop 8 = data := hdrop
      have hid : be16 out 4 = id.toNat := by
        rw [be16_of_byteAt_eq _ _ 4 hbe (by omega)]
        have h := be16_fields 129#u8 0#u8 0#u16 [] (Wire.beBytes 2 sq.toNat ++ toWire data) id.toNat id.isLt
        simpa only [fieldsOf, u16_zero_val, uscalar_mk_val, List.nil_append, List.length_nil,
          Nat.add_zero, List.append_assoc] using h
      have hsq : be16 out 6 = sq.toNat := by
        rw [be16_of_byteAt_eq _ _ 6 hbe (by omega)]
        have h := be16_fields 129#u8 0#u8 0#u16 (Wire.beBytes 2 id.toNat) (toWire data) sq.toNat sq.isLt
        simpa only [fieldsOf, u16_zero_val, uscalar_mk_val, Wire.length_beBytes, Nat.reduceAdd,
          List.append_assoc] using h
      refine ⟨fun err herr => ?_, ?_, hwc, by simp [icmpType, hb0'], by simp [icmpType, hb0'],
        by simp [icmpType, hb0'], by simp [icmpType, hb0'], by simp [icmpType, hb0']⟩
      · cases err <;> simp [Icmp6HasError, icmpType, icmpCode, hb0', hb1', icmp6IsKnown, hcv] at herr; omega
      · unfold icmp6Meaning
        simp [icmpType, icmpCode, hb0', hb1', icmp6IsKnown, show ¬ out.length < 8 by omega, hdrop8, hid, hsq,
          ofNat16_toNat]
    · rw [ite_neg hc0, WP.spec_ok]
      refine ⟨fun _ h => (by cases h), ?_⟩
      rintro ⟨m, hnoerr, hmean, _⟩
      have hnotshort : ¬ m.length < (if icmp6IsKnown (icmpType m) then 8 else 4) := hnoerr .truncated
      have ht : icmpType m = 129 := icmp6Meaning_type_129 hmean
      have hcode0 := icmp6_meaning_code0 hnoerr (by rw [← ht]; exact hnotshort) ht (Or.inr rfl)
      unfold icmp6Meaning at hmean; simp only [hnotshort, ↓reduceIte] at hmean
      simp only [ht, ↓reduceIte, Nat.reduceEqDiff, Option.some.injEq, Icmp6Message.echoReply.injEq] at hmean
      exact absurd (by rw [← hmean.1, hcode0]; rfl) hc0
  · unfold runEncode6; dsimp only
    by_cases htlt : t.toNat < 128
    · rw [ite_pos htlt]
      change finishEncode6 _ _ _ _ ⦃ _ ⦄
      obtain ⟨⟨r, buf0⟩, hw0, hwp0⟩ := ok_of_spec (write_ok_cases
        { checksum := 0#u16, message := .V6Unknown (UScalar.mk t) (UScalar.mk c) }
        (Array.to_slice (Std.Array.repeat 20#usize 0#u8)))
      cases r with
      | Err _ =>
        rw [finishEncode6_err hw0, WP.spec_ok]; refine ⟨fun _ h => (by cases h), ?_⟩
        rintro ⟨m, hnoerr, hmean, _⟩
        have hnotshort : ¬ m.length < (if icmp6IsKnown (icmpType m) then 8 else 4) := hnoerr .truncated
        unfold icmp6Meaning at hmean; simp only [hnotshort, ↓reduceIte] at hmean
        have hunk : icmp6IsKnown (icmpType m) = false ∧ BitVec.ofNat 8 (icmpType m) = t := by
          split_ifs at hmean with h1 h2 h3 h4 h128 h129 hlt
          · cases hmean
          · cases hmean
          · cases hmean
          · cases hmean
          · cases hmean
          · cases hmean
          · exact ⟨by simp [icmp6IsKnown, h1, h2, h3, h4, h128, h129],
              (Icmp6Message.otherError.inj (Option.some.inj hmean)).1⟩
          · cases hmean
        have hlt256 : icmpType m < 256 := byteAt_lt m 0
        have ht_eq : t.toNat = icmpType m := by
          rw [← hunk.2]; simp [Nat.mod_eq_of_lt hlt256]
        have htk : icmp6IsKnown t.toNat = false := by rw [ht_eq]; exact hunk.1
        have hsl : icmp.sent_length (.V6Unknown (UScalar.mk t) (UScalar.mk c)) = ok (.Ok 4#usize) := by
          obtain ⟨L, hL, hLp⟩ := ok_of_spec (IcmpHeaderRfc.hlen6_spec (UScalar.mk t))
          have hL4 : L = 4#usize := by
            apply UScalar.eq_of_val_eq
            rw [hLp]; unfold IcmpHeaderRfc.hlen6
            simp only [icmp6IsKnown, decide_eq_false_iff_not, not_or] at htk
            have hv : (UScalar.mk t : U8).val = t.toNat := rfl
            rw [hv]
            simp [htk]
          unfold icmp.sent_length; dsimp only; rw [hL, hL4]; simp
        obtain ⟨_, hw1, _⟩ := write_zero_buffer_ok (.V6Unknown (UScalar.mk t) (UScalar.mk c))
          .V6 (UScalar.mk t) (UScalar.mk c) 4#usize rfl
          (check_sent_code_v6_ok (UScalar.mk t) (UScalar.mk c) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr htk))))))
          rfl hsl (by scalar_tac)
        rw [hw1] at hw0; cases (Prod.mk.inj (ok_inj hw0)).1
      | Ok n =>
        obtain ⟨fam, k, c', hkc, hsc, hmtu, hsl, _, _, _, _⟩ := hwp0
        simp [icmp.kind_and_code] at hkc; obtain ⟨rfl, rfl, rfl⟩ := hkc
        obtain ⟨L, hL, hLp⟩ := ok_of_spec (IcmpHeaderRfc.hlen6_spec (UScalar.mk t))
        have hne : t.toNat ≠ 1 ∧ t.toNat ≠ 2 ∧ t.toNat ≠ 3 ∧ t.toNat ≠ 4 ∧
            t.toNat ≠ 128 ∧ t.toNat ≠ 129 := by
          unfold icmp.sent_length at hsl; dsimp only at hsl; rw [hL, bind_ok] at hsl
          split at hsl
          · rename_i h4; rw [h4] at hLp
            unfold IcmpHeaderRfc.hlen6 at hLp
            have h4v : (4#usize : Usize).val = 4 := rfl
            rw [h4v] at hLp
            split_ifs at hLp with hk
            · omega
            · simp only [not_or] at hk; exact hk
          · cases ok_inj hsl
        have hn4 : n = 4#usize := by
          unfold icmp.sent_length at hsl; dsimp only at hsl; rw [hL, bind_ok] at hsl
          split at hsl
          · exact (core.result.Result.Ok.inj (ok_inj hsl)).symm
          · cases ok_inj hsl
        subst hn4
        obtain ⟨buf, cs, buf', hw, hcs, hput, hlen, hwc, hcv, hdrop, hb0, hb1, _⟩ :=
          write_stream6_ok (UScalar.mk s) (UScalar.mk d) (.V6Unknown (UScalar.mk t) (UScalar.mk c)) body
            .V6 (UScalar.mk t) (UScalar.mk c) 4#usize rfl hsc hmtu hsl (by scalar_tac)
        rw [finishEncode6_ok hw hcs hput, WP.spec_ok]
        refine ⟨fun b hb => ?_, fun _ => ⟨_, rfl⟩⟩; cases hb
        generalize (wire (buf'.val.take (4#usize).val)) ++ body = out at hlen hwc hcv hdrop hb0 hb1 ⊢
        have hb0' : byteAt out 0 = t.toNat := hb0
        have hb1' : byteAt out 1 = c.toNat := hb1
        have hlen4 : out.length = 4 + body.length := hlen
        have hdrop4 : out.drop 4 = body := hdrop
        refine ⟨fun err herr => ?_, ?_, hwc, by simp [icmpType, hb0', hne], by simp [icmpType, hb0', hne],
          by simp [icmpType, hb0', hne], by simp [icmpType, hb0', hne], by simp [icmpType, hb0', hne]⟩
        · cases err <;> simp [Icmp6HasError, icmpType, icmpCode, hb0', hb1', icmp6IsKnown, hne, hcv] at herr; omega
        · unfold icmp6Meaning
          simp [icmpType, icmpCode, hb0', hb1', icmp6IsKnown, hne, show ¬ out.length < 4 by omega, htlt, hdrop4,
            ofNat8_toNat]
    · rw [ite_neg htlt, WP.spec_ok]
      refine ⟨fun _ h => (by cases h), ?_⟩
      rintro ⟨m, hnoerr, hmean, _⟩
      have hnotshort : ¬ m.length < (if icmp6IsKnown (icmpType m) then 8 else 4) := hnoerr .truncated
      unfold icmp6Meaning at hmean; simp only [hnotshort, ↓reduceIte] at hmean
      split_ifs at hmean with h1 h2 h3 h4 h128 h129 hlt
      · cases hmean
      · cases hmean
      · cases hmean
      · cases hmean
      · cases hmean
      · cases hmean
      · have heq := (Icmp6Message.otherError.inj (Option.some.inj hmean)).1
        have hlt256 : icmpType m < 256 := byteAt_lt m 0
        have : t.toNat = icmpType m := by rw [← heq]; simp [Nat.mod_eq_of_lt hlt256]
        omega
      · cases hmean
  · unfold runEncode6; dsimp only
    by_cases htge : 128 ≤ t.toNat
    · rw [ite_pos htge]
      change finishEncode6 _ _ _ _ ⦃ _ ⦄
      obtain ⟨⟨r, buf0⟩, hw0, hwp0⟩ := ok_of_spec (write_ok_cases
        { checksum := 0#u16, message := .V6Unknown (UScalar.mk t) (UScalar.mk c) }
        (Array.to_slice (Std.Array.repeat 20#usize 0#u8)))
      cases r with
      | Err _ =>
        rw [finishEncode6_err hw0, WP.spec_ok]; refine ⟨fun _ h => (by cases h), ?_⟩
        rintro ⟨m, hnoerr, hmean, _⟩
        have hnotshort : ¬ m.length < (if icmp6IsKnown (icmpType m) then 8 else 4) := hnoerr .truncated
        unfold icmp6Meaning at hmean; simp only [hnotshort, ↓reduceIte] at hmean
        have hunk : icmp6IsKnown (icmpType m) = false ∧ BitVec.ofNat 8 (icmpType m) = t := by
          split_ifs at hmean with h1 h2 h3 h4 h128 h129 hlt
          · cases hmean
          · cases hmean
          · cases hmean
          · cases hmean
          · cases hmean
          · cases hmean
          · cases hmean
          · exact ⟨by simp [icmp6IsKnown, h1, h2, h3, h4, h128, h129],
              (Icmp6Message.otherInformational.inj (Option.some.inj hmean)).1⟩
        have hlt256 : icmpType m < 256 := byteAt_lt m 0
        have ht_eq : t.toNat = icmpType m := by
          rw [← hunk.2]; simp [Nat.mod_eq_of_lt hlt256]
        have htk : icmp6IsKnown t.toNat = false := by rw [ht_eq]; exact hunk.1
        have hsl : icmp.sent_length (.V6Unknown (UScalar.mk t) (UScalar.mk c)) = ok (.Ok 4#usize) := by
          obtain ⟨L, hL, hLp⟩ := ok_of_spec (IcmpHeaderRfc.hlen6_spec (UScalar.mk t))
          have hL4 : L = 4#usize := by
            apply UScalar.eq_of_val_eq
            rw [hLp]; unfold IcmpHeaderRfc.hlen6
            simp only [icmp6IsKnown, decide_eq_false_iff_not, not_or] at htk
            have hv : (UScalar.mk t : U8).val = t.toNat := rfl
            rw [hv]
            simp [htk]
          unfold icmp.sent_length; dsimp only; rw [hL, hL4]; simp
        obtain ⟨_, hw1, _⟩ := write_zero_buffer_ok (.V6Unknown (UScalar.mk t) (UScalar.mk c))
          .V6 (UScalar.mk t) (UScalar.mk c) 4#usize rfl
          (check_sent_code_v6_ok (UScalar.mk t) (UScalar.mk c) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr htk))))))
          rfl hsl (by scalar_tac)
        rw [hw1] at hw0; cases (Prod.mk.inj (ok_inj hw0)).1
      | Ok n =>
        obtain ⟨fam, k, c', hkc, hsc, hmtu, hsl, _, _, _, _⟩ := hwp0
        simp [icmp.kind_and_code] at hkc; obtain ⟨rfl, rfl, rfl⟩ := hkc
        obtain ⟨L, hL, hLp⟩ := ok_of_spec (IcmpHeaderRfc.hlen6_spec (UScalar.mk t))
        have hne : t.toNat ≠ 1 ∧ t.toNat ≠ 2 ∧ t.toNat ≠ 3 ∧ t.toNat ≠ 4 ∧
            t.toNat ≠ 128 ∧ t.toNat ≠ 129 := by
          unfold icmp.sent_length at hsl; dsimp only at hsl; rw [hL, bind_ok] at hsl
          split at hsl
          · rename_i h4; rw [h4] at hLp
            unfold IcmpHeaderRfc.hlen6 at hLp
            have h4v : (4#usize : Usize).val = 4 := rfl
            rw [h4v] at hLp
            split_ifs at hLp with hk
            · omega
            · simp only [not_or] at hk; exact hk
          · cases ok_inj hsl
        have hn4 : n = 4#usize := by
          unfold icmp.sent_length at hsl; dsimp only at hsl; rw [hL, bind_ok] at hsl
          split at hsl
          · exact (core.result.Result.Ok.inj (ok_inj hsl)).symm
          · cases ok_inj hsl
        subst hn4
        obtain ⟨buf, cs, buf', hw, hcs, hput, hlen, hwc, hcv, hdrop, hb0, hb1, _⟩ :=
          write_stream6_ok (UScalar.mk s) (UScalar.mk d) (.V6Unknown (UScalar.mk t) (UScalar.mk c)) body
            .V6 (UScalar.mk t) (UScalar.mk c) 4#usize rfl hsc hmtu hsl (by scalar_tac)
        rw [finishEncode6_ok hw hcs hput, WP.spec_ok]
        refine ⟨fun b hb => ?_, fun _ => ⟨_, rfl⟩⟩; cases hb
        generalize (wire (buf'.val.take (4#usize).val)) ++ body = out at hlen hwc hcv hdrop hb0 hb1 ⊢
        have hb0' : byteAt out 0 = t.toNat := hb0
        have hb1' : byteAt out 1 = c.toNat := hb1
        have hlen4 : out.length = 4 + body.length := hlen
        have hdrop4 : out.drop 4 = body := hdrop
        refine ⟨fun err herr => ?_, ?_, hwc, by simp [icmpType, hb0', hne], by simp [icmpType, hb0', hne],
          by simp [icmpType, hb0', hne], by simp [icmpType, hb0', hne], by simp [icmpType, hb0', hne]⟩
        · cases err <;> simp [Icmp6HasError, icmpType, icmpCode, hb0', hb1', icmp6IsKnown, hne, hcv] at herr; omega
        · unfold icmp6Meaning
          simp [icmpType, icmpCode, hb0', hb1', icmp6IsKnown, hne, show ¬ out.length < 4 by omega,
            show ¬ t.toNat < 128 by omega, hdrop4, ofNat8_toNat]
    · rw [ite_neg htge, WP.spec_ok]
      refine ⟨fun _ h => (by cases h), ?_⟩
      rintro ⟨m, hnoerr, hmean, _⟩
      have hnotshort : ¬ m.length < (if icmp6IsKnown (icmpType m) then 8 else 4) := hnoerr .truncated
      unfold icmp6Meaning at hmean; simp only [hnotshort, ↓reduceIte] at hmean
      split_ifs at hmean with h1 h2 h3 h4 h128 h129 hlt
      · cases hmean
      · cases hmean
      · cases hmean
      · cases hmean
      · cases hmean
      · cases hmean
      · cases hmean
      · have heq := (Icmp6Message.otherInformational.inj (Option.some.inj hmean)).1
        have hlt256 : icmpType m < 256 := byteAt_lt m 0
        have : t.toNat = icmpType m := by rw [← heq]; simp [Nat.mod_eq_of_lt hlt256]
        omega

private theorem runEncode6_spec (s d : BitVec 128) (x : Icmp6Message) :
    runEncode6 s d x ⦃ res =>
      (∀ b, res = some b → Icmp6Encodes s d x b) ∧
      ((∃ b, Icmp6Encodes s d x b) → ∃ b, res = some b) ⦄ := by
  cases x with
  | destinationUnreachable c inv => exact runEncode6_spec_known s d _ (Or.inl ⟨c, inv, rfl⟩)
  | packetTooBig mtu inv => exact runEncode6_spec_known s d _ (Or.inr (Or.inl ⟨mtu, inv, rfl⟩))
  | timeExceeded c inv => exact runEncode6_spec_known s d _ (Or.inr (Or.inr (Or.inl ⟨c, inv, rfl⟩)))
  | parameterProblem c ptr inv => exact runEncode6_spec_known s d _ (Or.inr (Or.inr (Or.inr ⟨c, ptr, inv, rfl⟩)))
  | echoRequest c id sq data => exact runEncode6_spec_rest s d _ (Or.inl ⟨c, id, sq, data, Or.inl rfl⟩)
  | echoReply c id sq data => exact runEncode6_spec_rest s d _ (Or.inl ⟨c, id, sq, data, Or.inr rfl⟩)
  | otherError t c body => exact runEncode6_spec_rest s d _ (Or.inr ⟨t, c, body, Or.inl rfl⟩)
  | otherInformational t c body => exact runEncode6_spec_rest s d _ (Or.inr ⟨t, c, body, Or.inr rfl⟩)

/-! ## The top theorems: `Icmp4EncoderContract` and `Icmp6EncoderContract` -/

/-- RFC 792, RFC 1122 3.2.2, RFC 1191 4, RFC 1812 5.2.2 & 5.2.7.1, RFC 6633 3:
the ICMP encoder built from `icmp::write`, `icmp::put16`, `icmp::valid_v4_quote`,
`icmp::reportable_v4_bad_ihl` and `checksum::Internet` realizes an encoder
meeting `Icmp4EncoderContract`: every output it returns satisfies
`Icmp4Encodes`, and every representable `Icmp4Message` produces an output. -/
theorem icmp4_encoder_contract :
    ∃ encode : Icmp4Message → Option FictionetSpec.Ip.Bytes,
      Icmp4EncoderContract encode ∧
      ∀ x : Icmp4Message,
        (do
          let prepared : Option (icmp.Message × FictionetSpec.Ip.Bytes) ←
            match x with
            | .echoReply c id sq data =>
              ok (if c = 0 then some (.V4EchoReply { identifier := UScalar.mk id, sequence := UScalar.mk sq }, data)
                else none)
            | .destinationUnreachable c mtu orig => do
              let okq ← icmp.valid_v4_quote (Slice.from (toWire (orig.take 60)) (slice_take60_le orig))
              ok (if okq then
                some (.V4DestinationUnreachable (UScalar.mk c)
                  (match mtu with | none => .Unused | some v => .Mtu (UScalar.mk v)), orig)
                else none)
            | .sourceQuench _ orig => ok (some (.V4SourceQuench, orig))
            | .redirect c gw orig => do
              let okq ← icmp.valid_v4_quote (Slice.from (toWire (orig.take 60)) (slice_take60_le orig))
              ok (if okq then
                some (.V4Redirect (UScalar.mk c)
                  (Std.Array.make 4#usize (Wire.beBytes 4 gw.toNat) (by simp [Wire.length_beBytes])), orig)
                else none)
            | .echo c id sq data =>
              ok (if c = 0 then some (.V4EchoRequest { identifier := UScalar.mk id, sequence := UScalar.mk sq }, data)
                else none)
            | .timeExceeded c orig => do
              let okq ← icmp.valid_v4_quote (Slice.from (toWire (orig.take 60)) (slice_take60_le orig))
              ok (if okq then some (.V4TimeExceeded (UScalar.mk c), orig) else none)
            | .parameterProblem c ptr orig => do
              let qslice := Slice.from (toWire (orig.take 60)) (slice_take60_le orig)
              let okq ← icmp.valid_v4_quote qslice
              if okq then ok (some (.V4ParameterProblem (UScalar.mk c) (UScalar.mk ptr), orig))
              else if c = 0 ∧ ptr = 0 then do
                let okr ← icmp.reportable_v4_bad_ihl qslice
                ok (if okr then some (.V4ParameterProblem (UScalar.mk c) (UScalar.mk ptr), orig) else none)
              else ok none
            | .timestamp c id sq o r t =>
              ok (if c = 0 then
                some (.V4TimestampRequest
                  { echo := { identifier := UScalar.mk id, sequence := UScalar.mk sq },
                    originate := UScalar.mk o, receive := UScalar.mk r, transmit := UScalar.mk t }, [])
                else none)
            | .timestampReply c id sq o r t =>
              ok (if c = 0 then
                some (.V4TimestampReply
                  { echo := { identifier := UScalar.mk id, sequence := UScalar.mk sq },
                    originate := UScalar.mk o, receive := UScalar.mk r, transmit := UScalar.mk t }, [])
                else none)
            | .informationRequest c id sq =>
              ok (if c = 0 then
                some (.V4InformationRequest { identifier := UScalar.mk id, sequence := UScalar.mk sq }, [])
                else none)
            | .informationReply c id sq =>
              ok (if c = 0 then
                some (.V4InformationReply { identifier := UScalar.mk id, sequence := UScalar.mk sq }, [])
                else none)
            | .unknown t c body => ok (some (.V4Unknown (UScalar.mk t) (UScalar.mk c), body))
          match prepared with
          | none => ok none
          | some (msg, body) => do
            let (r, buf) ← icmp.write { checksum := 0#u16, message := msg }
              (Array.to_slice (Std.Array.repeat 20#usize 0#u8))
            match r with
            | .Err _ => ok none
            | .Ok n => do
              let cs ← (do
                let st ← fictionet_codec.checksum.Internet.new
                let st1 ← (buf.val.take n.val ++ toWire body).foldlM
                  fictionet_codec.checksum.Internet.Insts.Fictionet_codecParseBytewise.byte st
                fictionet_codec.checksum.Internet.value st1)
              let buf' ← icmp.put16 buf 2#usize cs
              ok (some (List.map (fun (b : U8) => UInt8.ofBitVec b.bv) (buf'.val.take n.val) ++ body)))
        ⦃ res => res = encode x ⦄ := by
  have hex : ∀ x, ∃ res, runEncode4 x = ok res ∧
      (∀ b, res = some b → Icmp4Encodes x b) ∧ ((∃ b, Icmp4Encodes x b) → ∃ b, res = some b) :=
    fun x => ok_of_spec (runEncode4_spec x)
  refine ⟨fun x => Classical.choose (hex x), ⟨fun x b hb => ?_, fun x h => ?_⟩, fun x => ?_⟩
  · exact (Classical.choose_spec (hex x)).2.1 b hb
  · exact (Classical.choose_spec (hex x)).2.2 h
  · let r := Classical.choose (hex x)
    have hr : runEncode4 x = ok r := (Classical.choose_spec (hex x)).1
    change runEncode4 x ⦃ res => res = r ⦄
    rw [hr, WP.spec_ok]

/-- RFC 4443 sections 2.1, 2.3, 3 and 4, RFC 7112: the ICMPv6 encoder built from
`icmp::write`, `icmp::put16`, `icmp::pseudo6` and `checksum::Internet` realizes
an encoder meeting `Icmp6EncoderContract`: every output it returns satisfies
`Icmp6Encodes`, and every representable `Icmp6Message` produces an output. -/
theorem icmp6_encoder_contract :
    ∃ encode : BitVec 128 → BitVec 128 → Icmp6Message → Option FictionetSpec.Ip.Bytes,
      Icmp6EncoderContract encode ∧
      ∀ (s d : BitVec 128) (x : Icmp6Message),
        (do
          let prepared : Option (icmp.Message × FictionetSpec.Ip.Bytes) :=
            match x with
            | .destinationUnreachable c inv => some (.V6DestinationUnreachable (UScalar.mk c), inv)
            | .packetTooBig mtu inv => some (.V6PacketTooBig (UScalar.mk mtu), inv)
            | .timeExceeded c inv => some (.V6TimeExceeded (UScalar.mk c), inv)
            | .parameterProblem c ptr inv => some (.V6ParameterProblem (UScalar.mk c) (UScalar.mk ptr), inv)
            | .echoRequest c id sq data =>
              if c = 0 then some (.V6EchoRequest { identifier := UScalar.mk id, sequence := UScalar.mk sq }, data)
              else none
            | .echoReply c id sq data =>
              if c = 0 then some (.V6EchoReply { identifier := UScalar.mk id, sequence := UScalar.mk sq }, data)
              else none
            | .otherError t c body =>
              if t.toNat < 128 then some (.V6Unknown (UScalar.mk t) (UScalar.mk c), body)
              else none
            | .otherInformational t c body =>
              if 128 ≤ t.toNat then some (.V6Unknown (UScalar.mk t) (UScalar.mk c), body)
              else none
          match prepared with
          | none => ok none
          | some (msg, body) => do
            let (r, buf) ← icmp.write { checksum := 0#u16, message := msg }
              (Array.to_slice (Std.Array.repeat 20#usize 0#u8))
            match r with
            | .Err _ => ok none
            | .Ok n => do
              let cs ← (do
                let st ← icmp.pseudo6 (UScalar.mk s) (UScalar.mk d)
                  (UScalar.mk (BitVec.ofNat 32 (n.val + body.length)))
                let st1 ← (buf.val.take n.val ++ toWire body).foldlM
                  fictionet_codec.checksum.Internet.Insts.Fictionet_codecParseBytewise.byte st
                fictionet_codec.checksum.Internet.value st1)
              let buf' ← icmp.put16 buf 2#usize cs
              ok (some (List.map (fun (b : U8) => UInt8.ofBitVec b.bv) (buf'.val.take n.val) ++ body)))
        ⦃ res => res = encode s d x ⦄ := by
  have hex : ∀ s d x, ∃ res, runEncode6 s d x = ok res ∧
      (∀ b, res = some b → Icmp6Encodes s d x b) ∧ ((∃ b, Icmp6Encodes s d x b) → ∃ b, res = some b) :=
    fun s d x => ok_of_spec (runEncode6_spec s d x)
  refine ⟨fun s d x => Classical.choose (hex s d x),
    ⟨fun s d x b hb => ?_, fun s d x h => ?_⟩, fun s d x => ?_⟩
  · exact (Classical.choose_spec (hex s d x)).2.1 b hb
  · exact (Classical.choose_spec (hex s d x)).2.2 h
  · let r := Classical.choose (hex s d x)
    have hr : runEncode6 s d x = ok r := (Classical.choose_spec (hex s d x)).1
    change runEncode6 s d x ⦃ res => res = r ⦄
    rw [hr, WP.spec_ok]

#print axioms icmp4_bad_ihl_reportable
#print axioms icmp4_encoder_contract
#print axioms icmp6_encoder_contract

end IcmpEncoder
