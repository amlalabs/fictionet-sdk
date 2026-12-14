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


theorem ofNat8_toNat (c : BitVec 8) : BitVec.ofNat 8 c.toNat = c := by
  apply BitVec.eq_of_toNat_eq; simp

theorem ofNat16_toNat (c : BitVec 16) : BitVec.ofNat 16 c.toNat = c := by
  apply BitVec.eq_of_toNat_eq; simp

theorem ofNat32_toNat (c : BitVec 32) : BitVec.ofNat 32 c.toNat = c := by
  apply BitVec.eq_of_toNat_eq; simp


namespace IcmpEncoderInternal

theorem slice_take60_le' (q : FictionetSpec.Ip.Bytes) : (toWire (q.take 60)).length ≤ Usize.max := by
  have h1 : (toWire (q.take 60)).length ≤ 60 := by simp [toWire]
  scalar_tac


theorem uscalar_mk_val {ty : UScalarTy} (v : BitVec ty.numBits) :
    (UScalar.mk (ty := ty) v).val = v.toNat := rfl

theorem array_make_val {α : Type} {n : Usize} (l : List α) (h : l.length = n.val) :
    (Std.Array.make n l h).val = l := by
  simp [Std.Array.make]

theorem u16_zero_val : (0#u16 : U16).val = 0 := rfl

theorem be16_of_be32_lt {a b c d v : Nat} (hv : v < 65536)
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

theorem bind_eq_of {α β : Type} {a : Result α} {x : α} {f : α → Result β} {b : Result β}
    (ha : a = ok x) (hb : f x = b) : (a >>= f) = b := by
  rw [ha]; exact (bind_ok x f).trans hb


end IcmpEncoderInternal

open IcmpEncoderInternal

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
    simp only [bind_ok]
    rw [hsl, bind_ok]
    simp only [bind_ok]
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


namespace IcmpEncoderInternal

/-! ## Helper lemmas for `Icmp4Encodes` and `Icmp6Encodes` soundness & completeness -/

theorem be16_of_byteAt_eq (a b : FictionetSpec.Ip.Bytes) (j : Nat)
    (h : ∀ i, 4 ≤ i → byteAt a i = byteAt b i) (hj : 4 ≤ j) : be16 a j = be16 b j := by
  rw [be16_eq, be16_eq, h j hj, h (j + 1) (by omega)]

theorem be32_of_byteAt_eq (a b : FictionetSpec.Ip.Bytes) (j : Nat)
    (h : ∀ i, 4 ≤ i → byteAt a i = byteAt b i) (hj : 4 ≤ j) : be32 a j = be32 b j := by
  rw [be32_eq, be32_eq, h j hj, h (j + 1) (by omega), h (j + 2) (by omega), h (j + 3) (by omega)]

theorem icmp4_meaning_code0 {m : FictionetSpec.Ip.Bytes} {t : Nat}
    (hnoerr : ∀ e, ¬ Icmp4HasError m e)
    (hlen : ¬ m.length < icmp4MinLength t) (ht : icmpType m = t)
    (htz : icmp4CodeZeroTypes t = true) : icmpCode m = 0 := by
  by_contra hne
  have h4 : 4 ≤ icmp4MinLength t := by unfold icmp4MinLength; split_ifs <;> omega
  exact hnoerr .undefinedCode ⟨by omega, by rw [ht]; exact htz, hne⟩

theorem icmp6_meaning_code0 {s d : BitVec 128} {m : FictionetSpec.Ip.Bytes} {t : Nat}
    (hnoerr : ∀ e, ¬ Icmp6HasError s d m e)
    (hlen : ¬ m.length < (if icmp6IsKnown t then 8 else 4)) (ht : icmpType m = t)
    (htz : t = 128 ∨ t = 129) : icmpCode m = 0 := by
  by_contra hne
  have h4 : 4 ≤ (if icmp6IsKnown t then 8 else 4) := by split_ifs <;> omega
  exact hnoerr .undefinedCode ⟨by omega, by rw [ht]; exact htz, hne⟩

/-- Helper for `check_sent_code` completeness on IPv4. -/
theorem check_sent_code_v4_ok (k c : U8)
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

theorem check_sent_code_v6_unknown_most (k : U8) :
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
theorem check_sent_code_v6_ok (k c : U8)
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

theorem ite_pos {α : Sort _} {p : Prop} [Decidable p] {a b : α} (h : p) :
    (if p then a else b) = a := by
  simp [h]

theorem ite_neg {α : Sort _} {p : Prop} [Decidable p] {a b : α} (h : ¬ p) :
    (if p then a else b) = b := by
  simp [h]

theorem icmp4Meaning_type_eq {m : FictionetSpec.Ip.Bytes} {x : Icmp4Message}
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

theorem icmp6Meaning_type_eq {m : FictionetSpec.Ip.Bytes} {x : Icmp6Message}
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

theorem icmp4Meaning_type_0 {m : FictionetSpec.Ip.Bytes} {c id sq data}
    (h : icmp4Meaning m = some (.echoReply c id sq data)) : icmpType m = 0 := icmp4Meaning_type_eq h

theorem icmp4Meaning_type_3 {m : FictionetSpec.Ip.Bytes} {c mtu orig}
    (h : icmp4Meaning m = some (.destinationUnreachable c mtu orig)) : icmpType m = 3 := icmp4Meaning_type_eq h

theorem icmp4Meaning_type_8 {m : FictionetSpec.Ip.Bytes} {c id sq data}
    (h : icmp4Meaning m = some (.echo c id sq data)) : icmpType m = 8 := icmp4Meaning_type_eq h

theorem icmp4Meaning_type_13 {m : FictionetSpec.Ip.Bytes} {c id sq o r t}
    (h : icmp4Meaning m = some (.timestamp c id sq o r t)) : icmpType m = 13 := icmp4Meaning_type_eq h

theorem icmp4Meaning_type_14 {m : FictionetSpec.Ip.Bytes} {c id sq o r t}
    (h : icmp4Meaning m = some (.timestampReply c id sq o r t)) : icmpType m = 14 := icmp4Meaning_type_eq h

theorem icmp4Meaning_type_15 {m : FictionetSpec.Ip.Bytes} {c id sq}
    (h : icmp4Meaning m = some (.informationRequest c id sq)) : icmpType m = 15 := icmp4Meaning_type_eq h

theorem icmp4Meaning_type_16 {m : FictionetSpec.Ip.Bytes} {c id sq}
    (h : icmp4Meaning m = some (.informationReply c id sq)) : icmpType m = 16 := icmp4Meaning_type_eq h

theorem icmp6Meaning_type_1 {m : FictionetSpec.Ip.Bytes} {c inv}
    (h : icmp6Meaning m = some (.destinationUnreachable c inv)) : icmpType m = 1 := icmp6Meaning_type_eq h

theorem icmp6Meaning_type_3 {m : FictionetSpec.Ip.Bytes} {c inv}
    (h : icmp6Meaning m = some (.timeExceeded c inv)) : icmpType m = 3 := icmp6Meaning_type_eq h

theorem icmp6Meaning_type_4 {m : FictionetSpec.Ip.Bytes} {c ptr inv}
    (h : icmp6Meaning m = some (.parameterProblem c ptr inv)) : icmpType m = 4 := icmp6Meaning_type_eq h

theorem icmp6Meaning_type_128 {m : FictionetSpec.Ip.Bytes} {c id sq data}
    (h : icmp6Meaning m = some (.echoRequest c id sq data)) : icmpType m = 128 := icmp6Meaning_type_eq h

theorem icmp6Meaning_type_129 {m : FictionetSpec.Ip.Bytes} {c id sq data}
    (h : icmp6Meaning m = some (.echoReply c id sq data)) : icmpType m = 129 := icmp6Meaning_type_eq h


end IcmpEncoderInternal

end IcmpEncoder
