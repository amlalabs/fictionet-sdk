import Ipv4Write

/-! # IPv4 fragment header writer against RFC 791 sections 3.1 and 3.2

`ipv4::write_fragment` writes a twenty-octet IPv4 header with explicit
`more_fragments` and 13-bit `fragment_offset` fields into the front of `out`,
enforcing:
* `20 ≤ out.length ≤ 65535`
* `fragment_offset ≤ 8191` (`0x1fff`)
* `more_fragments = true → (out.length - 20) % 8 = 0` (RFC 791 §3.2)
* `header.dont_fragment = true → more_fragments = false ∧ fragment_offset = 0`
  (RFC 791 §3.2: DF forbids fragmentation).

When all preconditions hold, the resulting octets satisfy `Ipv4Encodes` with
exact header fields and untouched payload; otherwise it returns `(false, out)`.
-/

open Aeneas Aeneas.Std Result
open fictionet_proto_ip fictionet_codec CodecMeaning FictionetSpec.Ip Ipv4Write

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Ipv4WriteFrag

local notation "wire" l => List.map (fun (x : U8) => UInt8.ofBitVec (UScalar.bv x)) l

/-- Preconditions under which `ipv4::write_fragment` writes a valid IPv4 fragment header. -/
def ValidFragArgs (len : Nat) (df mf : Bool) (off : Nat) : Prop :=
  20 ≤ len ∧ len ≤ 65535 ∧ off ≤ 8191 ∧
  (mf = true → (len - 20) % 8 = 0) ∧
  (df = true → mf = false ∧ off = 0)

private theorem fold_header_sum (vt tot id fl tp src dst : Nat) (hvt : 0 < vt) :
    Wire.foldCarries (vt + tot + id + fl + tp + src + dst) =
      Wire.foldCarries (vt + tot + id + fl + tp + (src / 65536 + src % 65536) +
        (dst / 65536 + dst % 65536)) := by
  have hs := Nat.div_add_mod src 65536
  have hd := Nat.div_add_mod dst 65536
  exact foldCarries_congr (by omega) (by omega)

theorem write_fragment_spec (out : Slice U8) (o : ipv4.Outgoing) (mf : Bool) (off : U16)
    (hok : ValidFragArgs out.length o.dont_fragment mf off.val) :
    ipv4.write_fragment out o mf off ⦃ r => r.1 = true ∧ r.2.length = out.length ∧
      ∃ (t1 t0 i1 i0 f1 f0 c0 c1 : U8) (S D : List U8),
        r.2.val = Ipv4Encode.hdrList 69#u8 o.tos t1 t0 i1 i0 f1 f0 o.ttl o.protocol c0 c1 S D [] ++
          out.val.drop 20 ∧
        t1.val * 256 + t0.val = out.length ∧ i1.val * 256 + i0.val = o.identification.val ∧
        f1.val * 256 + f0.val =
          (if o.dont_fragment then 16384 else 0) + (if mf then 8192 else 0) + off.val ∧
        S.length = 4 ∧ D.length = 4 ∧
        FictionetSpec.Ip.beNat (wire S) 0 4 = o.source.val ∧
        FictionetSpec.Ip.beNat (wire D) 0 4 = o.destination.val ∧
        c0.val * 256 + c1.val = Wire.internetChecksum
          (Ipv4Encode.hdrList 69#u8 o.tos t1 t0 i1 i0 f1 f0 o.ttl o.protocol 0#u8 0#u8 S D []) ⦄ := by
  obtain ⟨h20, hmax, hoff, halign, hdf⟩ := hok
  have hav : out.val.length = out.length := rfl
  unfold ipv4.write_fragment
  dsimp only
  have hmin : ipv4.HEADER_MIN = 20#usize := by unfold ipv4.HEADER_MIN; rfl
  have hmx : ipv4.TOTAL_MAX = 65535#usize := by unfold ipv4.TOTAL_MAX; rfl
  rw [hmin, hmx]
  have c1' : ¬ Slice.len out < 20#usize := by scalar_tac
  have c2' : ¬ Slice.len out > 65535#usize := by scalar_tac
  have c3' : ¬ off > 8191#u16 := by scalar_tac
  simp only [c1', c2', c3', ↓reduceIte]
  step as ⟨plen, hplen⟩
  step as ⟨bmult, hbmult⟩
  have hplen' : plen.val = out.length - 20 := by simpa [Slice.len_val] using hplen
  have hcmf : (mf && (¬ bmult)) = false := by
    cases hmf : mf with
    | false => rfl
    | true =>
      have hal : plen.val % 8 = 0 := by rw [hplen']; exact halign hmf
      have hbT : bmult = true := Eq.mpr hbmult hal
      simp [hbT]
  have hcdf : (o.dont_fragment && (mf || (off != 0#u16))) = false := by
    cases hdf' : o.dont_fragment with
    | false => rfl
    | true =>
      obtain ⟨hmf0, hoff0⟩ := hdf hdf'
      have hoff_eq : off = 0#u16 := UScalar.eq_of_val_eq hoff0
      simp [hmf0, hoff_eq]
  simp only [hcmf, hcdf, Bool.false_eq_true, ↓reduceIte, lift, bind_ok]
  set total : U16 := UScalar.cast .U16 (Slice.len out)
  have tv : total.val = out.length := by
    show (UScalar.cast .U16 (Slice.len out)).val = out.length
    rw [UScalar.cast_val_eq, Slice.len_val]; simp; omega
  set ver_tos : U16 := 17664#u16 ||| core.convert.num.FromU16U8.from o.tos
  have htos_lt := u8_lt o.tos
  have hver_tos_val : ver_tos.val = 69 * 256 + o.tos.val := by
    show (17664#u16 ||| core.convert.num.FromU16U8.from o.tos).val = _
    rw [UScalar.val_or, core.convert.num.FromU16U8.from_val_eq]
    exact lor_eq_add 17664 o.tos.val 8 (by decide) (by omega)
  obtain ⟨df_bit, hdf_eq, vdf⟩ : ∃ df_bit : U16,
      (if o.dont_fragment then ok 16384#u16 else ok 0#u16) = ok df_bit ∧
        df_bit.val = (if o.dont_fragment then 16384 else 0) := by
    cases o.dont_fragment <;> simp
  obtain ⟨mf_bit, hmf_eq, vmf⟩ : ∃ mf_bit : U16,
      (if mf then ok 8192#u16 else ok 0#u16) = ok mf_bit ∧
        mf_bit.val = (if mf then 8192 else 0) := by
    cases mf <;> simp
  rw [hdf_eq, hmf_eq]
  simp only [bind_ok]
  set flags : U16 := (df_bit ||| mf_bit) ||| off
  have vfl : flags.val =
      (if o.dont_fragment then 16384 else 0) + (if mf then 8192 else 0) + off.val := by
    show ((df_bit ||| mf_bit) ||| off).val = _
    rw [UScalar.val_or, UScalar.val_or, vdf, vmf]
    have e1 : (if o.dont_fragment then 16384 else 0) ||| (if mf then 8192 else 0) =
        (if o.dont_fragment then 16384 else 0) + (if mf then 8192 else 0) := by
      cases o.dont_fragment <;> cases mf <;> decide
    rw [e1]
    exact lor_eq_add _ _ 13 (by cases o.dont_fragment <;> cases mf <;> decide) (by omega)
  step as ⟨i7, hi7, _⟩
  set ttl_proto : U16 := i7 ||| core.convert.num.FromU16U8.from o.protocol
  have httl_lt := u8_lt o.ttl
  have hproto_lt := u8_lt o.protocol
  have httl_proto_val : ttl_proto.val = o.ttl.val * 256 + o.protocol.val := by
    have hu16 : U16.size = 65536 := by simp [U16.size, U16.numBits]
    show (i7 ||| core.convert.num.FromU16U8.from o.protocol).val = _
    rw [UScalar.val_or, hi7, core.convert.num.FromU16U8.from_val_eq,
      core.convert.num.FromU16U8.from_val_eq,
      Nat.shiftLeft_eq, hu16, Nat.mod_eq_of_lt (by omega)]
    exact lor_eq_add _ _ 8 (by omega) (by omega)
  have hv_lt := u16_lt ver_tos
  have ht_lt := u16_lt total
  have hid_lt := u16_lt o.identification
  have hfl_lt := u16_lt flags
  have htp_lt := u16_lt ttl_proto
  have hsrc_lt := u32_lt o.source
  have hdst_lt := u32_lt o.destination
  have f_vt := core.convert.num.FromU64U16.from_val_eq ver_tos
  have f_tot := core.convert.num.FromU64U16.from_val_eq total
  have f_id := core.convert.num.FromU64U16.from_val_eq o.identification
  have f_fl := core.convert.num.FromU64U16.from_val_eq flags
  have f_tp := core.convert.num.FromU64U16.from_val_eq ttl_proto
  have f_src := core.convert.num.FromU64U32.from_val_eq o.source
  have f_dst := core.convert.num.FromU64U32.from_val_eq o.destination
  step as ⟨i11, hi11⟩
  step as ⟨i13, hi13⟩
  step as ⟨i15, hi15⟩
  step as ⟨i17, hi17⟩
  step as ⟨i19, hi19⟩
  step as ⟨i21, hi21⟩
  have hi21_val : i21.val = ver_tos.val + total.val + o.identification.val + flags.val +
      ttl_proto.val + o.source.val + o.destination.val := by omega
  step with of_total_spec i21 as ⟨st, hst_odd, hst_sum⟩
  step with value_spec st as ⟨sum, hsum⟩
  have hsum_lt := u16_lt sum
  have f_sum := core.convert.num.FromU64U16.from_val_eq sum
  step as ⟨i24, hi24, _⟩
  step as ⟨i26, hi26, _⟩
  step as ⟨i29, hi29, _⟩
  have hu64 : U64.size = 2 ^ 64 := by simp [U64.size, U64.numBits]
  have hi24_val : i24.val = ver_tos.val * 2 ^ 48 := by
    rw [hi24, f_vt, Nat.shiftLeft_eq, hu64, Nat.mod_eq_of_lt (by omega)]
  have hi26_val : i26.val = total.val * 2 ^ 32 := by
    rw [hi26, f_tot, Nat.shiftLeft_eq, hu64, Nat.mod_eq_of_lt (by omega)]
  have hi29_val : i29.val = o.identification.val * 2 ^ 16 := by
    rw [hi29, f_id, Nat.shiftLeft_eq, hu64, Nat.mod_eq_of_lt (by omega)]
  have hw0_val : (((i24 ||| i26) ||| i29) ||| core.convert.num.FromU64U16.from flags).val =
      ver_tos.val * 2 ^ 48 + total.val * 2 ^ 32 + o.identification.val * 2 ^ 16 + flags.val := by
    rw [UScalar.val_or, UScalar.val_or, UScalar.val_or, hi24_val, hi26_val, hi29_val, f_fl]
    have e1 : ver_tos.val * 2 ^ 48 ||| total.val * 2 ^ 32 =
        ver_tos.val * 2 ^ 48 + total.val * 2 ^ 32 :=
      lor_eq_add _ _ 48 (by rw [Nat.mul_mod_left]) (by omega)
    have e2 : ver_tos.val * 2 ^ 48 + total.val * 2 ^ 32 ||| o.identification.val * 2 ^ 16 =
        ver_tos.val * 2 ^ 48 + total.val * 2 ^ 32 + o.identification.val * 2 ^ 16 :=
      lor_eq_add _ _ 32 (by omega) (by omega)
    have e3 : ver_tos.val * 2 ^ 48 + total.val * 2 ^ 32 + o.identification.val * 2 ^ 16 ||| flags.val =
        ver_tos.val * 2 ^ 48 + total.val * 2 ^ 32 + o.identification.val * 2 ^ 16 + flags.val :=
      lor_eq_add _ _ 16 (by omega) (by omega)
    rw [e1, e2, e3]
  step with put64_spec out 0#usize _ (by scalar_tac) as ⟨out1, v1, l1⟩
  step as ⟨i34, hi34, _⟩
  step as ⟨i36, hi36, _⟩
  have hi34_val : i34.val = ttl_proto.val * 2 ^ 48 := by
    rw [hi34, f_tp, Nat.shiftLeft_eq, hu64, Nat.mod_eq_of_lt (by omega)]
  have hi36_val : i36.val = sum.val * 2 ^ 32 := by
    rw [hi36, f_sum, Nat.shiftLeft_eq, hu64, Nat.mod_eq_of_lt (by omega)]
  have hw1_val : ((i34 ||| i36) ||| core.convert.num.FromU64U32.from o.source).val =
      ttl_proto.val * 2 ^ 48 + sum.val * 2 ^ 32 + o.source.val := by
    rw [UScalar.val_or, UScalar.val_or, hi34_val, hi36_val, f_src]
    have e1 : ttl_proto.val * 2 ^ 48 ||| sum.val * 2 ^ 32 =
        ttl_proto.val * 2 ^ 48 + sum.val * 2 ^ 32 :=
      lor_eq_add _ _ 48 (by rw [Nat.mul_mod_left]) (by omega)
    have e2 : ttl_proto.val * 2 ^ 48 + sum.val * 2 ^ 32 ||| o.source.val =
        ttl_proto.val * 2 ^ 48 + sum.val * 2 ^ 32 + o.source.val :=
      lor_eq_add _ _ 32 (by omega) (by omega)
    rw [e1, e2]
  step with put64_spec out1 8#usize _ (by scalar_tac) as ⟨out2, v2, l2⟩
  rw [v1, wr_wr' _ _ _ _ _ (by simp [be8_len]) (by simp [be8_len]; omega)] at v2
  step with put32_spec out2 16#usize o.destination (by scalar_tac) as ⟨out3, v3, l3⟩
  rw [v2, wr_wr' _ _ _ _ _ (by simp [be8_len]) (by simp [be8_len, be4_len]; omega)] at v3
  have hbe0 : Wire.beBytes 8 (((i24 ||| i26) ||| i29) ||| core.convert.num.FromU64U16.from flags).val =
      [69#u8, o.tos] ++ Wire.beBytes 2 total.val ++
        Wire.beBytes 2 o.identification.val ++ Wire.beBytes 2 flags.val := by
    let L1 : List U8 := [69#u8, o.tos] ++ Wire.beBytes 2 total.val ++
      Wire.beBytes 2 o.identification.val ++ Wire.beBytes 2 flags.val
    have hL1_len : L1.length = 8 := by simp [L1, be2_len]
    have hL1_nat : Wire.beNat L1 =
        ver_tos.val * 2 ^ 48 + total.val * 2 ^ 32 + o.identification.val * 2 ^ 16 + flags.val := by
      simp only [L1, Wire.beNat_append, be2_len, beNat_be2 _ ht_lt, beNat_be2 _ hid_lt,
        beNat_be2 _ hfl_lt]
      have hpair : Wire.beNat [69#u8, o.tos] = ver_tos.val := by
        simp only [Wire.beNat, List.foldl_cons, List.foldl_nil, hver_tos_val]
        rfl
      rw [hpair]
      ring
    rw [hw0_val, ← hL1_nat, ← hL1_len, Wire.beBytes_beNat]
  have hbe1 : Wire.beBytes 8 ((i34 ||| i36) ||| core.convert.num.FromU64U32.from o.source).val =
      [o.ttl, o.protocol] ++ Wire.beBytes 2 sum.val ++ Wire.beBytes 4 o.source.val := by
    let L2 : List U8 := [o.ttl, o.protocol] ++ Wire.beBytes 2 sum.val ++ Wire.beBytes 4 o.source.val
    have hL2_len : L2.length = 8 := by simp [L2, be2_len, be4_len]
    have hL2_nat : Wire.beNat L2 =
        ttl_proto.val * 2 ^ 48 + sum.val * 2 ^ 32 + o.source.val := by
      simp only [L2, Wire.beNat_append, be2_len, be4_len, beNat_be2 _ hsum_lt, beNat_be4 _ hsrc_lt]
      have hpair : Wire.beNat [o.ttl, o.protocol] = ttl_proto.val := by
        simp only [Wire.beNat, List.foldl_cons, List.foldl_nil, httl_proto_val]
        ring
      rw [hpair]
      ring
    rw [hw1_val, ← hL2_nat, ← hL2_len, Wire.beBytes_beNat]
  rw [hbe0, hbe1, be2_eq total.val, be2_eq o.identification.val, be2_eq flags.val,
    be2_eq sum.val] at v3
  refine ⟨by rw [l3, l2, l1], Wire.byte (total.val / 256), Wire.byte total.val,
    Wire.byte (o.identification.val / 256), Wire.byte o.identification.val,
    Wire.byte (flags.val / 256), Wire.byte flags.val, Wire.byte (sum.val / 256), Wire.byte sum.val,
    Wire.beBytes 4 o.source.val, Wire.beBytes 4 o.destination.val, ?_, ?_, ?_, ?_, be4_len _,
    be4_len _, ip_beNat4 _ _ rfl (u32_lt _), ip_beNat4 _ _ rfl (u32_lt _), ?_⟩
  · rw [v3, wr_zero]
    simp only [Ipv4Encode.hdrList, List.append_nil, List.cons_append, List.nil_append,
      List.append_assoc, List.length_cons, List.length_append, be4_len]
  · rw [be2_val _ ht_lt, tv]
  · rw [be2_val _ hid_lt]
  · rw [be2_val _ hfl_lt, vfl]
  · rw [be2_val _ hsum_lt, hsum, pendingSum, hst_odd, hst_sum]
    unfold Wire.internetChecksum Wire.onesSum
    congr 1
    have hw_hdr : (Wire.words16 (Ipv4Encode.hdrList 69#u8 o.tos
        (Wire.byte (total.val / 256)) (Wire.byte total.val)
        (Wire.byte (o.identification.val / 256)) (Wire.byte o.identification.val)
        (Wire.byte (flags.val / 256)) (Wire.byte flags.val)
        o.ttl o.protocol 0#u8 0#u8
        (Wire.beBytes 4 o.source.val) (Wire.beBytes 4 o.destination.val) [])).sum =
        ver_tos.val + total.val + o.identification.val + flags.val + ttl_proto.val +
          (o.source.val / 65536 + o.source.val % 65536) +
          (o.destination.val / 65536 + o.destination.val % 65536) := by
      simp only [Ipv4Encode.hdrList, List.append_nil, List.cons_append, List.nil_append,
        Wire.words16, List.sum_cons]
      have hwa := Wire.words16_sum_append (Wire.beBytes 4 o.source.val)
        (Wire.beBytes 4 o.destination.val) (by simp [be4_len])
      rw [hwa, words16_be4_sum _ hsrc_lt, words16_be4_sum _ hdst_lt,
        be2_val _ ht_lt, be2_val _ hid_lt, be2_val _ hfl_lt, hver_tos_val, httl_proto_val]
      simp only [show (69#u8 : U8).val = 69 from rfl, show (0#u8 : U8).val = 0 from rfl]
      ring
    rw [hw_hdr, hi21_val]
    exact fold_header_sum ver_tos.val total.val o.identification.val flags.val ttl_proto.val
      o.source.val o.destination.val (by omega)

theorem write_fragment_false (out : Slice U8) (o : ipv4.Outgoing) (mf : Bool) (off : U16)
    (hbad : ¬ ValidFragArgs out.length o.dont_fragment mf off.val) :
    ipv4.write_fragment out o mf off ⦃ r => r = (false, out) ⦄ := by
  unfold ipv4.write_fragment
  dsimp only
  have hmin : ipv4.HEADER_MIN = 20#usize := by unfold ipv4.HEADER_MIN; rfl
  have hmx : ipv4.TOTAL_MAX = 65535#usize := by unfold ipv4.TOTAL_MAX; rfl
  rw [hmin, hmx]
  by_cases h1 : out.length < 20
  · have : Slice.len out < 20#usize := by scalar_tac
    simp [this]
  have n1 : ¬ Slice.len out < 20#usize := by scalar_tac
  by_cases h2 : 65535 < out.length
  · have : Slice.len out > 65535#usize := by scalar_tac
    simp [n1, this]
  have n2 : ¬ Slice.len out > 65535#usize := by scalar_tac
  by_cases h3 : 8191 < off.val
  · have : off > 8191#u16 := by scalar_tac
    simp [n1, n2, this]
  have n3 : ¬ off > 8191#u16 := by scalar_tac
  simp only [n1, n2, n3, ↓reduceIte]
  step as ⟨plen, hplen⟩
  step as ⟨bmult, hbmult⟩
  have hplen' : plen.val = out.length - 20 := by simpa [Slice.len_val] using hplen
  by_cases h4 : mf = true ∧ (out.length - 20) % 8 ≠ 0
  · have hbF : bmult = false := by
      cases hb : bmult with
      | false => rfl
      | true =>
        have : plen.val % 8 = 0 := Eq.mp hbmult hb
        rw [hplen'] at this; exact absurd this h4.2
    have hcond : (mf && !bmult) = true := by simp [h4.1, hbF]
    simp [hcond]
  have h4' : mf = true → (out.length - 20) % 8 = 0 := by
    intro hmf; by_contra hne; exact h4 ⟨hmf, hne⟩
  have hcmf : (mf && !bmult) = false := by
    cases hmf : mf with
    | false => rfl
    | true =>
      have hal : plen.val % 8 = 0 := by rw [hplen']; exact h4' hmf
      have hbT : bmult = true := Eq.mpr hbmult hal
      simp [hbT]
  have h5 : o.dont_fragment = true ∧ (mf = true ∨ off.val ≠ 0) := by
    by_contra h
    apply hbad
    refine ⟨by omega, by omega, by omega, h4', fun hdf => ?_⟩
    by_contra hne
    apply h
    refine ⟨hdf, ?_⟩
    cases mf with
    | true => exact Or.inl rfl
    | false => exact Or.inr (fun ho => hne ⟨rfl, ho⟩)
  have hcdf : (o.dont_fragment && (mf || (off != 0#u16))) = true := by
    simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne]
    refine ⟨h5.1, ?_⟩
    rcases h5.2 with hm | ho
    · exact Or.inl hm
    · exact Or.inr (fun he => ho (by rw [he]; rfl))
  simp [hcmf, hcdf]

/-- RFC 791 sections 3.1 and 3.2: `ipv4::write_fragment` writes a valid encoded
IPv4 fragment header with the given `mf` and `fragment_offset` whenever
`ValidFragArgs` holds, and writes nothing otherwise. -/
theorem ipv4_fragment_write (out : Slice U8) (o : ipv4.Outgoing) (mf : Bool) (off : U16) :
    ipv4.write_fragment out o mf off ⦃ r =>
      match r.1 with
      | true =>
        20 ≤ out.length ∧ out.length ≤ 65535 ∧ off.val ≤ 8191 ∧
        (mf = true → (out.length - 20) % 8 = 0) ∧
        (o.dont_fragment = true → mf = false ∧ off.val = 0) ∧
        r.2.length = out.length ∧
        (wire r.2.val).drop 20 = (wire out.val).drop 20 ∧
        ∃ d, Ipv4Encodes d (wire r.2.val) ∧
          d.header.ihl.toNat = 5 ∧ d.header.totalLength.toNat = out.length ∧
          d.header.tos.toNat = o.tos.val ∧ d.header.identification.toNat = o.identification.val ∧
          d.header.reservedFlag = false ∧ d.header.df = o.dont_fragment ∧ d.header.mf = mf ∧
          d.header.fragmentOffset.toNat = off.val ∧ d.header.ttl.toNat = o.ttl.val ∧
          d.header.protocol.toNat = o.protocol.val ∧ d.header.src.toNat = o.source.val ∧
          d.header.dst.toNat = o.destination.val ∧ d.header.options = [] ∧
          d.payload = (wire out.val).drop 20
      | false =>
        r.2 = out ∧
        ¬ (20 ≤ out.length ∧ out.length ≤ 65535 ∧ off.val ≤ 8191 ∧
          (mf = true → (out.length - 20) % 8 = 0) ∧
          (o.dont_fragment = true → mf = false ∧ off.val = 0)) ⦄ := by
  by_cases hok : ValidFragArgs out.length o.dont_fragment mf off.val
  · apply WP.spec_mono (write_fragment_spec out o mf off hok)
    rintro ⟨flag, r⟩ ⟨hflag, hlen, t1, t0, i1, i0, f1, f0, c0, c1, S, D, hr, ht, hi, hf, hS, hD, hsrc,
      hdst, hc⟩
    dsimp only at hflag hr hlen
    subst hflag
    obtain ⟨h20, hmax, hoff, halign, hdf⟩ := hok
    have hav : out.val.length = out.length := rfl
    have plen : ((wire out.val).drop 20).length = out.length - 20 := by
      simp only [List.length_drop, List.length_map, hav]
    obtain ⟨d, enc, dtos, did, drsv, ddf, dmf, dfo, dttl, dproto, dsrc, ddst, dpay, -, -, -⟩ :=
      Ipv4Encode.encodes_of 69#u8 o.tos t1 t0 i1 i0 f1 f0 o.ttl o.protocol c0 c1 S D []
        ((wire out.val).drop 20) o.dont_fragment mf off.val hS hD (by simp) (by simp) (by simp)
        (by rw [ht, plen]; simp; omega) (by rw [hf]) hoff (by intro hm; rw [plen]; exact halign hm) hc
        (by simp [frameIpv4Options]) (by simp [frameIpv4Options])
        (by simp [frameIpv4Options, Ipv4Options.walkOk])
    have wr2 : (wire r.val) =
        (wire (Ipv4Encode.hdrList 69#u8 o.tos t1 t0 i1 i0 f1 f0 o.ttl o.protocol c0 c1 S D [])) ++
          (wire out.val).drop 20 := by
      rw [hr, List.map_append, List.map_drop]
    rw [← wr2] at enc
    have hdrlen : (Ipv4Encode.hdrList 69#u8 o.tos t1 t0 i1 i0 f1 f0 o.ttl o.protocol c0 c1 S D []).length
        = 20 := by simp [Ipv4Encode.hdrList, hS, hD]
    obtain ⟨valid, total, wc, sec, md⟩ := enc
    obtain ⟨dihl, dtl, dopt⟩ := meaning_fields md
    have b0 : byteAt (wire r.val) 0 = 69 := by
      rw [wr2]; simp [byteAt, Ipv4Encode.hdrList]; decide
    have ihl : v4Ihl (wire r.val) = 5 := by unfold v4Ihl; rw [b0]
    have blen : (wire r.val).length = out.length := by
      rw [wr2, List.length_append, List.length_map, hdrlen, plen]; omega
    refine ⟨h20, hmax, hoff, halign, hdf, hlen, by rw [wr2, List.drop_left' (by simp [hdrlen])], d,
      ⟨valid, total, wc, sec, md⟩, ?_, ?_, dtos, did.trans hi, drsv, ddf, dmf,
      dfo, dttl, dproto, ?_, ?_, ?_, dpay⟩
    · rw [dihl, ihl]; rfl
    · rw [dtl, BitVec.toNat_ofNat, ← total, blen]; omega
    · rw [dsrc, hsrc]
    · rw [ddst, hdst]
    · apply dopt
      unfold slice
      rw [v4HeaderLen, ihl]
      simp
  · apply WP.spec_mono (write_fragment_false out o mf off hok)
    intro r hr
    subst hr
    exact ⟨rfl, hok⟩

#print axioms ipv4_fragment_write

end Ipv4WriteFrag
