import FictionetProtoIp
import Ip.Spec.ExtWire
import Ip.Facts.WireSpec
import Ip.Facts.ProtoSpec
import Ipv6EncodeTail
import IcmpChecksum
import IcmpWrite
import IcmpMessage

/-! # Optional IP, ESP and RFC 4884 wire-extension codec theorems

Soundness of the translated `protocols/ip` checks and decoders on the four rules
of `IpExtWireSpec`:

* `esp_plaintext_valid_spec` (`EspPlaintextEncodes`, RFC 4303 sections 2.1,
  2.4-2.6): when an ESP packet carries an 8-octet header and sealed bytes at
  least as long as a valid ESP plaintext, `ipv6::esp_valid` accepts iff the SPI
  is outside the reserved `0..255` range (`256 ≤ be32 header8 0`).
* `icmp_extension_seal` (`IcmpExtensionEncodes`, RFC 4884 section 7): on the
  unchecksummed body of a well-formed extension structure (`ext.body`),
  `icmp::seal4` writes the RFC 4884 one's-complement checksum at offset 2,
  producing an encoding (`IcmpExtensionEncodes`) whose checksum verifies.
* `icmp4_extended_decode` (`Icmp4ExtendedEncodes`, RFC 4884 section 5):
  `icmp::read_v4` accepts every valid multi-part ICMPv4 error message,
  preserving its extensible error type and verified checksum.
* `icmp6_extended_decode` (`Icmp6ExtendedEncodes`, RFC 4884 section 5):
  `icmp::read_v6` accepts every valid multi-part ICMPv6 error message,
  preserving its extensible error type and verified pseudo-header checksum. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_ip FictionetSpec.Ip

set_option autoImplicit false

namespace IpExtCodec

/-- The octets of translated bytes, as the spec reads them. -/
local notation "wire" l => List.map (fun (x : U8) => UInt8.ofBitVec (UScalar.bv x)) l

/-! ## Byte-slice overwrite and checksum helpers -/

private theorem natBytes2_len (n : Nat) : (natBytes 2 n).length = 2 := by
  simp [natBytes]

private theorem overwrite_len (b v : Bytes) (off : Nat) (h : off + v.length ≤ b.length) :
    (overwrite b off v).length = b.length := by
  unfold overwrite
  have ht : (b.take off).length = off := by simp; omega
  have hd : (b.drop (off + v.length)).length = b.length - (off + v.length) := by simp
  simp only [List.length_append, ht, hd]
  omega

private theorem withChecksum_len (b : Bytes) (off : Nat) (h : off + 2 ≤ b.length) :
    (withChecksum b off).length = b.length := by
  unfold withChecksum
  dsimp only
  have hz : (overwrite b off [0, 0]).length = b.length :=
    overwrite_len b [0, 0] off (by simpa using h)
  rw [overwrite_len _ _ off (by rw [natBytes2_len, hz]; exact h), hz]

private theorem overwrite_overwrite_same (b v1 v2 : Bytes) (off : Nat)
    (hv : v1.length = v2.length) (h : off + v1.length ≤ b.length) :
    overwrite (overwrite b off v1) off v2 = overwrite b off v2 := by
  unfold overwrite
  have ht : (b.take off).length = off := by simp; omega
  have e1 : (b.take off ++ v1 ++ b.drop (off + v1.length)).take off = b.take off := by
    rw [List.append_assoc, List.take_append_of_le_length (by omega),
      List.take_of_length_le (by omega)]
  have e2 : (b.take off ++ v1 ++ b.drop (off + v1.length)).drop (off + v2.length) =
      b.drop (off + v1.length) := by
    rw [← hv, show off + v1.length = (b.take off ++ v1).length by simp [ht]]
    exact List.drop_left
  rw [e1, e2, hv]

private theorem withChecksum_of_overwrite_zero_eq {a b : Bytes} {off : Nat}
    (h : overwrite a off [0, 0] = overwrite b off [0, 0]) :
    withChecksum a off = withChecksum b off := by
  unfold withChecksum
  dsimp only
  rw [h]

private theorem withChecksum_idem (b : Bytes) (off : Nat) (h : off + 2 ≤ b.length) :
    withChecksum (withChecksum b off) off = withChecksum b off := by
  have hz_len : (overwrite b off [0, 0]).length = b.length :=
    overwrite_len b [0, 0] off (by simpa using h)
  apply withChecksum_of_overwrite_zero_eq
  unfold withChecksum
  dsimp only
  rw [overwrite_overwrite_same _ _ [0, 0] off (by rw [natBytes2_len]; rfl)
    (by rw [natBytes2_len, hz_len]; exact h)]
  exact overwrite_overwrite_same b [0, 0] [0, 0] off rfl (by simpa using h)

private theorem byteAt_overwrite_outside (b v : Bytes) (off i : Nat)
    (h : off + v.length ≤ b.length) (hi : i < off ∨ off + v.length ≤ i) :
    byteAt (overwrite b off v) i = byteAt b i := by
  unfold byteAt overwrite
  have ht : (b.take off).length = off := by simp; omega
  rcases hi with hlt | hge
  · rw [List.append_assoc, List.getElem?_append_left (by rw [ht]; exact hlt),
      List.getElem?_take_of_lt hlt]
  · rw [List.getElem?_append_right (by simp [ht]; omega), List.getElem?_drop]
    have hidx : off + v.length + (i - (off + v.length)) = i := by omega
    have hlen : ((b.take off ++ v).length) = off + v.length := by simp [ht]
    rw [hlen, hidx]

private theorem byteAt_withChecksum_outside (b : Bytes) (off i : Nat)
    (h : off + 2 ≤ b.length) (hi : i < off ∨ off + 2 ≤ i) :
    byteAt (withChecksum b off) i = byteAt b i := by
  unfold withChecksum
  dsimp only
  have hz_len : (overwrite b off [0, 0]).length = b.length :=
    overwrite_len b [0, 0] off (by simpa using h)
  rw [byteAt_overwrite_outside _ _ off i (by rw [natBytes2_len, hz_len]; exact h)
    (by rw [natBytes2_len]; exact hi)]
  exact byteAt_overwrite_outside b [0, 0] off i (by simpa using h) (by simpa using hi)

private theorem byteAt_append_left (p q : Bytes) (i : Nat) (h : i < p.length) :
    byteAt (p ++ q) i = byteAt p i := by
  unfold byteAt
  rw [List.getElem?_append_left h]

private theorem byteAt_append_right (p q : Bytes) (i : Nat) (h : p.length ≤ i) :
    byteAt (p ++ q) i = byteAt q (i - p.length) := by
  unfold byteAt
  rw [List.getElem?_append_right h]

private theorem be32_append_left (p q : Bytes) (h4 : 4 ≤ p.length) :
    be32 (p ++ q) 0 = be32 p 0 := by
  unfold be32 beNat
  simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append,
    List.foldl_cons, List.foldl_nil, Nat.zero_add]
  rw [byteAt_append_left p q 0 (by omega),
    byteAt_append_left p q 1 (by omega),
    byteAt_append_left p q 2 (by omega),
    byteAt_append_left p q 3 (by omega)]

private theorem uint8_eq_of_byteAt_eq {a b : Bytes} {i : Nat}
    (ha : i < a.length) (hb : i < b.length) (h : byteAt a i = byteAt b i) :
    a[i]? = b[i]? := by
  unfold byteAt at h
  rw [List.getElem?_eq_getElem ha, List.getElem?_eq_getElem hb] at h ⊢
  simp only [Option.map_some, Option.getD_some] at h
  exact congrArg some (UInt8.toNat.inj h)

private theorem overwrite2_zero_at (c : Bytes) (h4 : 4 ≤ c.length) :
    (overwrite c 2 [0, 0])[2]? = some 0 ∧ (overwrite c 2 [0, 0])[3]? = some 0 := by
  unfold overwrite
  have ht : (c.take 2).length = 2 := by simp; omega
  rw [List.append_assoc]
  refine ⟨?_, ?_⟩
  · rw [List.getElem?_append_right (by rw [ht])]
    simp [ht]
  · rw [List.getElem?_append_right (by rw [ht]; omega)]
    simp [ht]

private theorem overwrite2_eq_of_outside {a b : Bytes} (hlen : a.length = b.length)
    (h4 : 4 ≤ a.length) (hout : ∀ i, i ≠ 2 → i ≠ 3 → byteAt a i = byteAt b i) :
    overwrite a 2 [0, 0] = overwrite b 2 [0, 0] := by
  have hla : (overwrite a 2 [0, 0]).length = a.length :=
    overwrite_len a [0, 0] 2 (by simpa using h4)
  have hlb : (overwrite b 2 [0, 0]).length = b.length :=
    overwrite_len b [0, 0] 2 (by simpa [← hlen] using h4)
  have hza := overwrite2_zero_at a h4
  have hzb := overwrite2_zero_at b (hlen ▸ h4)
  apply List.ext_getElem?
  intro i
  by_cases hi : i < a.length
  · have hbi : i < b.length := hlen ▸ hi
    by_cases h23 : i = 2 ∨ i = 3
    · rcases h23 with rfl | rfl
      · exact hza.1.trans hzb.1.symm
      · exact hza.2.trans hzb.2.symm
    · have hne2 : i ≠ 2 := fun e => h23 (Or.inl e)
      have hne3 : i ≠ 3 := fun e => h23 (Or.inr e)
      have h_out : i < 2 ∨ 2 + ([0, 0] : Bytes).length ≤ i := by
        simp only [List.length_cons, List.length_nil]; omega
      apply uint8_eq_of_byteAt_eq (hla ▸ hi) (hlb ▸ hbi)
      rw [byteAt_overwrite_outside a [0, 0] 2 i (by simpa using h4) h_out,
        byteAt_overwrite_outside b [0, 0] 2 i (by simpa [← hlen] using h4) h_out]
      exact hout i hne2 hne3
  · rw [List.getElem?_eq_none (by rw [hla]; omega),
      List.getElem?_eq_none (by rw [hlb, ← hlen]; omega)]

/-! ## 1. ESP plaintext length and SPI validation (`EspPlaintextEncodes`) -/

/-- RFC 4303 sections 2.1 and 2.4-2.6: for an ESP packet carrying an 8-octet
header (`header8`) followed by `sealed` octets at least as long as an
`EspPlaintextEncodes` plaintext (`plain`), `ipv6::esp_valid` accepts iff the
SPI is at least 256 (outside the reserved `0..255` range). -/
theorem esp_plaintext_valid_spec (p : Slice U8) (at' : Usize) (h : at'.val ≤ p.length)
    (ipv6Flag defaultPadding : Bool) (ivLength blockSize : Nat)
    (pt : EspPlaintext) (plain header8 sealed : Bytes)
    (hplain : EspPlaintextEncodes ipv6Flag ivLength blockSize defaultPadding pt plain)
    (hhdr : header8.length = 8)
    (hsealed : plain.length ≤ sealed.length)
    (hwire : (wire p.val).drop at'.val = header8 ++ sealed) :
    ipv6.esp_valid p at' ⦃ b => b = true ↔ 256 ≤ be32 header8 0 ⦄ := by
  have hplain_len : 2 ≤ plain.length := by
    have hb := hplain.2.2.2.2.2.2.2
    rw [hb]
    simp
    omega
  have h10 : 10 ≤ (header8 ++ sealed).length := by
    rw [List.length_append, hhdr]
    omega
  apply WP.spec_mono (Ipv6EncodeTail.esp_core p at' h)
  intro b hb
  rw [hwire, be32_append_left header8 sealed (by omega)] at hb
  exact ⟨fun ht => (hb.mp ht).2, fun hspi => hb.mpr ⟨h10, hspi⟩⟩

#print axioms esp_plaintext_valid_spec

/-! ## 2. Sealing an RFC 4884 extension structure (`IcmpExtensionEncodes`) -/

/-- RFC 4884 section 7: `icmp::seal4` on the unchecksummed body (`ext.body`) of
an `IcmpExtension` with at least one word-aligned, length-bounded object writes
the one's-complement checksum at offset 2, producing an `IcmpExtensionEncodes`
byte sequence whose checksum verifies. -/
theorem icmp_extension_seal (ext : IcmpExtension) (m : Slice U8)
    (hne : ext.objects ≠ [])
    (hobjs : ∀ o ∈ ext.objects, o.payload.length % 4 = 0 ∧ 4 + o.payload.length ≤ 65535)
    (hbody : (wire m.val) = ext.body) :
    icmp.seal4 m ⦃ r =>
      r.1 = true ∧ r.2.length = m.length ∧
      IcmpExtensionEncodes ext (wire r.2.val) ∧
      ChecksumVerifies (wire r.2.val) ⦄ := by
  have hbody4 : 4 ≤ ext.body.length := by
    unfold IcmpExtension.body
    simp
  have hm_len : (wire m.val).length = m.length := by simp [Slice.length]
  have h4 : 4 ≤ m.length := by rw [hbody] at hm_len; omega
  apply WP.spec_mono (IcmpChecksum.icmp4_seal m)
  intro r hr
  obtain ⟨hrlen, -, hrok⟩ := hr
  obtain ⟨htrue, hwc_self, hout⟩ := hrok h4
  have hr_wire_len : (wire r.2.val).length = (wire m.val).length := by
    simp [Slice.length, hrlen]
  have hov : overwrite (wire r.2.val) 2 [0, 0] = overwrite (wire m.val) 2 [0, 0] :=
    overwrite2_eq_of_outside hr_wire_len (by rw [hr_wire_len, hbody]; exact hbody4) hout
  have hwc_body : (wire r.2.val) = withChecksum ext.body 2 := by
    rw [← hbody]
    conv_lhs => rw [hwc_self]
    unfold withChecksum
    dsimp only
    rw [hov]
  have hcv : ChecksumVerifies (wire r.2.val) :=
    IcmpWrite.checksum_verifies_of_withChecksum (wire r.2.val) 2 rfl
      (by rw [hr_wire_len, hbody]; omega) hwc_self
  exact ⟨htrue, hrlen, ⟨hne, hobjs, Or.inl hwc_body⟩, hcv⟩

#print axioms icmp_extension_seal

/-! ## 3. Receiving RFC 4884 multi-part ICMPv4 errors (`Icmp4ExtendedEncodes`) -/

/-- RFC 4884 section 5 (backwards compatibility): `icmp::read_v4` accepts every
valid multi-part ICMPv4 error message (`Icmp4ExtendedEncodes`), preserving its
extensible error type (`icmp4Extensible`) and verified whole-message checksum. -/
theorem icmp4_extended_decode (bytes : Slice U8) (x : Icmp4Message)
    (ext : IcmpExtension) (ipHeaderLen : Nat)
    (hext : Icmp4ExtendedEncodes x ext (wire bytes.val) ipHeaderLen) :
    icmp.read_v4 bytes ⦃ r =>
      ∃ h, r = .Ok h ∧
        h.checksum.val = be16 (wire bytes.val) 2 ∧
        icmp4Extensible (icmpType (wire bytes.val)) = true ∧
        ChecksumVerifies (wire bytes.val) ⦄ := by
  obtain ⟨_, base, e, hbase, hext_t, _, _, hm_eq, _⟩ := hext
  set padded := icmpPaddedOriginal false (base.drop 8)
  set raw := overwrite (base.take 8) 5 [UInt8.ofNat (padded.length / 4)] ++ padded ++ e
  have ht_cases : icmpType base = 3 ∨ icmpType base = 11 ∨ icmpType base = 12 := by
    unfold icmp4Extensible at hext_t
    simpa [decide_eq_true_eq] using hext_t
  have hmin_base : icmp4MinLength (icmpType base) = 8 := by
    unfold icmp4MinLength
    rcases ht_cases with ht | ht | ht <;> simp [ht]
  have hbase8 : 8 ≤ base.length := by
    have hnot_trunc := hbase.1 .truncated
    unfold Icmp4HasError at hnot_trunc
    omega
  have htake8 : (base.take 8).length = 8 := by simp; omega
  have hov8 : (overwrite (base.take 8) 5 [UInt8.ofNat (padded.length / 4)]).length = 8 :=
    (overwrite_len (base.take 8) [UInt8.ofNat (padded.length / 4)] 5 (by simp [htake8])).trans htake8
  have hraw8 : 8 ≤ raw.length := by
    simp only [raw, List.length_append, hov8]
    omega
  have hm8 : 8 ≤ (wire bytes.val).length := by
    rw [hm_eq, withChecksum_len raw 2 (by omega)]
    exact hraw8
  have hb0_raw : byteAt raw 0 = byteAt base 0 := by
    simp only [raw, List.append_assoc]
    rw [byteAt_append_left _ (padded ++ e) 0 (by rw [hov8]; omega),
      byteAt_overwrite_outside (base.take 8) [UInt8.ofNat (padded.length / 4)] 5 0
        (by simp [htake8]) (Or.inl (by omega))]
    unfold byteAt
    rw [List.getElem?_take_of_lt (by omega)]
  have hb1_raw : byteAt raw 1 = byteAt base 1 := by
    simp only [raw, List.append_assoc]
    rw [byteAt_append_left _ (padded ++ e) 1 (by rw [hov8]; omega),
      byteAt_overwrite_outside (base.take 8) [UInt8.ofNat (padded.length / 4)] 5 1
        (by simp [htake8]) (Or.inl (by omega))]
    unfold byteAt
    rw [List.getElem?_take_of_lt (by omega)]
  have htype_eq : icmpType (wire bytes.val) = icmpType base := by
    unfold icmpType
    rw [hm_eq, byteAt_withChecksum_outside raw 2 0 (by omega) (Or.inl (by omega)), hb0_raw]
  have hcode_eq : icmpCode (wire bytes.val) = icmpCode base := by
    unfold icmpCode
    rw [hm_eq, byteAt_withChecksum_outside raw 2 1 (by omega) (Or.inl (by omega)), hb1_raw]
  have hwc_self : (wire bytes.val) = withChecksum (wire bytes.val) 2 := by
    rw [hm_eq]
    exact (withChecksum_idem raw 2 (by omega)).symm
  have hcv : ChecksumVerifies (wire bytes.val) :=
    IcmpWrite.checksum_verifies_of_withChecksum (wire bytes.val) 2 rfl (by omega) hwc_self
  apply WP.spec_mono (IcmpMessage.icmp4_message_decode bytes)
  intro r hr
  cases r with
  | Ok h =>
    exact ⟨h, rfl, hr.2.2.1, htype_eq ▸ hext_t, hcv⟩
  | Err err =>
    exfalso
    cases err with
    | Cut =>
      have htr : Icmp4HasError (wire bytes.val) .truncated := hr.2.2
      unfold Icmp4HasError at htr
      rw [htype_eq, hmin_base] at htr
      omega
    | Code =>
      have hcd : Icmp4HasError (wire bytes.val) .undefinedCode := hr.2.2
      unfold Icmp4HasError at hcd
      rw [htype_eq, hcode_eq] at hcd
      exact hbase.1 .undefinedCode ⟨by omega, hcd.2.1, hcd.2.2⟩
    | Checksum =>
      have hcs : Icmp4HasError (wire bytes.val) .badChecksum := hr.2.2
      exact hcs.2 hcv
    | _ => exact hr.2.2

#print axioms icmp4_extended_decode

/-! ## 4. Receiving RFC 4884 multi-part ICMPv6 errors (`Icmp6ExtendedEncodes`) -/

/-- RFC 4884 section 5 (backwards compatibility): `icmp::read_v6` accepts every
valid multi-part ICMPv6 error message (`Icmp6ExtendedEncodes`), preserving its
extensible error type (`icmp6Extensible`) and verified pseudo-header checksum. -/
theorem icmp6_extended_decode (source destination : U128) (bytes : Slice U8)
    (x : Icmp6Message) (ext : IcmpExtension) (ipHeaderLen : Nat)
    (hext : Icmp6ExtendedEncodes source.bv destination.bv x ext (wire bytes.val) ipHeaderLen) :
    icmp.read_v6 source destination bytes ⦃ r =>
      ∃ h, r = .Ok h ∧
        h.checksum.val = be16 (wire bytes.val) 2 ∧
        icmp6Extensible (icmpType (wire bytes.val)) = true ∧
        Icmp6ChecksumVerifies source.bv destination.bv (wire bytes.val) ⦄ := by
  obtain ⟨_, base, e, hbase, hext_t, _, _, hps_eq, _⟩ := hext
  set padded := icmpPaddedOriginal true (base.drop 8)
  set body := overwrite (base.take 8) 4 [UInt8.ofNat (padded.length / 8)] ++ padded ++ e
  set P := pseudoHeader6 source.bv destination.bv body.length nhIcmpv6
  have hP_len : P.length = 40 := by
    simp [P, pseudoHeader6, natBytes]
  have ht_cases : icmpType base = 1 ∨ icmpType base = 3 := by
    unfold icmp6Extensible at hext_t
    simpa [decide_eq_true_eq] using hext_t
  have hknown_base : icmp6IsKnown (icmpType base) = true := by
    unfold icmp6IsKnown
    rcases ht_cases with ht | ht <;> simp [ht]
  have hbase8 : 8 ≤ base.length := by
    have hnot_trunc := hbase.1 .truncated
    unfold Icmp6HasError at hnot_trunc
    rw [hknown_base] at hnot_trunc
    simp at hnot_trunc
    exact hnot_trunc
  have htake8 : (base.take 8).length = 8 := by simp; omega
  have hov8 : (overwrite (base.take 8) 4 [UInt8.ofNat (padded.length / 8)]).length = 8 :=
    (overwrite_len (base.take 8) [UInt8.ofNat (padded.length / 8)] 4 (by simp [htake8])).trans htake8
  have hbody8 : 8 ≤ body.length := by
    simp only [body, List.length_append, hov8]
    omega
  have hPbody_len : 48 ≤ (P ++ body).length := by
    rw [List.length_append, hP_len]
    omega
  have hm_len_eq : (wire bytes.val).length = body.length := by
    have hlen := congrArg List.length hps_eq
    rw [withChecksum_len (P ++ body) 42 (by omega), List.length_append, List.length_append] at hlen
    omega
  have hm8 : 8 ≤ (wire bytes.val).length := hm_len_eq ▸ hbody8
  have hb0_body : byteAt body 0 = byteAt base 0 := by
    simp only [body, List.append_assoc]
    rw [byteAt_append_left _ (padded ++ e) 0 (by rw [hov8]; omega),
      byteAt_overwrite_outside (base.take 8) [UInt8.ofNat (padded.length / 8)] 4 0
        (by simp [htake8]) (Or.inl (by omega))]
    unfold byteAt
    rw [List.getElem?_take_of_lt (by omega)]
  have htype_eq : icmpType (wire bytes.val) = icmpType base := by
    unfold icmpType
    have h40 := congrArg (fun l => byteAt l 40) hps_eq
    rw [byteAt_append_right P (wire bytes.val) 40 (by rw [hP_len]),
      byteAt_withChecksum_outside (P ++ body) 42 40 (by omega) (Or.inl (by omega)),
      byteAt_append_right P body 40 (by rw [hP_len])] at h40
    simp only [hP_len, Nat.sub_self] at h40
    exact h40.trans hb0_body
  have hwc42 : P ++ (wire bytes.val) = withChecksum (P ++ (wire bytes.val)) 42 := by
    rw [hps_eq]
    exact (withChecksum_idem (P ++ body) 42 (by omega)).symm
  have hcv6 : Icmp6ChecksumVerifies source.bv destination.bv (wire bytes.val) := by
    unfold Icmp6ChecksumVerifies
    rw [hm_len_eq]
    exact IcmpWrite.checksum_verifies_of_withChecksum (P ++ (wire bytes.val)) 42 rfl
      (by rw [List.length_append, hP_len]; omega) hwc42
  apply WP.spec_mono (IcmpMessage.icmp6_message_decode source destination bytes)
  intro r hr
  cases r with
  | Ok h =>
    exact ⟨h, rfl, hr.2.2.1, htype_eq ▸ hext_t, hcv6⟩
  | Err err =>
    exfalso
    cases err with
    | Cut =>
      have htr : Icmp6HasError source.bv destination.bv (wire bytes.val) .truncated := hr.2.2
      unfold Icmp6HasError at htr
      rw [htype_eq, hknown_base] at htr
      simp only [↓reduceIte] at htr
      omega
    | Code =>
      have hcd : Icmp6HasError source.bv destination.bv (wire bytes.val) .undefinedCode := hr.2.2
      unfold Icmp6HasError at hcd
      rw [htype_eq] at hcd
      rcases ht_cases with ht | ht <;> rw [ht] at hcd <;> omega
    | Checksum =>
      have hcs : Icmp6HasError source.bv destination.bv (wire bytes.val) .badChecksum := hr.2.2
      exact hcs.2 hcv6
    | _ => exact hr.2.2

#print axioms icmp6_extended_decode

end IpExtCodec
