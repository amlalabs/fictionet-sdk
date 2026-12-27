import FictionetProtoTlsPz
import PzBe
import TlsProofs.Lemmas.Record

/-! # The TLS 1.3 protected record

`crates/protocols/tls/src/tls.rs` reads a `Ciphertext13` (RFC 8446 section 5.2)
whole from the front of its bytes: the five-octet record header, a
`fictionet-pz` struct read with `Reader::read`, then its rules in field
order (the opaque type is 23, the legacy version 0x0303, the length at most
16640 = 2^14 + 256), then the encrypted record as the span of the octets the length
counts. `ciphertext13_reads` says what that read gives on every input. -/

open Aeneas Aeneas.Std Result fictionet_proto_tls

set_option linter.unusedSimpArgs false

namespace TlsCiphertext13

/-- The big-endian 16-bit field at octet `k`. -/
def field16 (l : List U8) (k : Nat) : Std.U16 :=
  core.num.U16.from_be_bytes (Std.Array.make 2#usize [l[k]!, l[k + 1]!])

theorem field16_val (l : List U8) (k : Nat) :
    (field16 l k).val = l[k]!.val * 256 + l[k + 1]!.val :=
  Pz.be16_val _ _

theorem usize_saturating_sub_val (a b : Usize) :
    (core.num.Usize.saturating_sub a b).val = a.val - b.val := by
  simp only [core.num.Usize.saturating_sub, UScalar.saturating_sub]
  have h := a.hBounds
  simp only [UScalar.val, BitVec.toNat_ofNat] at h ⊢
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

/-- `Reader::left` returns the saturating difference `end - at`. -/
theorem left_eq (r : tls.wire.Reader) :
    tls.wire.Reader.left r = ok (core.num.Usize.saturating_sub r.end r.at) := by
  unfold tls.wire.Reader.left
  rfl

/-- `Reader::span`: `Cut` when fewer than `n` octets are left, the reader
unchanged; else the span of the next `n`, the reader past them. -/
theorem span_spec (r : tls.wire.Reader) (n : Usize) (h : r.at.val ≤ r.end.val) :
    tls.wire.Reader.span r n ⦃ out r' =>
      if r.end.val - r.at.val < n.val then out = .Err .Cut ∧ r' = r
      else out = .Ok { start := r.at, «end» := r'.at } ∧ r'.at.val = r.at.val + n.val ∧
        r'.bytes = r.bytes ∧ r'.end = r.end ⦄ := by
  unfold tls.wire.Reader.span
  rw [left_eq]
  simp only [bind_ok]
  have hs := usize_saturating_sub_val r.end r.at
  by_cases hn : r.end.val - r.at.val < n.val
  · have : n > core.num.Usize.saturating_sub r.end r.at := by scalar_tac
    simp only [this, ↓reduceIte, WP.spec_ok, WP.uncurry', hn, and_self]
  · have : ¬ n > core.num.Usize.saturating_sub r.end r.at := by scalar_tac
    simp only [this, ↓reduceIte, hn]
    step as ⟨i, hi⟩
    simp [hi]

#print axioms span_spec

/-- `Reader::read` of a `fictionet-pz` struct of `N` octets. -/
theorem read_spec {T : Type} (inst : fictionet_pz.FromBytes T) (N : Usize)
    (ofB : Std.Array U8 N → T) (hsize : inst.SIZE = ok N)
    (hpre : ∀ s, inst.read_from_prefix s = ok (Pz.readOf N ofB s))
    (r : tls.wire.Reader) (h1 : r.at.val ≤ r.end.val) (h2 : r.end.val ≤ r.bytes.val.length) :
    tls.wire.Reader.read inst r ⦃ out r' =>
      if r.end.val - r.at.val < N.val then out = .Err .Cut ∧ r' = r
      else (∃ a : Std.Array U8 N, a.val = (r.bytes.val.drop r.at.val).take N.val ∧ out = .Ok (ofB a)) ∧
        r'.bytes = r.bytes ∧ r'.end = r.end ∧ r'.at.val = r.at.val + N.val ⦄ := by
  unfold tls.wire.Reader.read
  rw [hsize]
  simp only [bind_ok]
  step with span_spec r N h1 as ⟨out, r1, h⟩
  split_ifs at h with hc
  · obtain ⟨rfl, rfl⟩ := h
    simp [hc, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame, core.convert.FromSame.from]
  · obtain ⟨rfl, ha, hb, he⟩ := h
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    have hsl : r.at.val ≤ r1.at.val ∧ r1.at.val ≤ r1.bytes.length := by
      refine ⟨by omega, ?_⟩
      rw [hb]; simp only [Slice.length]; omega
    step as ⟨s, hs, hsl'⟩
    rw [hpre]
    simp only [bind_ok]
    unfold Pz.readOf
    have hlen : ¬ s.length < N.val := by rw [hsl']; omega
    simp only [hlen, ↓reduceDIte]
    refine (WP.spec_ok _).mpr ?_
    simp only [WP.uncurry'_pair, hc, ↓reduceIte]
    refine ⟨⟨_, ?_, rfl⟩, hb, he, ha⟩
    rw [Pz.headOf_val, hs, hb]
    simp only [List.slice]
    have hsub : r1.at.val - r.at.val = N.val := by omega
    rw [hsub]
    simp

/-- `Reader::read` of the record header at the start of `b`: `Cut` below
five octets, else the header the first five give, the reader past them. -/
theorem read_header (b : Slice U8) :
    tls.wire.Reader.read tls.RecordHeader.Insts.Fictionet_pzFromBytes
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out r =>
      if b.length < 5 then out = .Err .Cut
      else out = .Ok { content_type := b.val[0]!,
                       legacy_version := Std.Array.make 2#usize [b.val[1]!, b.val[2]!],
                       length := Std.Array.make 2#usize [b.val[3]!, b.val[4]!] } ∧
        r.bytes = b ∧ r.at.val = 5 ∧ r.end = Slice.len b ⦄ := by
  have hlen : (Slice.len b).val = b.length := by simp [Slice.len, Slice.length]
  refine WP.spec_mono
    (read_spec tls.RecordHeader.Insts.Fictionet_pzFromBytes 5#usize tls.RecordHeader.ofBytes
      (by simp [tls.RecordHeader.Insts.Fictionet_pzFromBytes.SIZE])
      tls.RecordHeader.read_from_prefix_eq
      { bytes := b, «at» := 0#usize, «end» := Slice.len b }
      (by simp) (by simp [Slice.len, Slice.length])) ?_
  rintro ⟨out, r⟩ h
  simp only [WP.uncurry'_pair] at h ⊢
  have hsub : (Slice.len b).val - (0#usize).val = b.length := by rw [hlen]; simp
  rw [hsub] at h
  have h5v : (5#usize).val = 5 := rfl
  rw [h5v] at h
  split_ifs at h ⊢ with h5
  · exact h.1
  · obtain ⟨⟨a, ha, rfl⟩, hb, he, hat⟩ := h
    have hget : ∀ k, k < 5 → a.val[k]! = b.val[k]! := by
      intro k hk
      rw [ha]
      simp [List.getElem!_eq_getElem?_getD, hk]
    refine ⟨?_, hb, by simpa using hat, he⟩
    simp only [tls.RecordHeader.ofBytes, hget 0 (by decide), hget 1 (by decide),
      hget 2 (by decide), hget 3 (by decide), hget 4 (by decide)]


#print axioms read_header

/-- What reading a TLS 1.3 protected record from the start of `b` gives,
on every input: fewer than five octets refuse `Cut`; an opaque type other
than 23 refuses `Value`; a legacy version other than 0x0303, `Version`; a
length over 16640, `Length`; fewer octets than the length counts after the
header, `Cut`; else the record, its encrypted record the span from octet 5
to where the length ends, and the reader past it. -/
theorem ciphertext13_reads (b : Slice U8) :
    tls.Ciphertext13.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out r =>
      if b.length < 5 then out = .Err .Cut
      else if b.val[0]! ≠ 23#u8 then out = .Err .Value
      else if field16 b.val 1 ≠ 771#u16 then out = .Err .Version
      else if 16640 < (field16 b.val 3).val then out = .Err .Length
      else if b.length < 5 + (field16 b.val 3).val then out = .Err .Cut
      else ∃ v, out = .Ok v ∧ v.opaque_type = b.val[0]! ∧ v.legacy_version = field16 b.val 1 ∧
        v.encrypted_record.start.val = 5 ∧ v.encrypted_record.end = r.at ∧
        r.at.val = 5 + (field16 b.val 3).val ⦄ := by
  unfold tls.Ciphertext13.Insts.Fictionet_proto_tlsTlsWireWire.read_from
  step with read_header as ⟨out, r, h⟩
  by_cases h5 : b.length < 5
  · simp only [h5, ↓reduceIte] at h
    subst h
    simp [h5, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  · simp only [h5, ↓reduceIte] at h
    obtain ⟨rfl, hrb, hra, hre⟩ := h
    have e1 : core.num.U16.from_be_bytes (Std.Array.make 2#usize [b.val[1]!, b.val[2]!] (by simp)) =
        field16 b.val 1 := rfl
    have e3 : core.num.U16.from_be_bytes (Std.Array.make 2#usize [b.val[3]!, b.val[4]!] (by simp)) =
        field16 b.val 3 := rfl
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, lift, Pz.u16_get, e1, e3]
    unfold tls.Ciphertext13.check
    by_cases hv : b.val[0]! = 23#u8
    swap
    · have hb : (b.val[0]! != 23#u8) = true := bne_iff_ne.mpr hv
      simp only [hb, ↓reduceIte, bind_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame, core.convert.FromSame.from, bind_tc_ok]
      simp only [WP.spec_ok, WP.uncurry', h5, hv, ne_eq, not_false_eq_true, ↓reduceIte]
    have hb : (b.val[0]! != 23#u8) = false := by simp [hv]
    simp only [hb, Bool.false_eq_true, ↓reduceIte]
    by_cases hw : field16 b.val 1 = 771#u16
    swap
    · have hwb : (field16 b.val 1 != 771#u16) = true := bne_iff_ne.mpr hw
      simp only [hwb, ↓reduceIte, bind_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame, core.convert.FromSame.from, bind_tc_ok]
      simp only [WP.spec_ok, WP.uncurry', h5, hv, hw, ne_eq, not_true_eq_false, eq_self_iff_true,
        not_false_eq_true, ↓reduceIte]
    have hwb : (field16 b.val 1 != 771#u16) = false := by simp [hw]
    simp only [hwb, Bool.false_eq_true, ↓reduceIte]
    have hlv := core.convert.num.FromUsizeU16.from_val_eq (field16 b.val 3)
    by_cases hhi : 16640 < (field16 b.val 3).val
    · have hh : core.convert.num.FromUsizeU16.from (field16 b.val 3) > 16640#usize := by
        scalar_tac
      simp only [hh, ↓reduceIte, bind_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame, core.convert.FromSame.from, bind_tc_ok]
      simp only [WP.spec_ok, WP.uncurry', h5, hv, hw, hhi, ne_eq, not_true_eq_false,
        eq_self_iff_true, ↓reduceIte]
    have hh : ¬ core.convert.num.FromUsizeU16.from (field16 b.val 3) > 16640#usize := by
      scalar_tac
    have hn : ¬ 16640 < (field16 b.val 3).val := hhi
    simp only [hh, ↓reduceIte, bind_ok]
    have hle : r.at.val ≤ r.end.val := by
      have h5' : 5 ≤ b.val.length := by simp [Slice.length] at h5; omega
      rw [hra, hre]; simp [Slice.len]; omega
    step with span_spec r _ hle as ⟨out2, r2, h2⟩
    have hleft : r.end.val - r.at.val = b.length - 5 := by
      rw [hra, hre]; simp [Slice.len, Slice.length]
    rw [hleft, hlv] at h2
    by_cases hc : b.length < 5 + (field16 b.val 3).val
    · have hc' : b.length - 5 < (field16 b.val 3).val := by omega
      simp only [hc', ↓reduceIte] at h2
      obtain ⟨rfl, rfl⟩ := h2
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame, core.convert.FromSame.from, bind_tc_ok]
      simp only [WP.spec_ok, WP.uncurry', h5, hv, hw, hn, hc, ne_eq, not_true_eq_false,
        eq_self_iff_true, ↓reduceIte]
    · have hc' : ¬ b.length - 5 < (field16 b.val 3).val := by omega
      simp only [hc', ↓reduceIte] at h2
      obtain ⟨rfl, hat, -, -⟩ := h2
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      simp only [WP.spec_ok, WP.uncurry', h5, hv, hw, hn, hc, ne_eq, not_true_eq_false,
        eq_self_iff_true, ↓reduceIte]
      exact ⟨_, rfl, rfl, rfl, hra, rfl, by omega⟩

#print axioms ciphertext13_reads


/-! ## Against RFC 8446 section 5.2 (`TlsProtoSpec`) -/

open TlsRecord

/-- The spec's record for one `read_from` gives on `b`: the opaque type,
the legacy version, and the octets of `b` the encrypted record's span
covers. -/
def ctSpec (b : Slice U8) (v : tls.Ciphertext13) : Tls.TLSCiphertext :=
  { opaqueType := oct v.opaque_type, legacyRecordVersion := ⟨v.legacy_version.bv⟩,
    encryptedRecord := octs ((b.val.drop v.encrypted_record.start.val).take
      (v.encrypted_record.end.val - v.encrypted_record.start.val)) }

/-- Five header octets and the octets the length counts are a record's
encoding. -/
theorem enc_front (a0 a1 a2 a3 a4 : U8) (tl : List U8) (hL : a3.val * 256 + a4.val ≤ tl.length) :
    Tls.tlsCiphertextG.enc
        { opaqueType := oct a0,
          legacyRecordVersion := ⟨(core.num.U16.from_be_bytes (Std.Array.make 2#usize [a1, a2])).bv⟩,
          encryptedRecord := octs (tl.take (a3.val * 256 + a4.val)) } =
      octs ((a0 :: a1 :: a2 :: a3 :: a4 :: tl).take (5 + (a3.val * 256 + a4.val))) := by
  have hf : (List.take (a3.val * 256 + a4.val) tl).length = a3.val * 256 + a4.val := by
    simp; omega
  simp only [Tls.tlsCiphertextG, u16_ver, octs_length, hf, be2, Tls.u8]
  rw [Nat.add_comm 5]
  simp [octs, List.take_succ_cons]

/-- Decode (RFC 8446 section 5.2): a protected record `read_from` gives is,
at the front of the octets, a valid `tlsCiphertextG` encoding, and the
reader is past it; its opaque type is application_data, its legacy version
0x0303, and its encrypted record at most 2^14 + 256 octets, so it has none
of the faults `Tls.ProtectedRecordFault` states on these fields
(`outerType`, `version`, `overflow`). -/
theorem ct_sound (b : Slice U8) :
    tls.Ciphertext13.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out r =>
      ∀ v, out = .Ok v →
        Tls.tlsCiphertextG.Parses (octs (b.val.take r.at.val)) (ctSpec b v) ∧
        (ctSpec b v).opaqueType = Tls.ContentType.applicationData ∧
        (ctSpec b v).legacyRecordVersion = Tls.Version.tls12 ∧
        (ctSpec b v).encryptedRecord.length ≤ 2 ^ 14 + 256 ⦄ := by
  refine WP.spec_mono (ciphertext13_reads b) ?_
  rintro ⟨out, r⟩ h
  simp only [WP.uncurry'_pair] at h ⊢
  intro v hv
  subst hv
  split_ifs at h with h5 hv0 hw hl hc
  obtain ⟨v', e, hot, hlv, hst, hen, hat⟩ := h
  cases e
  have hv0' : b.val[0]! = 23#u8 := Classical.not_not.mp hv0
  have hw' : field16 b.val 1 = 771#u16 := Classical.not_not.mp hw
  have hlen : 5 ≤ b.val.length := by simp [Slice.length] at h5; omega
  obtain ⟨a0, a1, a2, a3, a4, tl, hs⟩ := split5 _ hlen
  have hfl : (field16 b.val 3).val = a3.val * 256 + a4.val := by rw [field16_val, hs]; rfl
  have hbl : b.length = tl.length + 5 := by simp [Slice.length, hs]
  have hspec : ctSpec b v =
      { opaqueType := oct a0,
        legacyRecordVersion := ⟨(core.num.U16.from_be_bytes (Std.Array.make 2#usize [a1, a2])).bv⟩,
        encryptedRecord := octs (tl.take (a3.val * 256 + a4.val)) } := by
    simp only [ctSpec, hot, hlv, hst, hen, hat, hfl]
    simp [field16, hs]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hspec, hat, hfl, hs]
    refine ⟨?_, enc_front a0 a1 a2 a3 a4 tl (by omega)⟩
    show (octs (tl.take (a3.val * 256 + a4.val))).length < 2 ^ 16
    simp only [octs_length, List.length_take]; omega
  · simp only [ctSpec, hot, hv0']; rfl
  · simp only [ctSpec, hlv, hw']; rfl
  · rw [hspec]
    show (octs (tl.take (a3.val * 256 + a4.val))).length ≤ 2 ^ 14 + 256
    simp only [octs_length, List.length_take]; omega

theorem ct_ext {x y : Tls.TLSCiphertext} (h1 : x.opaqueType = y.opaqueType)
    (h2 : x.legacyRecordVersion = y.legacyRecordVersion)
    (h3 : x.encryptedRecord = y.encryptedRecord) : x = y := by
  cases x; cases y; simp_all

/-- What the octets of a `tlsCiphertextG` encoding give the reader: the
encoding has the plaintext record's shape (`TlsRecord.plain_enc`). -/
theorem ct_enc (c : Tls.TLSCiphertext) (hsyn : c.encryptedRecord.length < 2 ^ 16) (b : Slice U8)
    (tail : List U8) (hb : octs b.val = Tls.tlsCiphertextG.enc c ++ octs tail) :
    oct b.val[0]! = c.opaqueType ∧ (field16 b.val 3).val = c.encryptedRecord.length ∧
      b.length = 5 + c.encryptedRecord.length + tail.length ∧
      (⟨(field16 b.val 1).bv⟩ : UInt16) = c.legacyRecordVersion ∧
      octs ((b.val.drop 5).take (field16 b.val 3).val) = c.encryptedRecord := by
  obtain ⟨hct, hls, hsl, hrec, -⟩ := plain_enc
    { ctype := c.opaqueType, legacyRecordVersion := c.legacyRecordVersion,
      fragment := c.encryptedRecord } hsyn b tail hb
  simp only [specOf, recOf, Tls.TLSPlaintext.mk.injEq] at hrec
  obtain ⟨-, hrv, hrf⟩ := hrec
  refine ⟨hct, by rw [field16_val]; exact hls, hsl, hrv, ?_⟩
  rw [field16_val, ← hrf]
  simp [Pz.front_val, Pz.after_val, lenOf]

/-- Decode, the other way (RFC 8446 section 5.2): the `tlsCiphertextG`
encoding of every protected record of opaque type application_data with
legacy version 0x0303 and at most 2^14 + 256 octets of encrypted record
(none of the faults `outerType`, `version`, `overflow` of
`Tls.ProtectedRecordFault`), followed by anything, is read back: the
record, and the reader past it. -/
theorem ct_complete (c : Tls.TLSCiphertext)
    (h23 : c.opaqueType = Tls.ContentType.applicationData)
    (hver : c.legacyRecordVersion = Tls.Version.tls12)
    (hlen : c.encryptedRecord.length ≤ 2 ^ 14 + 256) (b : Slice U8) (tail : List U8)
    (hb : octs b.val = Tls.tlsCiphertextG.enc c ++ octs tail) :
    tls.Ciphertext13.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out r =>
      ∃ v, out = .Ok v ∧ ctSpec b v = c ∧ r.at.val = b.length - tail.length ⦄ := by
  obtain ⟨hct, hfl, hsl, hrv, hrf⟩ := ct_enc c (by omega) b tail hb
  have hv0 : b.val[0]! = 23#u8 := by
    apply UScalar.eq_of_val_eq
    exact (oct_eq_iff _ _).mp (hct.trans h23)
  have hw : field16 b.val 1 = 771#u16 := by
    apply UScalar.eq_of_val_eq
    exact congrArg UInt16.toNat (hrv.trans hver)
  refine WP.spec_mono (ciphertext13_reads b) ?_
  rintro ⟨out, r⟩ h
  simp only [WP.uncurry'_pair] at h ⊢
  have g1 : ¬ b.length < 5 := by omega
  have g4 : ¬ 16640 < (field16 b.val 3).val := by omega
  have g5 : ¬ b.length < 5 + (field16 b.val 3).val := by omega
  have g2 : ¬ b.val[0]! ≠ 23#u8 := not_not.mpr hv0
  have g3 : ¬ field16 b.val 1 ≠ 771#u16 := not_not.mpr hw
  simp only [g1, g2, g3, g4, g5, ↓reduceIte] at h
  obtain ⟨v, e, hot, hlv, hst, hen, hat⟩ := h
  refine ⟨v, e, ct_ext ?_ ?_ ?_, by omega⟩
  · show oct v.opaque_type = c.opaqueType
    rw [hot, ← hct]
  · show (⟨v.legacy_version.bv⟩ : UInt16) = c.legacyRecordVersion
    rw [hlv, ← hrv]
  · show octs ((b.val.drop v.encrypted_record.start.val).take
      (v.encrypted_record.end.val - v.encrypted_record.start.val)) = c.encryptedRecord
    rw [hst, hen, hat, ← hrf]
    simp

/-- Rejection (RFC 8446 section 5.2): `read_from` refuses the encoding of a
protected record whose opaque type is not application_data (the reader
takes application_data only: `outerType`), whose legacy version is not
0x0303 (`version`, which the RFC lets a receiver reject), or whose encrypted
record is over 2^14 + 256 octets (`overflow`), followed by anything. -/
theorem ct_refuses (c : Tls.TLSCiphertext) (hsyn : Tls.tlsCiphertextG.syn c) (b : Slice U8)
    (tail : List U8) (hb : octs b.val = Tls.tlsCiphertextG.enc c ++ octs tail)
    (hfault : c.opaqueType ≠ Tls.ContentType.applicationData ∨
      c.legacyRecordVersion ≠ Tls.Version.tls12 ∨ 2 ^ 14 + 256 < c.encryptedRecord.length) :
    tls.Ciphertext13.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out _r =>
      ∃ e, out = .Err e ⦄ := by
  obtain ⟨hct, hfl, -, hrv, -⟩ := ct_enc c hsyn b tail hb
  refine WP.spec_mono (ciphertext13_reads b) ?_
  rintro ⟨out, r⟩ h
  simp only [WP.uncurry'_pair] at h ⊢
  split_ifs at h with h5 hv0 hw hl hc
  · exact ⟨_, h⟩
  · exact ⟨_, h⟩
  · exact ⟨_, h⟩
  · exact ⟨_, h⟩
  · exact ⟨_, h⟩
  exfalso
  have hv0' : b.val[0]! = 23#u8 := Classical.not_not.mp hv0
  have hw' : field16 b.val 1 = 771#u16 := Classical.not_not.mp hw
  rcases hfault with hf | hf | hf
  · apply hf
    rw [← hct, hv0']; rfl
  · apply hf
    rw [← hrv, hw']; rfl
  · omega

/-- Rejection of what does not parse (RFC 8446 section 6, the `decode_error`
case of `Tls.ReceiveRecord`): when no front of the octets is a valid
`tlsCiphertextG` encoding, `read_from` refuses them. -/
theorem ct_refuses_unparsed (b : Slice U8)
    (h : ∀ n c, ¬ Tls.tlsCiphertextG.Parses (octs (b.val.take n)) c) :
    tls.Ciphertext13.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out _r =>
      ∃ e, out = .Err e ⦄ := by
  refine WP.spec_mono (ct_sound b) ?_
  rintro ⟨out, r⟩ hs
  simp only [WP.uncurry'_pair] at hs ⊢
  cases out with
  | Ok v => exact (h _ _ (hs v rfl).1).elim
  | Err e => exact ⟨e, rfl⟩

#print axioms ct_sound
#print axioms ct_complete
#print axioms ct_refuses
#print axioms ct_refuses_unparsed

end TlsCiphertext13
