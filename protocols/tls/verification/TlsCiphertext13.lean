import FictionetProtoTlsPz
import PzBe

/-! # The TLS 1.3 protected record

`protocols/tls/src/tls.rs` reads a `Ciphertext13` (RFC 8446 section 5.2)
whole from the front of its bytes: the five-octet record header, a
`fictionet-pz` struct read with `Reader::read`, then its rules in field
order (the opaque type is 23, the legacy version 0x0303, the length from 1
to 16640), then the encrypted record as the span of the octets the length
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

/-- `Reader::span`: `Cut` when fewer than `n` octets are left, the reader
unchanged; else the span of the next `n`, the reader past them. -/
theorem span_spec (r : tls.wire.Reader) (n : Usize) (h : r.at.val ≤ r.end.val) :
    tls.wire.Reader.span r n ⦃ out r' =>
      if r.end.val - r.at.val < n.val then out = .Err .Cut ∧ r' = r
      else out = .Ok { start := r.at, «end» := r'.at } ∧ r'.at.val = r.at.val + n.val ∧
        r'.bytes = r.bytes ∧ r'.end = r.end ⦄ := by
  unfold tls.wire.Reader.span tls.wire.Reader.left
  have hs := usize_saturating_sub_val r.end r.at
  by_cases hn : r.end.val - r.at.val < n.val
  · have : n > core.num.Usize.saturating_sub r.end r.at := by scalar_tac
    simp only [this, ↓reduceIte, bind_ok, WP.spec_ok, WP.uncurry', hn, and_self]
  · have : ¬ n > core.num.Usize.saturating_sub r.end r.at := by scalar_tac
    simp only [this, ↓reduceIte, bind_ok, hn]
    step as ⟨i, hi⟩
    simp [hi]

#print axioms span_spec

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
  unfold tls.wire.Reader.read tls.wire.Reader.span tls.wire.Reader.left
  simp only [tls.RecordHeader.Insts.Fictionet_pzFromBytes.SIZE, bind_ok]
  have hsub : (core.num.Usize.saturating_sub (Slice.len b) 0#usize).val = b.length := by
    rw [usize_saturating_sub_val]; simp [Slice.len, Slice.length]
  by_cases h5 : b.length < 5
  · have : (5#usize) > core.num.Usize.saturating_sub (Slice.len b) 0#usize := by
      scalar_tac
    simp [this, h5, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  · have : ¬ (5#usize) > core.num.Usize.saturating_sub (Slice.len b) 0#usize := by
      scalar_tac
    have h5' : 5 ≤ b.val.length := by simp [Slice.length] at h5; omega
    simp only [this, ↓reduceIte, h5]
    step as ⟨i, hi⟩
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.slice.index.SliceIndexRangeUsizeSlice.index]
    have hr : (0#usize) ≤ i ∧ i ≤ b.length := by scalar_tac
    simp only [hr, and_self, ↓reduceIte, bind_ok, tls.RecordHeader.read_from_prefix_eq]
    unfold Pz.readOf
    have hl : ¬ (Slice.from (b.val.slice (0#usize).val i.val) (by scalar_tac) : Slice U8).length
        < (5#usize).val := by
      simp [Slice.length, List.slice, hi]; omega
    simp only [hl, ↓reduceDIte]
    refine (WP.spec_ok _).mpr ?_
    refine ⟨?_, ?_⟩
    · simp only [tls.RecordHeader.ofBytes, Pz.headOf_val]
      simp [List.slice, hi, List.getElem!_eq_getElem?_getD]
    · exact ⟨rfl, by scalar_tac, rfl⟩


#print axioms read_header

/-- What reading a TLS 1.3 protected record from the start of `b` gives,
on every input: fewer than five octets refuse `Cut`; an opaque type other
than 23 refuses `Value`; a legacy version other than 0x0303, `Version`; a
length outside 1 to 16640, `Length`; fewer octets than the length counts
after the header, `Cut`; else the record, its encrypted record the span
from octet 5 to where the length ends, and the reader past it. -/
theorem ciphertext13_reads (b : Slice U8) :
    tls.Ciphertext13.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out r =>
      if b.length < 5 then out = .Err .Cut
      else if b.val[0]! ≠ 23#u8 then out = .Err .Value
      else if field16 b.val 1 ≠ 771#u16 then out = .Err .Version
      else if (field16 b.val 3).val < 1 ∨ 16640 < (field16 b.val 3).val then out = .Err .Length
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
    unfold tls.Ciphertext13.check tls.within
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
    by_cases hlo : (field16 b.val 3).val < 1
    · have hl : core.convert.num.FromUsizeU16.from (field16 b.val 3) < 1#usize := by scalar_tac
      simp only [hl, ↓reduceIte, bind_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame, core.convert.FromSame.from, bind_tc_ok]
      simp only [WP.spec_ok, WP.uncurry', h5, hv, hw, hlo, ne_eq, not_true_eq_false,
        eq_self_iff_true, true_or, ↓reduceIte]
    have hl : ¬ core.convert.num.FromUsizeU16.from (field16 b.val 3) < 1#usize := by scalar_tac
    by_cases hhi : 16640 < (field16 b.val 3).val
    · have hh : core.convert.num.FromUsizeU16.from (field16 b.val 3) > 16640#usize := by
        scalar_tac
      simp only [hl, hh, ↓reduceIte, bind_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame, core.convert.FromSame.from, bind_tc_ok]
      simp only [WP.spec_ok, WP.uncurry', h5, hv, hw, hlo, hhi, ne_eq, not_true_eq_false,
        eq_self_iff_true, false_or, ↓reduceIte]
    have hh : ¬ core.convert.num.FromUsizeU16.from (field16 b.val 3) > 16640#usize := by
      scalar_tac
    have hn : ¬ ((field16 b.val 3).val < 1 ∨ 16640 < (field16 b.val 3).val) := by omega
    simp only [hl, hh, ↓reduceIte, bind_ok]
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

end TlsCiphertext13
