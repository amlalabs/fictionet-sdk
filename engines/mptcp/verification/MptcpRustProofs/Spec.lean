import MptcpEngineSpec
import FictionetEngineMptcp.Groups.dss_check_mapping
import MptcpRustProofs.Checksum
import MptcpRustProofs.DataFin
import MptcpRustProofs.Dsn

open Aeneas Aeneas.Std Result
open fictionet_engine_mptcp Wire

namespace MptcpRustProofs

set_option maxRecDepth 8192

def seqField : fictionet_proto_mptcp.mptcp.Sequence → MptcpSpec.SeqField
  | .Short n => .short ⟨n.bv⟩
  | .Long n => .long ⟨n.bv⟩

/-- The engine spec's resolution is the checked lift the proofs state. -/
theorem offset_eq_resolve (key : UInt64) (reference : Nat)
    (field : fictionet_proto_mptcp.mptcp.Sequence) :
    Dsn.offset (MptcpSpec.idsn key).toNat reference field =
      MptcpEngine.resolve key reference (seqField field) := by
  cases field <;> rfl

/-- DSN resolution agrees with the engine spec at either wire width for every
representable reference, including either half-cycle tie and across wraps.
A field that resolves to a place before the IDSN has no offset in either. -/
theorem resolve_spec (key : UInt64) (reference : U64) (field : fictionet_proto_mptcp.mptcp.Sequence) :
    dss.resolve_checked ⟨(MptcpSpec.idsn key).toBitVec⟩ reference field ⦃ v =>
      v.map (·.val) = MptcpEngine.resolve key reference.val (seqField field) ⦄ := by
  rw [← offset_eq_resolve]
  exact Dsn.resolve_checked_words ⟨(MptcpSpec.idsn key).toBitVec⟩ reference field

/-- The protocol's folded word sum over engine bytes is the shared one. -/
private theorem onesSum_bridge (l : Wire.Bytes) :
    MptcpSpec.onesSum (l.map (fun b => (⟨b.bv⟩ : UInt8))) = Wire.onesSum l := by
  unfold MptcpSpec.onesSum Wire.onesSum
  rw [List.map_map, foldCarries_eq]
  have back : ((fun b : UInt8 => (⟨b.toBitVec⟩ : U8)) ∘ fun b : U8 => (⟨b.bv⟩ : UInt8)) = id := rfl
  rw [back, List.map_id]

private theorem pseudo_header_bytes (dsn : U64) (ssn : U32) (length : U16) :
    MptcpSpec.pseudoHeader ⟨dsn.bv⟩ ⟨ssn.bv⟩ ⟨length.bv⟩ =
      (Checksum.header dsn.val ssn.val length.val).map (fun b => (⟨b.bv⟩ : UInt8)) := by
  simp only [MptcpSpec.pseudoHeader, Checksum.header, List.map_append, MptcpSpec.be64,
    MptcpSpec.be32, MptcpSpec.be16, MptcpSpec.beBytes]
  rfl

private theorem checksum_bridge (dsn : U64) (ssn : U32) (length : U16) (payload : Slice U8) :
    (MptcpEngine.checksum ⟨dsn.bv⟩ ⟨ssn.bv⟩ ⟨length.bv⟩
      (payload.val.map fun b => ⟨b.bv⟩)).toNat =
      Checksum.complement
        (words16 (Checksum.header dsn.val ssn.val length.val ++ payload.val)).sum := by
  unfold MptcpEngine.checksum MptcpSpec.dssChecksum
  rw [pseudo_header_bytes, ← List.map_append, onesSum_bridge, UInt16.toNat_ofNat',
    ← Checksum.complement_eq]
  unfold Wire.internetChecksum
  omega

/-- The checksum is the value the protocol specifies, the standard TCP
checksum, which is also what the engine spec writes. The slice contains the
covered TCP data and the length can include a DATA_FIN sequence octet. -/
theorem checksum_spec (dsn : U64) (ssn : U32) (length : U16) (payload : Slice U8) :
    dss.checksum dsn ssn length payload ⦃ v =>
      v.val = (MptcpSpec.dssChecksum ⟨dsn.bv⟩ ⟨ssn.bv⟩ ⟨length.bv⟩
        (payload.val.map fun b => ⟨b.bv⟩)).toNat ⦄ := by
  simpa only [checksum_bridge] using Checksum.checksum_words dsn ssn length payload

private theorem field_words (value : U16) :
    (words16 (beBytes 2 value.val)).sum = value.val := by
  have bound : value.val < 65536 := by scalar_tac
  simp only [beBytes, words16, byte_val, List.sum_cons, List.sum_nil, Nat.add_zero,
    Nat.reducePow, Nat.pow_zero, Nat.div_one]
  omega

private theorem field_bytes (value : U16) :
    MptcpSpec.be16 ⟨value.bv⟩ = (beBytes 2 value.val).map (fun b => (⟨b.bv⟩ : UInt8)) := by
  simp only [MptcpSpec.be16, MptcpSpec.beBytes, beBytes, List.map_cons, List.map_nil]
  rfl

/-- Validation is the protocol's receiver test for every received checksum. -/
theorem checksum_valid_spec (dsn : U64) (ssn : U32) (length : U16)
    (payload : Slice U8) (value : U16) :
    dss.checksum_valid dsn ssn length payload value =
      ok (decide (MptcpSpec.dssChecksumValid ⟨dsn.bv⟩ ⟨ssn.bv⟩ ⟨length.bv⟩
        (payload.val.map fun b => ⟨b.bv⟩) ⟨value.bv⟩)) := by
  rw [Checksum.checksum_valid_words]
  apply congrArg ok
  rw [Bool.eq_iff_iff, decide_eq_true_iff, Checksum.accepts_iff]
  unfold MptcpSpec.dssChecksumValid
  have even : (Checksum.header dsn.val ssn.val length.val).length % 2 = 0 := by
    simp [Checksum.header]
  rw [pseudo_header_bytes, field_bytes, ← List.map_append, ← List.map_append, onesSum_bridge]
  unfold Wire.onesSum
  rw [List.append_assoc, words16_sum_append _ _ even, words16_sum_append _ _ (by simp),
    field_words, words16_sum_append _ _ even]
  rw [show (words16 (Checksum.header dsn.val ssn.val length.val)).sum +
      (value.val + (words16 payload.val).sum) =
    (words16 (Checksum.header dsn.val ssn.val length.val)).sum + (words16 payload.val).sum +
      value.val from by omega]

private theorem standalone_fin_checksum_bridge (dsn : U64) :
    (MptcpEngine.checksum ⟨dsn.bv⟩ 0 1 []).toNat = DataFin.finChecksum dsn := by
  have checked := checksum_bridge dsn 0#u32 1#u16 (Slice.from [] (by simp))
  change (MptcpEngine.checksum ⟨dsn.bv⟩ 0 1 []).toNat =
    Checksum.complement (words16 (Checksum.header dsn.val 0 1 ++ [])).sum at checked
  simpa only [DataFin.finChecksum, List.append_nil] using checked

private theorem standalone_fin_checksum_field (word : UInt64) :
    (DataFin.checksumField .Negotiated ⟨word.toBitVec⟩).map (fun field => (⟨field.bv⟩ : UInt16)) =
      some (MptcpEngine.checksum word 0 1 []) := by
  simp only [DataFin.checksumField, Option.map_some, Option.some.injEq]
  apply UInt16.toNat.inj
  let dsn : U64 := ⟨word.toBitVec⟩
  change DataFin.finChecksum dsn % 65536 = (MptcpEngine.checksum ⟨dsn.bv⟩ 0 1 []).toNat
  rw [Nat.mod_eq_of_lt (DataFin.finChecksum_lt dsn)]
  exact (standalone_fin_checksum_bridge dsn).symm

section

attribute [local irreducible] MptcpEngine.wire

/-- The standalone DATA_FIN builder writes the dispatch declaration's
checksum, using only the pseudo-header even when queued bytes exist. -/
theorem standalone_fin_dispatch_checksum (s : MptcpEngine.State) (d : MptcpEngine.Dispatch)
    (ssn : d.ssn = 0) (length : d.mappingLength = 1) (fin : d.dataFin = true) :
    let dsn : U64 := ⟨(MptcpEngine.wire s.localKey d.dsn).toBitVec⟩
    let mode : dss.ChecksumMode := if s.checksums then .Negotiated else .Disabled
    (MptcpEngine.sendingDeclaration s d).checksum =
      (DataFin.checksumField mode dsn).map fun field => ⟨field.bv⟩ := by
  cases h : s.checksums with
  | false =>
    simp [MptcpEngine.sendingDeclaration, h, DataFin.checksumField]
  | true =>
    simp only [MptcpEngine.sendingDeclaration, h, ssn, length, fin, ↓reduceIte, Nat.sub_self,
      List.take_zero]
    exact (standalone_fin_checksum_field (MptcpEngine.wire s.localKey d.dsn)).symm

end


private theorem residue_eq (key : UInt64) (offset : U128) :
    core.num.U64.wrapping_add ⟨(MptcpSpec.idsn key).toBitVec⟩ (UScalar.cast .U64 offset) =
      ⟨(MptcpEngine.wire key offset.val).toBitVec⟩ := by
  apply UScalar.eq_of_val_eq
  rw [core.num.U64.wrapping_add_val_eq, UScalar.cast_val_eq, UScalar.size_def]
  change ((MptcpSpec.idsn key).toNat + offset.val % 2 ^ 64) % 2 ^ 64 =
    (MptcpEngine.wire key offset.val).toNat
  rw [MptcpEngine.wire, UInt64.toNat_add, UInt64.toNat_ofNat']

/-- The pseudo-header word computed by Rust retains the received DSN bits. -/
theorem mapping_wire_residue (idsn : U64) (reference : U64)
    (field : fictionet_proto_mptcp.mptcp.Sequence) (offset : U128)
    (resolved : dss.resolve_checked idsn reference field = ok (some offset)) :
    let wire := core.num.U64.wrapping_add idsn (UScalar.cast .U64 offset)
    match field with
    | .Short raw => wire.val % 2 ^ 32 = raw.val
    | .Long raw => wire = raw := by
  have result := Dsn.resolve_checked_words idsn reference field
  rw [resolved, WP.spec_ok] at result
  have bits := Dsn.offset_residue (result.symm : _ = some offset.val)
  have residue : (core.num.U64.wrapping_add idsn (UScalar.cast .U64 offset)).val =
      (idsn.val + offset.val) % 2 ^ 64 := by
    rw [core.num.U64.wrapping_add_val_eq, UScalar.cast_val_eq, UScalar.size_def]
    exact Nat.add_mod_mod _ _ _
  cases field with
  | Short raw =>
    dsimp only at bits ⊢
    rw [residue, Nat.mod_mod_of_dvd _ (by decide : 2 ^ 32 ∣ 2 ^ 64)]
    exact bits
  | Long raw =>
    apply UScalar.eq_of_val_eq
    rw [residue]
    exact bits

inductive MappingVerdict where
  | beforeOrigin
  | checksumPresence
  | checksumInvalid
  | valid (offset : Nat)
  deriving DecidableEq

def mappingView : dss.CheckedMapping → MappingVerdict
  | .BeforeOrigin => .beforeOrigin
  | .ChecksumPresence => .checksumPresence
  | .ChecksumInvalid => .checksumInvalid
  | .Valid offset => .valid offset.val

def mappingVerdict (key : UInt64) (reference : Nat)
    (mapping : fictionet_proto_mptcp.mptcp.Mapping) (payload : Slice U8)
    (negotiated : Bool) : MappingVerdict :=
  if mapping.checksum.isSome != negotiated then .checksumPresence else
    match Dsn.offset (MptcpSpec.idsn key).toNat reference mapping.data_sequence_number with
    | none => .beforeOrigin
    | some offset =>
      match mapping.checksum with
      | none => .valid offset
      | some field =>
        if mapping.data_level_length = 0#u16 then
          if field = 0#u16 then .valid offset else .checksumInvalid
        else if MptcpEngine.checksumValid (MptcpEngine.wire key offset)
            ⟨mapping.subflow_sequence_number.bv⟩ ⟨mapping.data_level_length.bv⟩
            (payload.val.map fun b => ⟨b.bv⟩) ⟨field.bv⟩
          then .valid offset else .checksumInvalid

/-- Translated checking returns exactly the verdict for all wire fields,
including pre-origin lifts and all negotiated infinite checksum cases. -/
theorem check_mapping_spec (key : UInt64) (reference : U64)
    (mapping : fictionet_proto_mptcp.mptcp.Mapping) (payload : Slice U8) (negotiated : Bool) :
    dss.check_mapping ⟨(MptcpSpec.idsn key).toBitVec⟩ reference mapping payload negotiated ⦃ out =>
      mappingView out = mappingVerdict key reference.val mapping payload negotiated ⦄ := by
  unfold dss.check_mapping mappingVerdict
  change (if mapping.checksum.isSome != negotiated then _ else _) ⦃ _ => _ ⦄
  by_cases presence : (mapping.checksum.isSome != negotiated) = true
  · rw [ite_eq_left presence, ite_eq_left presence, WP.spec_ok]
    rfl
  · rw [ite_eq_right presence, ite_eq_right presence]
    obtain ⟨out, resolved, position⟩ := TableProofs.ok_of_spec
      (Dsn.resolve_checked_words (⟨(MptcpSpec.idsn key).toBitVec⟩ : U64) reference
        mapping.data_sequence_number)
    change out.map (·.val) = Dsn.offset (MptcpSpec.idsn key).toNat reference.val
      mapping.data_sequence_number at position
    rw [resolved, bind_ok, ← position]
    cases out with
    | none => simp [WP.spec_ok, mappingView]
    | some offset =>
      cases field : mapping.checksum with
      | none => simp [WP.spec_ok, mappingView]
      | some value =>
        by_cases empty : mapping.data_level_length = 0#u16
        · by_cases zero : value = 0#u16 <;>
            simp only [Option.map_some, empty, zero, ↓reduceIte, WP.spec_ok, mappingView]
        · simp only [Option.map_some, empty, ↓reduceIte, lift, bind_ok, residue_eq, checksum_valid_spec]
          split <;> simp_all [WP.spec_ok, mappingView]

#print axioms resolve_spec
#print axioms checksum_spec
#print axioms checksum_valid_spec
#print axioms standalone_fin_dispatch_checksum
#print axioms mapping_wire_residue
#print axioms check_mapping_spec

end MptcpRustProofs
