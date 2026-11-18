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

/-- DSN resolution agrees with the engine spec at either wire width for every
representable reference, including either half-cycle tie and across wraps. -/
theorem resolve_spec (key : UInt64) (reference : U64) (field : fictionet_proto_mptcp.mptcp.Sequence) :
    dss.resolve ⟨(MptcpSpec.idsn key).toBitVec⟩ reference field ⦃ v =>
      v.val = MptcpEngine.resolve key reference.val (seqField field) ⦄ := by
  cases field <;>
    exact Dsn.resolve_words ⟨(MptcpSpec.idsn key).toBitVec⟩ reference _

private theorem checksum_sum (l : Wire.Bytes) :
    MptcpEngine.checksum.sum (l.map (fun b => (⟨b.bv⟩ : UInt8))) = (words16 l).sum := by
  induction l using List.twoStepInduction with
  | nil => rfl
  | singleton a =>
    simp only [List.map_cons, List.map_nil, MptcpEngine.checksum.sum, words16, List.sum_cons,
      List.sum_nil, Nat.add_zero]
    rfl
  | cons_cons a b rest ih _ =>
    simp only [List.map_cons, MptcpEngine.checksum.sum, words16, List.sum_cons, ih]
    rfl

private theorem checksum_bridge (dsn : U64) (ssn : U32) (length : U16) (payload : Slice U8) :
    (MptcpEngine.checksum ⟨dsn.bv⟩ ⟨ssn.bv⟩ ⟨length.bv⟩
      (payload.val.map fun b => ⟨b.bv⟩)).toNat =
      65535 - (words16 (Checksum.header dsn.val ssn.val length.val ++ payload.val)).sum % 65535 := by
  have same :
      MptcpSpec.be64 ⟨dsn.bv⟩ ++ MptcpSpec.be32 ⟨ssn.bv⟩ ++ MptcpSpec.be16 ⟨length.bv⟩ ++
        [0, 0] ++ (payload.val.map fun b => (⟨b.bv⟩ : UInt8)) =
      (Checksum.header dsn.val ssn.val length.val ++ payload.val).map (fun b => (⟨b.bv⟩ : UInt8)) := by
    simp only [Checksum.header, List.map_append, MptcpSpec.be64, MptcpSpec.be32, MptcpSpec.be16,
      MptcpSpec.beBytes]
    rfl
  unfold MptcpEngine.checksum
  rw [same]
  dsimp only
  rw [checksum_sum, UInt16.toNat_ofNat']
  omega

/-- The checksum is the value the engine spec writes. The slice contains the
covered TCP data and the length can include a DATA_FIN sequence octet. -/
theorem checksum_spec (dsn : U64) (ssn : U32) (length : U16) (payload : Slice U8) :
    dss.checksum dsn ssn length payload ⦃ v =>
      v.val = (MptcpEngine.checksum ⟨dsn.bv⟩ ⟨ssn.bv⟩ ⟨length.bv⟩
        (payload.val.map fun b => ⟨b.bv⟩)).toNat ⦄ := by
  simpa only [checksum_bridge] using Checksum.checksum_words dsn ssn length payload

/-- Validation agrees with the engine spec for every received checksum. -/
theorem checksum_valid_spec (dsn : U64) (ssn : U32) (length : U16)
    (payload : Slice U8) (value : U16) :
    dss.checksum_valid dsn ssn length payload value =
      ok (MptcpEngine.checksumValid ⟨dsn.bv⟩ ⟨ssn.bv⟩ ⟨length.bv⟩
        (payload.val.map fun b => ⟨b.bv⟩) ⟨value.bv⟩) := by
  unfold MptcpEngine.checksumValid
  rw [checksum_bridge]
  exact Checksum.checksum_valid_words dsn ssn length payload value

private theorem standalone_fin_checksum_bridge (dsn : U64) :
    (MptcpEngine.checksum ⟨dsn.bv⟩ 0 1 []).toNat = DataFin.finChecksum dsn := by
  have checked := checksum_bridge dsn 0#u32 1#u16 (Slice.from [] (by simp))
  change (MptcpEngine.checksum ⟨dsn.bv⟩ 0 1 []).toNat =
    65535 - (words16 (Checksum.header dsn.val 0 1 ++ [])).sum % 65535 at checked
  simpa only [DataFin.finChecksum, List.append_nil] using checked

private theorem standalone_fin_checksum_field (word : UInt64) :
    (DataFin.checksumField .Negotiated ⟨word.toBitVec⟩).map (fun field => (⟨field.bv⟩ : UInt16)) =
      some (MptcpEngine.checksum word 0 1 []) := by
  simp only [DataFin.checksumField, Option.map_some, Option.some.injEq]
  apply UInt16.toNat.inj
  let dsn : U64 := ⟨word.toBitVec⟩
  change DataFin.finChecksum dsn % 65536 = (MptcpEngine.checksum ⟨dsn.bv⟩ 0 1 []).toNat
  rw [Nat.mod_eq_of_lt (by unfold DataFin.finChecksum; omega)]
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

/-- Offset supplied by checked lifting, when a mapping is at or after the IDSN. -/
theorem checked_offset_eq_resolve (key : UInt64) (reference : U64)
    {field : fictionet_proto_mptcp.mptcp.Sequence} {offset : Nat}
    (found : Dsn.offset (MptcpSpec.idsn key).toNat reference.val field = some offset) :
    offset = MptcpEngine.resolve key reference.val (seqField field) := by
  have same := Dsn.offset_floor (MptcpSpec.idsn key).toNat reference.val field
  rw [found] at same
  cases field <;> exact same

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
