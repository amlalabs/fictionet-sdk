import MptcpEngineSpec
import FictionetEngineMptcp.Groups.dss_check_mapping
import MptcpRustProofs.Checksum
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

/-- Checking a parsed mapping returns its offset from the key's IDSN and
the spec checksum verdict for the corresponding full wire residue. An absent
field stays absent so the caller can enforce checksum negotiation. -/
theorem check_mapping_spec (key : UInt64) (reference : U64)
    (mapping : fictionet_proto_mptcp.mptcp.Mapping) (payload : Slice U8) :
    let offset := MptcpEngine.resolve key reference.val (seqField mapping.data_sequence_number)
    dss.check_mapping ⟨(MptcpSpec.idsn key).toBitVec⟩ reference mapping payload ⦃ out =>
      out.1.val = offset ∧ out.2 = mapping.checksum.map (fun field =>
        MptcpEngine.checksumValid (MptcpEngine.wire key offset)
          ⟨mapping.subflow_sequence_number.bv⟩ ⟨mapping.data_level_length.bv⟩
          (payload.val.map fun b => ⟨b.bv⟩) ⟨field.bv⟩) ⦄ := by
  dsimp only
  unfold dss.check_mapping
  obtain ⟨offset, resolved, position⟩ := TableProofs.ok_of_spec
    (resolve_spec key reference mapping.data_sequence_number)
  rw [resolved, bind_ok, ← position]
  cases field : mapping.checksum with
  | none => simp only [WP.spec_ok, Option.map_none, true_and]
  | some fieldValue =>
    have residue :
        core.num.U64.wrapping_add ⟨(MptcpSpec.idsn key).toBitVec⟩ (UScalar.cast .U64 offset) =
          ⟨(MptcpEngine.wire key offset.val).toBitVec⟩ := by
      apply UScalar.eq_of_val_eq
      rw [core.num.U64.wrapping_add_val_eq, UScalar.cast_val_eq, UScalar.size_def]
      change ((MptcpSpec.idsn key).toNat + offset.val % 2 ^ 64) % 2 ^ 64 =
        (MptcpEngine.wire key offset.val).toNat
      rw [MptcpEngine.wire, UInt64.toNat_add, UInt64.toNat_ofNat']
    simp only [lift, bind_ok, residue, checksum_valid_spec, Option.map_some, WP.spec_ok, true_and]

#print axioms resolve_spec
#print axioms checksum_spec
#print axioms checksum_valid_spec
#print axioms check_mapping_spec

end MptcpRustProofs
