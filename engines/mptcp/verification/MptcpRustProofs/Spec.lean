import MptcpEngineSpec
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

#print axioms resolve_spec
#print axioms checksum_spec
#print axioms checksum_valid_spec

end MptcpRustProofs
