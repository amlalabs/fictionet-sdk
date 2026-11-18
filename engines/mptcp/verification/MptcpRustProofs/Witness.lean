module

import all FictionetProtoMptcp.Groups.mptcp_Parser_Insts_Fictionet_codecParseBytewise_full
import all Aeneas.Std.Scalar.CheckedOps.Add
import all Aeneas.Std.Scalar.CheckedOps.Sub
import all Aeneas.Std.Scalar.Core
import all Aeneas.Std.Scalar.Ops.Add
import all Aeneas.Std.Scalar.Ops.Sub
import all Aeneas.Std.Scalar.SaturatingOps
import FictionetProtoMptcp.Groups.mptcp_Parser_Insts_Fictionet_coreSourceResultFedMptcpOptionError_next
public import MptcpRustProofs.Checksum
public import MptcpRustProofs.Dsn

public section

open Aeneas Aeneas.Std Result
open fictionet_proto_mptcp fictionet_engine_mptcp

namespace MptcpRustProofs.Witness

attribute [local cbv_eval] bind_ok Result.match.ok
attribute [local cbv_opaque] Result.ok Aeneas.Std.bind Result.match mptcp.MAX_LEN

@[local cbv_eval]
private theorem maxLenByte : UScalar.cast .U8 mptcp.MAX_LEN = 40#u8 := by
  apply UScalar.eq_of_val_eq
  have n : mptcp.MAX_LEN.val = 40 := by rw [mptcp.MAX_LEN]; rfl
  rw [UScalar.cast_val_eq, n]
  decide

private def optionBytes : List U8 :=
  [30#u8, 16#u8, 0x20#u8, 0x14#u8, 0#u8, 0#u8, 0#u8, 3#u8,
    0#u8, 0#u8, 0#u8, 1#u8, 0#u8, 4#u8, 0xd9#u8, 0x7c#u8]

private noncomputable def decode := do
  let parser ← mptcp.MptcpOption.parser
  let parser ← optionBytes.foldlM mptcp.Parser.Insts.Fictionet_codecParseBytewise.byte parser
  let (out, _) ← mptcp.Parser.Insts.Fictionet_coreSourceResultFedMptcpOptionError.next parser
  ok out

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1000000 in
private theorem decode_dss :
    decode = ok (some (.Ok (.Last (.Dss ⟨none, some ⟨.Short 3#u32, 1#u32, 4#u16,
      some 55676#u16⟩, true⟩)))) := by
  cbv

def payload (last : U8) : Slice U8 :=
  Slice.from [0xcd#u8, 0xef#u8, last] (by change 3 ≤ Usize.max; scalar_tac)

noncomputable def receiveMapping (bytes : Slice U8) : Result (Option (U128 × Bool)) := do
  let out ← decode
  match out with
  | some (.Ok (.Last (.Dss ⟨_, some ⟨raw, ssn, length, some field⟩, _⟩))) =>
    let idsn : U64 := 81985531201716208#u64
    let lifted ← dss.resolve idsn 15#u64 raw
    let residue := UScalar.cast .U64 lifted
    let dsn ← idsn + residue
    let verified ← dss.checksum_valid dsn ssn length bytes field
    ok (some (lifted, verified))
  | _ => ok none

private theorem mapping_checked (bytes : Slice U8) :
    receiveMapping bytes = (do
      let verified ← dss.checksum_valid 81985531201716227#u64 1#u32 4#u16 bytes 55676#u16
      ok (some (19#u128, verified))) := by
  rw [receiveMapping, decode_dss]
  obtain ⟨lifted, resolved, position⟩ := TableProofs.ok_of_spec
    (Dsn.resolve_words 81985531201716208#u64 15#u64 (.Short 3#u32))
  have offset : lifted = 19#u128 := UScalar.eq_of_val_eq (by rw [position]; decide +kernel)
  rw [offset] at resolved
  obtain ⟨wire, added, sequence⟩ := TableProofs.ok_of_spec
    (U64.add_spec (x := 81985531201716208#u64) (y := UScalar.cast .U64 19#u128) (by scalar_tac))
  have dsn : wire = 81985531201716227#u64 := UScalar.eq_of_val_eq (by rw [sequence]; decide)
  rw [dsn] at added
  simp only [bind_ok, resolved, added]

/-- A wire DSS mapping straddles the short DSN wrap and carries DATA_FIN. -/
theorem short_mapping_received : receiveMapping (payload 0x12#u8) = ok (some (19#u128, true)) := by
  rw [mapping_checked, Checksum.checksum_valid_words]
  simp only [bind_ok]
  rfl

/-- The same packet metadata with one altered byte fails the checksum. -/
theorem corrupt_mapping_rejected : receiveMapping (payload 0x13#u8) = ok (some (19#u128, false)) := by
  rw [mapping_checked, Checksum.checksum_valid_words]
  simp only [bind_ok]
  rfl

#print axioms short_mapping_received
#print axioms corrupt_mapping_rejected

end MptcpRustProofs.Witness
