module

import all FictionetProtoMptcp.Groups.mptcp_Parser_Insts_Fictionet_codecParseBytewise_full
import all Aeneas.Std.Scalar.CheckedOps.Add
import all Aeneas.Std.Scalar.CheckedOps.Sub
import all Aeneas.Std.Scalar.Core
import all Aeneas.Std.Scalar.Ops.Add
import all Aeneas.Std.Scalar.Ops.Sub
import all Aeneas.Std.Scalar.SaturatingOps
import FictionetProtoMptcp.Groups.mptcp_Parser_Insts_Fictionet_coreSourceResultFedMptcpOptionError_next
import FictionetEngineMptcp.Groups.dss_check_mapping
import FictionetEngineMptcp.Groups.dss_Declaration_compatible
public import FictionetEngineMptcp.Groups.dss_Declaration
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

noncomputable def receiveMapping (bytes : Slice U8) : Result (Option (U128 × Option Bool)) := do
  let out ← decode
  match out with
  | some (.Ok (.Last (.Dss ⟨_, some mapping, _⟩))) =>
    let checked ← dss.check_mapping 81985531201716208#u64 15#u64 mapping bytes
    ok (some checked)
  | _ => ok none

private theorem mapping_checked (bytes : Slice U8) :
    receiveMapping bytes = (do
      let verified ← dss.checksum_valid 81985531201716227#u64 1#u32 4#u16 bytes 55676#u16
      ok (some (19#u128, some verified))) := by
  rw [receiveMapping, decode_dss]
  simp only [bind_ok]
  unfold dss.check_mapping
  obtain ⟨lifted, resolved, position⟩ := TableProofs.ok_of_spec
    (Dsn.resolve_words 81985531201716208#u64 15#u64 (.Short 3#u32))
  have offset : lifted = 19#u128 := UScalar.eq_of_val_eq (by rw [position]; decide +kernel)
  rw [offset] at resolved
  have dsn : core.num.U64.wrapping_add 81985531201716208#u64 (UScalar.cast .U64 19#u128) =
      81985531201716227#u64 := UScalar.eq_of_val_eq (by decide +kernel)
  simp only [bind_ok, resolved, lift, dsn, Aeneas.Std.bind_assoc]

/-- A wire DSS mapping straddles the short DSN wrap and carries DATA_FIN. -/
theorem short_mapping_received : receiveMapping (payload 0x12#u8) = ok (some (19#u128, some true)) := by
  rw [mapping_checked, Checksum.checksum_valid_words]
  simp only [bind_ok]
  rfl

/-- The same packet metadata with one altered byte fails the checksum. -/
theorem corrupt_mapping_rejected : receiveMapping (payload 0x13#u8) = ok (some (19#u128, some false)) := by
  rw [mapping_checked, Checksum.checksum_valid_words]
  simp only [bind_ok]
  rfl

noncomputable def compareMapping (previous : dss.Declaration) : Result (Option Bool) := do
  let out ← decode
  match out with
  | some (.Ok (.Last (.Dss ⟨_, some mapping, fin⟩))) =>
    let dsn ← dss.resolve 81985531201716208#u64 15#u64 mapping.data_sequence_number
    let wide := match mapping.data_sequence_number with
      | .Short _ => false
      | .Long _ => true
    let incoming : dss.Declaration := ⟨dsn, UScalar.cast .U128 mapping.subflow_sequence_number,
      0#u64, mapping.data_level_length, mapping.checksum, fin, wide⟩
    let compatible ← incoming.compatible previous
    ok (some compatible)
  | _ => ok none

def previousMapping (dsn : U128) : dss.Declaration :=
  ⟨dsn, 2#u128, 0#u64, 2#u16, none, false, true⟩

private theorem compare_decoded_mapping (previous : dss.Declaration) :
    compareMapping previous = (do
      let compatible ← dss.Declaration.compatible
        ⟨19#u128, 1#u128, 0#u64, 4#u16, some 55676#u16, true, false⟩ previous
      ok (some compatible)) := by
  rw [compareMapping, decode_dss]
  obtain ⟨offset, resolved, position⟩ := TableProofs.ok_of_spec
    (Dsn.resolve_words 81985531201716208#u64 15#u64 (.Short 3#u32))
  have exactOffset : offset = 19#u128 := UScalar.eq_of_val_eq (by rw [position]; decide +kernel)
  simp only [bind_ok, resolved, exactOffset]
  rfl

/-- The parsed short mapping agrees with an overlapping long declaration
on both shared subflow bytes. Moving the older DSN by one breaks the binding. -/
theorem decoded_mapping_immutable :
    compareMapping (previousMapping 20#u128) = ok (some true) ∧
    compareMapping (previousMapping 21#u128) = ok (some false) := by
  simp only [compare_decoded_mapping]
  constructor <;> cbv

#print axioms short_mapping_received
#print axioms corrupt_mapping_rejected
#print axioms decoded_mapping_immutable

end MptcpRustProofs.Witness
