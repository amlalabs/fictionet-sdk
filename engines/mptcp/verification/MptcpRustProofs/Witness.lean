module

import all FictionetProtoMptcp.Groups.mptcp_Parser_Insts_Fictionet_codecParseBytewise_full
import all Aeneas.Std.Scalar.CheckedOps.Add
import all Aeneas.Std.Scalar.CheckedOps.Sub
import all Aeneas.Std.Scalar.Core
import all Aeneas.Std.Scalar.Ops.Add
import all Aeneas.Std.Scalar.Ops.Sub
import all Aeneas.Std.Scalar.SaturatingOps
public import FictionetProtoMptcp.Groups.mptcp_Parser_Insts_Fictionet_coreSourceResultFedMptcpOptionError_next
import FictionetEngineMptcp.Groups.dss_check_mapping
import FictionetEngineMptcp.Groups.dss_Declaration_compatible
public import FictionetEngineMptcp.Groups.dss_Declaration
public import FictionetEngineMptcp.Groups.dss_CheckedMapping
public import MptcpRustProofs.Checksum
public import MptcpRustProofs.Dsn
public import MptcpRustProofs.DataFin
import all FictionetEngineMptcp.Groups.dss_Declaration_fits_segment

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

noncomputable def decodeOption (bytes : List U8) := do
  let parser ← mptcp.MptcpOption.parser
  let parser ← bytes.foldlM mptcp.Parser.Insts.Fictionet_codecParseBytewise.byte parser
  let (out, _) ← mptcp.Parser.Insts.Fictionet_coreSourceResultFedMptcpOptionError.next parser
  ok out

def capableSynAck : List U8 :=
  [30#u8, 12#u8, 1#u8, 0x81#u8, 0x01#u8, 0x23#u8, 0x45#u8, 0x67#u8,
    0x89#u8, 0xab#u8, 0xcd#u8, 0xef#u8]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1000000 in
theorem decode_capable_syn_ack :
    decodeOption capableSynAck = ok (some (.Ok (.Last
      (.Capable ⟨1#u8, true, false, false, 1#u8, .Sender 0x0123456789abcdef#u64⟩)))) := by
  cbv

/-- A v0 MP_CAPABLE SYN with only bit C set. RFC 6824 §3.1: in v0, C to H
are all crypto algorithm bits, so C alone proposes an algorithm; v0 has no
"no new subflows" bit (that is RFC 8684's C). -/
def capableV0BitC : List U8 :=
  [30#u8, 12#u8, 0#u8, 0x20#u8, 0x01#u8, 0x23#u8, 0x45#u8, 0x67#u8,
    0x89#u8, 0xab#u8, 0xcd#u8, 0xef#u8]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1000000 in
theorem decode_capable_v0_bit_c :
    decodeOption capableV0BitC = ok (some (.Ok (.Last
      (.Capable ⟨0#u8, false, false, false, 0x20#u8, .Sender 0x0123456789abcdef#u64⟩)))) := by
  cbv

/-- A DSS with F, a 4-octet Data ACK and no mapping (packetdrill
dss_fin_rcv_no_dsn.pkt). RFC 8684 §3.3 Figure 9: the Data ACK's presence and
width follow from A and a alone, so it is read; no mapping is invented. -/
def dssFinWithoutMapping : List U8 :=
  [30#u8, 8#u8, 0x20#u8, 0x11#u8, 0x9a#u8, 0xbc#u8, 0xde#u8, 0xf1#u8]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1000000 in
theorem decode_dss_fin_without_mapping :
    decodeOption dssFinWithoutMapping = ok (some (.Ok (.Last
      (.Dss ⟨some (.Short 0x9abcdef1#u32), none, true⟩)))) := by
  cbv

private noncomputable def decode := decodeOption optionBytes

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1000000 in
private theorem decode_dss :
    decode = ok (some (.Ok (.Last (.Dss ⟨none, some ⟨.Short 3#u32, 1#u32, 4#u16,
      some 55676#u16⟩, true⟩)))) := by
  cbv

def payload (last : U8) : Slice U8 :=
  Slice.from [0xcd#u8, 0xef#u8, last] (by change 3 ≤ Usize.max; scalar_tac)

noncomputable def receiveMapping (bytes : Slice U8) : Result (Option dss.CheckedMapping) := do
  let out ← decode
  match out with
  | some (.Ok (.Last (.Dss ⟨_, some mapping, _⟩))) =>
    let checked ← dss.check_mapping 81985531201716208#u64 15#u64 mapping bytes true
    ok (some checked)
  | _ => ok none

private theorem mapping_checked (bytes : Slice U8) :
    receiveMapping bytes = (do
      let checked ← do
        let verified ← dss.checksum_valid 81985531201716227#u64 1#u32 4#u16 bytes 55676#u16
        if verified then ok (dss.CheckedMapping.Valid 19#u128)
        else ok dss.CheckedMapping.ChecksumInvalid
      ok (some checked)) := by
  rw [receiveMapping, decode_dss]
  simp only [bind_ok]
  unfold dss.check_mapping
  obtain ⟨lifted, resolved, position⟩ := TableProofs.ok_of_spec
    (Dsn.resolve_checked_words 81985531201716208#u64 15#u64 (.Short 3#u32))
  have offset : (lifted.map (·.val)) = some 19 := by rw [position]; decide +kernel
  cases lifted with
  | none => contradiction
  | some n =>
    have en : n = 19#u128 := UScalar.eq_of_val_eq (Option.some.inj offset)
    rw [en] at resolved
    have dsn : core.num.U64.wrapping_add 81985531201716208#u64 (UScalar.cast .U64 19#u128) =
        81985531201716227#u64 := UScalar.eq_of_val_eq (by decide +kernel)
    simp (config := { decide := true }) [resolved, lift, dsn]

/-- A wire DSS mapping straddles the short DSN wrap and carries DATA_FIN. -/
theorem short_mapping_received : receiveMapping (payload 0x12#u8) = ok (some (.Valid 19#u128)) := by
  rw [mapping_checked, Checksum.checksum_valid_words]
  cbv

/-- The same packet metadata with one altered byte fails the checksum. -/
theorem corrupt_mapping_rejected :
    receiveMapping (payload 0x13#u8) = ok (some .ChecksumInvalid) := by
  rw [mapping_checked, Checksum.checksum_valid_words]
  cbv

noncomputable def checkOption (wire : List U8) (negotiated : Bool) :
    Result (Option dss.CheckedMapping) := do
  let out ← decodeOption wire
  match out with
  | some (.Ok (.Last (.Dss ⟨_, some mapping, _⟩))) =>
    let checked ← dss.check_mapping 1#u64 0#u64 mapping (Slice.from [] (by simp)) negotiated
    ok (some checked)
  | _ => ok none

def infiniteOption (checksum : List U8) : List U8 :=
  [30#u8, (if checksum.isEmpty then 14#u8 else 16#u8), 0x20#u8, 0x04#u8, 0#u8, 0#u8, 0#u8, 1#u8,
    0#u8, 0#u8, 0#u8, 1#u8, 0#u8, 0#u8] ++ checksum

set_option maxRecDepth 16384 in
/-- The standalone DATA_FIN field uses DSN 0 before origin 1. Its checksum
would validate against DSN 1 if the negative offset were silently floored. -/
theorem mapping_before_origin :
    checkOption [30#u8, 20#u8, 0x20#u8, 0x1c#u8,
      0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8,
      0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 1#u8, 0xff#u8, 0xfd#u8] true =
      ok (some .BeforeOrigin) := by
  cbv

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1500000 in
theorem infinite_mapping_negotiation :
    checkOption (infiniteOption [0#u8, 0#u8]) true = ok (some (.Valid 0#u128)) ∧
    checkOption (infiniteOption [0#u8, 0#u8]) false = ok (some .ChecksumPresence) ∧
    checkOption (infiniteOption [0xff#u8, 0xfd#u8]) true = ok (some .ChecksumInvalid) ∧
    checkOption (infiniteOption []) true = ok (some .ChecksumPresence) ∧
    checkOption (infiniteOption []) false = ok (some (.Valid 0#u128)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> cbv

noncomputable def compareMapping (previous : dss.Declaration) : Result (Option Bool) := do
  let out ← decode
  match out with
  | some (.Ok (.Last (.Dss ⟨_, some mapping, fin⟩))) =>
    let lifted ← dss.resolve_checked 81985531201716208#u64 15#u64 mapping.data_sequence_number
    match lifted with
    | none => ok none
    | some dsn =>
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
  obtain ⟨lifted, resolved, position⟩ := TableProofs.ok_of_spec
    (Dsn.resolve_checked_words 81985531201716208#u64 15#u64 (.Short 3#u32))
  have offset : (lifted.map (·.val)) = some 19 := by rw [position]; decide +kernel
  cases lifted with
  | none => contradiction
  | some n =>
    have exactOffset : n = 19#u128 := UScalar.eq_of_val_eq (Option.some.inj offset)
    simp only [bind_ok, resolved, exactOffset]
    rfl

/-- The parsed short mapping agrees with an overlapping long declaration
on both shared subflow bytes. Moving the older DSN by one breaks the binding. -/
theorem decoded_mapping_immutable :
    compareMapping (previousMapping 20#u128) = ok (some true) ∧
    compareMapping (previousMapping 21#u128) = ok (some false) := by
  simp only [compare_decoded_mapping]
  constructor <;> cbv

@[expose] def standaloneWire (ssn sumHigh sumLow : U8) : List U8 :=
  [30#u8, 20#u8, 0x20#u8, 0x1c#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 1#u8,
    0#u8, 0#u8, 0#u8, ssn, 0#u8, 1#u8, sumHigh, sumLow]

noncomputable def receiveStandalone (bytes : List U8) : Result (Option Bool) := do
  let out ← decodeOption bytes
  match out with
  | some (.Ok (.Last (.Dss ⟨_, some mapping, fin⟩))) =>
    let declaration : dss.Declaration := ⟨1#u128, 0#u128, 0#u64,
      mapping.data_level_length, mapping.checksum, fin, true⟩
    let fits ← declaration.fits_segment ⟨2#u128, 0#usize⟩ mapping.subflow_sequence_number
    ok (some fits)
  | _ => ok none

set_option maxRecDepth 16384 in
/-- The translated builder and the translated parser of the encoded option
agree on a standalone DATA_FIN, and its wire SSN passes the fit check. -/
theorem standalone_fin_wire :
    dss.standalone_fin 1#u64 none .Negotiated =
      ok ⟨none, some ⟨.Long 1#u64, 0#u32, 1#u16, some 65533#u16⟩, true⟩ ∧
    decodeOption (standaloneWire 0#u8 0xff#u8 0xfd#u8) =
      ok (some (.Ok (.Last (.Dss ⟨none, some ⟨.Long 1#u64, 0#u32, 1#u16, some 65533#u16⟩, true⟩)))) ∧
    receiveStandalone (standaloneWire 0#u8 0xff#u8 0xfd#u8) = ok (some true) := by
  have parsed : decodeOption (standaloneWire 0#u8 0xff#u8 0xfd#u8) =
      ok (some (.Ok (.Last (.Dss ⟨none, some ⟨.Long 1#u64, 0#u32, 1#u16, some 65533#u16⟩, true⟩)))) := by
    cbv
  refine ⟨?_, parsed, ?_⟩
  · rw [DataFin.standalone_fin_spec]
    rw [show DataFin.checksumField .Negotiated 1#u64 = some 65533#u16 by decide +kernel]
  · rw [receiveStandalone, parsed]
    cbv

set_option maxRecDepth 16384 in
/-- The parser preserves nonzero wire SSN and the translated fit check
rejects it, even when the stored declaration has been normalized to zero. -/
theorem standalone_fin_nonzero_ssn_rejected :
    receiveStandalone (standaloneWire 7#u8 0xff#u8 0xf6#u8) = ok (some false) := by
  cbv

#print axioms short_mapping_received
#print axioms corrupt_mapping_rejected
#print axioms mapping_before_origin
#print axioms infinite_mapping_negotiation
#print axioms decoded_mapping_immutable
#print axioms standalone_fin_wire
#print axioms standalone_fin_nonzero_ssn_rejected

end MptcpRustProofs.Witness
