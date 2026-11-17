import TcpEngineSpec.Agreement

/-!
The receive seam starts at the protocol codec's `Received`, including its
permitted option-length handling. The bounds below count retained list
entries as well as the data inside unknown and SACK options. They follow
from the IP segment limit and the four-bit TCP Data Offset field.
-/

namespace TcpProtoSpec

/-- Variable storage retained by one decoded option: one option entry and
    the entries inside either variable-length constructor. -/
def TcpOption.retained : TcpOption → Nat
  | .unknown _ bytes => 1 + bytes.length
  | .sack blocks => 1 + blocks.length
  | _ => 1

theorem sackBlocks_length_le (bytes : Bytes) : (sackBlocks bytes).length ≤ bytes.length := by
  fun_induction sackBlocks bytes <;> simp_all
  omega

theorem decodeOption_retained (kind : UInt8) (bytes : Bytes) :
    (decodeOption kind bytes).retained ≤ 1 + bytes.length := by
  unfold decodeOption
  split_ifs <;> simp only [TcpOption.retained]
  all_goals first | omega | exact Nat.add_le_add_left (sackBlocks_length_le bytes) 1

/-- Even permissive option decoding cannot invent retained storage. -/
theorem OptionsTolerated.retained_le {bytes : Bytes} {options : List TcpOption}
    (parsed : OptionsTolerated bytes options) :
    (options.map TcpOption.retained).sum ≤ bytes.length := by
  induction parsed with
  | nil => simp
  | eol => simp
  | nop parsed ih => simp only [List.length_cons]; omega
  | @option k l body os _ _ low enough _ parsed ih =>
    have cost := decodeOption_retained k (body.take (l.toNat - 2))
    simp only [List.length_take] at cost
    simp only [List.length_drop] at ih
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    omega
  | skipWrongLength _ _ low enough _ parsed ih =>
    simp only [List.length_drop] at ih
    simp only [List.length_cons]
    omega
  | stopIllegal => simp

/-- A strict option decoder result is among the protocol's accepted
    option interpretations. -/
theorem parseOptions_tolerated {bytes : Bytes} {options : List TcpOption}
    (decoded : parseOptions bytes = .ok options) : OptionsTolerated bytes options := by
  fun_induction parseOptions bytes generalizing options <;>
    simp_all only [Except.ok.injEq, reduceCtorEq]
  all_goals try subst options
  case case10 k l body notEol notNop len size proper os parsed ih =>
    exact OptionsTolerated.option notEol notNop (by omega) (by omega)
      (Bool.eq_false_iff.mpr proper) (ih rfl)
  all_goals solve
    | exact .nil
    | exact .eol _
    | exact .nop .nil
    | apply OptionsTolerated.nop; apply_assumption; rfl

/-- Successful strict decoding supplies the receive contract used at the
    transport seam; malformed headers and checksums have no accepted case. -/
theorem decode_received {net : Network} {bytes : Bytes} {segment : Segment}
    (decoded : decode net bytes = .ok segment) : Received net bytes (.accept segment) := by
  unfold decode at decoded
  split at decoded
  · cases decoded
  · split at decoded
    · cases decoded
    · dsimp only at decoded
      split at decoded
      · cases decoded
      · split at decoded
        · cases decoded
        · split at decoded
          · cases decoded
          · split at decoded
            · cases decoded
            · cases decoded
              refine ⟨by omega, by omega, by omega, by omega, ?_, rfl, rfl, ?_⟩
              · simpa using (by assumption : ¬(!checksumOk net bytes) = true)
              · exact parseOptions_tolerated (by assumption)

theorem headerLen_eq_offset (bytes : Bytes) :
    headerLen bytes = 4 * (parseHeader bytes).dataOffset := rfl

theorem headerLen_le_sixty (bytes : Bytes) : headerLen bytes ≤ 60 := by
  have octet := (bytes.getD 12 0).toNat_lt
  unfold headerLen byteAt
  omega

/-- The option area has at most forty octets, independently of peer data. -/
theorem optionArea_length_le (bytes : Bytes) : (optionArea bytes).length ≤ 40 := by
  have header := headerLen_le_sixty bytes
  simp only [optionArea, List.length_take, List.length_drop, fixedHeaderLen]
  omega

/-- Every accepted codec result respects the IP payload limit and the TCP
    option area's storage limit. No legality assumption about the peer is
    used: `Received` itself is the codec's acceptance contract. -/
theorem received_storage {net : Network} {bytes : Bytes} {seg : Segment}
    (received : Received net bytes (.accept seg)) :
    seg.data.length + 20 ≤ maxSegmentLen net ∧
      (seg.options.map TcpOption.retained).sum ≤ 40 := by
  obtain ⟨short, long, offset, fits, _, header, data, options⟩ := received
  have length := OptionsTolerated.retained_le options
  have area := optionArea_length_le bytes
  constructor
  · rw [data]
    simp only [payload, List.length_drop]
    rw [headerLen_eq_offset]
    omega
  · omega

end TcpProtoSpec

namespace TcpSpec

/-- An arrival is a decoded protocol message, rather than an unrestricted
    semantic value with lists that no wire packet can carry. -/
def Segment.FromWire (segment : Segment) : Prop :=
  ∃ net bytes, TcpProtoSpec.Received net bytes (.accept segment.toProto)

/-- The engine retains the same options and bytes the codec accepted. -/
theorem received_fromWire {net : TcpProtoSpec.Network} {bytes : TcpProtoSpec.Bytes}
    {segment : TcpProtoSpec.Segment}
    (received : TcpProtoSpec.Received net bytes (.accept segment)) :
    (Segment.ofProto segment).FromWire := by
  exact ⟨net, bytes, by simpa only [Segment.toProto_ofProto] using received⟩

theorem decoded_fromWire {net : TcpProtoSpec.Network} {bytes : TcpProtoSpec.Bytes}
    {segment : TcpProtoSpec.Segment}
    (decoded : TcpProtoSpec.decode net bytes = .ok segment) :
    (Segment.ofProto segment).FromWire :=
  received_fromWire (TcpProtoSpec.decode_received decoded)

theorem fromWire_storage {segment : Segment} (received : segment.FromWire) :
    segment.data.length ≤ 65515 ∧
      (segment.toProto.options.map TcpProtoSpec.TcpOption.retained).sum ≤ 40 := by
  obtain ⟨net, bytes, accepted⟩ := received
  have bound := TcpProtoSpec.received_storage accepted
  have maxBound : TcpProtoSpec.maxSegmentLen net ≤ 65535 := by
    cases net <;> simp [TcpProtoSpec.maxSegmentLen]
  exact ⟨by simpa only [Segment.toProto] using (by omega :
    segment.toProto.data.length ≤ 65515), bound.2⟩

#print axioms TcpProtoSpec.received_storage
#print axioms decoded_fromWire
#print axioms fromWire_storage

end TcpSpec
