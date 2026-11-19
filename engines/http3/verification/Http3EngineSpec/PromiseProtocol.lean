import Http3EngineSpec.PromiseStateRefinement
import Http3EngineSpec.ResourceRefinement
import Http3EngineSpec.WireParsing

namespace Http3Engine.Refinement

def promiseWire (push : Nat) (block : Bytes) : Http3Spec.RawFrame :=
  ⟨Http3Spec.FrameType.pushPromise, Http3Spec.Writing.integer push ++ block⟩

noncomputable def promiseVerdict (connection : Http3Spec.ConnState) (message : Http3Spec.MsgState)
    (push : Nat) (block : Bytes) (raw : List FieldLine) (recover : Bool) : Http3Spec.Verdict :=
  Http3Spec.decodedMessageFrame connection .response message false .response
    (promiseWire push block) raw recover

noncomputable def promiseRecorded (connection : Http3Spec.ConnState) (push : Nat)
    (raw : List FieldLine) (recover : Bool) : Http3Spec.ConnState :=
  let recorded := match connection.promised.find? (fun previous => previous.1 == push) with
    | some _ => connection
    | none => { connection with promised := connection.promised ++ [(push, protocolFields raw)] }
  { recorded with pushUsability :=
    (push, Http3Spec.pushFieldsUsable connection.pushRules (Http3Spec.Fields.prepare raw recover)) ::
      recorded.pushUsability.filter (fun previous => previous.1 != push) }

theorem promise_wire_parse (push : Nat) (block : Bytes) (bounded : VarInt push) :
    Http3Spec.checkPayload (promiseWire push block) =
      { frame := some (.pushPromise push block) } := by
  have small : push < 2 ^ 62 := by
    unfold VarInt Http3Spec.varintMax Wire.Varint.max at bounded
    omega
  have parsed := Http3Spec.varint_encoding_reads (Http3Spec.Writing.integer_encoding push small) block
  simp [promiseWire, Http3Spec.checkPayload, Http3Spec.FrameType.pushPromise,
    Http3Spec.FrameType.data, Http3Spec.FrameType.headers, Http3Spec.FrameType.cancelPush,
    Http3Spec.FrameType.settings, Http3Spec.isReservedH2FrameType, parsed]

set_option maxHeartbeats 2000000 in
/-- The same decoded list supplies raw duplicate identity and size,
and the permitted preparation supplies request grammar and owner policy. -/
theorem promise_protocol_errors (connection : Http3Spec.ConnState) (message : Http3Spec.MsgState)
    (push : Nat) (block : Bytes) (raw : List FieldLine) (recover : Bool)
    (bounded : VarInt push) (notTunnel : message.tunnel = false) :
    let fields := Http3Spec.Fields.prepare raw recover
    let ignored := connection.role == .client && connection.discardedPushIds.contains push
    let request := Http3Spec.headerSection .request {} (protocolFields fields)
      connection.schemes.mandatoryAuthority
    let duplicate := match connection.promised.find? (fun previous => previous.1 == push) with
      | none => false
      | some (_, previous) => previous != protocolFields raw
    let size := match connection.receiveFieldLimit with
      | none => false
      | some maximum => decide (maximum < fieldSize raw)
    let verdict := promiseVerdict connection message push block raw recover
    verdict.must = Http3Spec.errIf (Http3Spec.beyondMaxPushId connection.maxPushId push)
      (.conn .idError) ++ (if ignored then [] else request.1) ∧
    verdict.may = (if ignored then [] else
      Http3Spec.errIf duplicate (.conn .generalProtocolError) ++ request.2.1) ++
      Http3Spec.errIf size Http3Spec.msgErr ∧
    verdict.next.2 = .response message := by
  have pairs (fields : List FieldLine) : Http3Spec.Fields.pairs fields = protocolFields fields := rfl
  simp only [promiseVerdict, Http3Spec.decodedMessageFrame, promise_wire_parse push block bounded]
  simp [promiseWire, Http3Spec.msgFrame, notTunnel, Http3Spec.FrameType.pushPromise,
    Http3Spec.FrameType.data, Http3Spec.FrameType.headers, Http3Spec.FrameType.cancelPush,
    Http3Spec.FrameType.settings, Http3Spec.FrameType.goaway, Http3Spec.FrameType.maxPushId,
    Http3Spec.errIf, pairs, protocol_field_size]
  repeat' split
  all_goals simp_all
  all_goals omega

theorem promise_comparison (previous : Option (List FieldLine))
    (history : List (Nat × Http3Spec.FieldList)) (push : Nat) (raw : List FieldLine)
    (agrees : (history.find? (fun entry => entry.1 == push)).map Prod.snd = previous.map protocolFields) :
    (match history.find? (fun entry => entry.1 == push) with
      | none => false
      | some (_, fields) => fields != protocolFields raw) = true ↔
      ∃ old, previous = some old ∧ protocolFields old ≠ protocolFields raw := by
  cases previous <;> cases found : history.find? (fun entry => entry.1 == push) <;>
    simp_all

set_option maxHeartbeats 1200000 in
theorem promise_protocol_connection (connection : Http3Spec.ConnState) (message : Http3Spec.MsgState)
    (push : Nat) (block : Bytes) (raw : List FieldLine) (recover : Bool) (bounded : VarInt push) :
    (promiseVerdict connection message push block raw recover).next.1 =
      if connection.role == .client && connection.discardedPushIds.contains push then connection
      else promiseRecorded connection push raw recover := by
  have pairs (fields : List FieldLine) : Http3Spec.Fields.pairs fields = protocolFields fields := rfl
  simp only [promiseVerdict, Http3Spec.decodedMessageFrame, promise_wire_parse push block bounded,
    promiseRecorded, pairs]
  split <;> rfl

#print axioms promise_wire_parse
#print axioms promise_protocol_errors
#print axioms promise_comparison
#print axioms promise_protocol_connection

end Http3Engine.Refinement
