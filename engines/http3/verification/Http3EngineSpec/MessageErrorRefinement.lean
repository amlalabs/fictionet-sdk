import Http3EngineSpec.DetectedErrorRefinement
import Http3EngineSpec.DataProtocolRefinement
import Http3EngineSpec.HeadersProtocolRefinement
import Http3EngineSpec.FinishProtocolRefinement

namespace Http3Engine.Refinement

open Classical

/-- A DATA-produced stream error comes from the actual full protocol
verdict for those bytes. Existing queued aborts cannot justify an alternative. -/
theorem DataProtocolRefines.detected {c : Config} {state next : Connection} {id target : Nat}
    {row : Stream} {interim : Bool} {bytes : Bytes} {error : Error}
    (joined : DataProtocolRefines c state id row interim bytes next)
    (detected : DetectedStreamError state next target error) :
    target = id ∧ error = .message ∧
      Http3Spec.Allowed (Http3Spec.step (promiseSnapshot c state)
        (receivingStream c id row (receivingMeaning row interim))
        (.frame ⟨Http3Spec.FrameType.data, bytes⟩ [])) (.streamError .messageError) := by
  cases joined with
  | sequence _ => exact False.elim (detected_connection_error _ _ _ _ detected)
  | length allowed =>
    have source := cancel_stream_error_exact c state id target .message error false (by decide) detected
    exact ⟨source.1, source.2, allowed⟩
  | tunnel _ => exact False.elim (detected_stream_same_lower (by simp [emit]) detected)
  | content _ _ => exact False.elim (detected_stream_same_lower (by simp [emit, putStream]) detected)

theorem HeadersProtocolRefines.detected {c : Config} {state next : Connection} {id target : Nat}
    {row : Stream} {interim : Bool} {payload : Bytes} {raw : List FieldLine} {recover : Bool} {error : Error}
    (joined : HeadersProtocolRefines c state id row interim payload raw recover next)
    (detected : DetectedStreamError state next target error) :
    target = id ∧ error = .message ∧
      Http3Spec.Allowed (headersVerdict c state id row interim payload raw recover) (.streamError .messageError) := by
  cases joined with
  | sequence _ => exact False.elim (detected_connection_error _ _ _ _ detected)
  | malformed allowed =>
    have source := cancel_stream_error_exact c state id target .message error false (by decide) detected
    exact ⟨source.1, source.2, allowed⟩
  | request _ _ _ _ =>
    rw [detected_stream_append (fresh := if ExpectsContinue (if recover then repairFields (normalize raw) else normalize raw) ∧
        row.sending.phase = .initial then [.frame id (.headers (literalSection (statusFields 100)))] else [])
      (by
        simp only [requestHeaderOutput, emit, putStream]
        congr 1
        split <;> split <;> simp_all)] at detected
    split at detected <;> simp_all
  | informational => exact False.elim (detected_stream_same_lower (by simp [emit]) detected)
  | response => exact False.elim (detected_stream_same_lower (by simp [responseHeaderOutput, emit, putStream]) detected)
  | trailers => exact False.elim (detected_stream_same_lower (by simp [emit, putStream]) detected)

theorem finish_message_lower (state : Connection) (id : Nat) (row : Stream) :
    (finishMessageOutput state id row).lower = state.lower := by
  unfold finishMessageOutput
  cases row.kind <;> dsimp only [emit]
  all_goals try { simp only [putStream, List.append_nil] }
  split <;> (try dsimp only [putPush]) <;> simp only [putStream, List.append_nil]

theorem FinishProtocolRefines.detected {c : Config} {state next : Connection} {id target : Nat}
    {row : Stream} {interim : Bool} {error : Error}
    (joined : FinishProtocolRefines c state id row interim next)
    (detected : DetectedStreamError state next target error) :
    target = id ∧ ∃ code, error = Error.ofHttpError code ∧
      Http3Spec.Allowed (Http3Spec.step (promiseSnapshot c state)
        (receivingStream c id row (receivingMeaning row interim)) (.finish [])) (.streamError code) := by
  cases joined with
  | incomplete allowed =>
    have normalized := (detected_stream_base (alternate := putStream state id { row with receivingOpen := false }) rfl).mpr detected
    have source := cancel_stream_error_exact c _ id target .requestIncomplete error false (by decide) normalized
    exact ⟨source.1, .requestIncomplete, source.2, allowed⟩
  | malformed allowed =>
    have normalized := (detected_stream_base (alternate := putStream state id { row with receivingOpen := false }) rfl).mpr detected
    have source := cancel_stream_error_exact c _ id target .message error false (by decide) normalized
    exact ⟨source.1, .messageError, source.2, allowed⟩
  | complete _ => exact False.elim (detected_stream_same_lower (finish_message_lower _ _ _) detected)

#print axioms DataProtocolRefines.detected
#print axioms HeadersProtocolRefines.detected
#print axioms FinishProtocolRefines.detected

end Http3Engine.Refinement
