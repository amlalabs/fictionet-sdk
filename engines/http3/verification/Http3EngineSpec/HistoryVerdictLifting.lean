import Http3EngineSpec.ProtocolStepLifting
import Http3EngineSpec.PromiseHistoryProtocol

namespace Http3Spec

/-- Compare current-message verdicts while keeping deferred mandatory
errors. Optional errors on other pushes can be added when history is restored. -/
def withoutPushHistory (verdict : Verdict) : Verdict :=
  { verdict with pushMay := [], next := ({ verdict.next.1 with receivedPushes := [] }, verdict.next.2) }

theorem allowed_without_push_history (verdict : Verdict) (outcome : Outcome)
    (noDeferredMay : verdict.pushMay = []) (allowed : Allowed verdict outcome) :
    Allowed (withoutPushHistory verdict) outcome := by
  cases outcome <;> simpa only [Allowed, withoutPushHistory, noDeferredMay] using allowed

theorem simple_allowed_restore_history (verdict : Verdict) (outcome : Outcome)
    (simple : outcome = .ok ∨ (∃ code, outcome = .connError code) ∨ ∃ code, outcome = .streamError code)
    (allowed : Allowed (withoutPushHistory verdict) outcome) : Allowed verdict outcome := by
  rcases simple with rfl | ⟨code, rfl⟩ | ⟨code, rfl⟩
  · exact allowed
  · simp only [Allowed, withoutPushHistory, List.append_nil] at allowed
    rcases allowed with connection | stream | ⟨push, pushed⟩ | ⟨general, existsError⟩
    · exact Or.inl connection
    · exact Or.inr (Or.inl stream)
    · exact Or.inr (Or.inr (Or.inl ⟨push, List.mem_append_left _ pushed⟩))
    · refine Or.inr (Or.inr (Or.inr ⟨general, ?_⟩))
      rcases existsError with current | deferred
      · exact Or.inl current
      · exact Or.inr (fun empty => deferred (List.append_eq_nil_iff.mp empty).1)
  · exact allowed

/-- Non-promise frames do not consult earlier pushed responses. Their
current-stream and connection effects agree after restoring that history. -/
theorem decoded_frame_history_independent (connection : ConnState) (history : List PushReception)
    (kind : MsgKind) (message : MsgState) (rejected : Bool) (make : MsgState → StreamState)
    (raw : RawFrame) (fields : List Qpack.FieldLine) (recover : Bool)
    (notPromise : ∀ push block, (checkPayload raw).frame ≠ some (.pushPromise push block)) :
    withoutPushHistory (decodedMessageFrame { connection with receivedPushes := history }
      kind message rejected make raw fields recover) =
    withoutPushHistory (decodedMessageFrame { connection with receivedPushes := [] }
      kind message rejected make raw fields recover) := by
  cases parsed : (checkPayload raw).frame with
  | none => cases kind <;> simp only [decodedMessageFrame, parsed, withoutPushHistory]
  | some frame =>
    cases frame
    case pushPromise push block => exact False.elim (notPromise push block parsed)
    all_goals cases kind <;> simp only [decodedMessageFrame, parsed, withoutPushHistory]

theorem message_frame_history_independent (connection : ConnState) (history : List PushReception)
    (kind : MsgKind) (message : MsgState) (rejected : Bool) (make : MsgState → StreamState)
    (raw : RawFrame) (fields : FieldList)
    (notPromise : ∀ push block, (checkPayload raw).frame ≠ some (.pushPromise push block)) :
    withoutPushHistory (messageFrame { connection with receivedPushes := history }
      kind message rejected make raw fields) =
    withoutPushHistory (messageFrame { connection with receivedPushes := [] }
      kind message rejected make raw fields) := by
  cases parsed : (checkPayload raw).frame with
  | none => cases kind <;> simp only [messageFrame, parsed, withoutPushHistory]
  | some frame =>
    cases frame
    case pushPromise push block => exact False.elim (notPromise push block parsed)
    all_goals cases kind <;> simp only [messageFrame, parsed, withoutPushHistory]

theorem finish_history_independent (connection : ConnState) (history : List PushReception)
    (kind : MsgKind) (message : MsgState) (rejected : Bool) (make : MsgState → StreamState)
    (leftover : Bytes) :
    withoutPushHistory (messageFinish { connection with receivedPushes := history }
      kind message rejected make leftover) =
    withoutPushHistory (messageFinish { connection with receivedPushes := [] }
      kind message rejected make leftover) := by
  rfl

/-- A live pushed response cannot inherit a previous FIN from another
entry with the same ID. With that independently proved history fact, the
current push check commutes with erasing the history in the comparison. -/
theorem check_push_history_erasure (connection : ConnState) (event : Event) (verdict : Verdict)
    (unended : ∀ push message, verdict.next.2 = .push push message →
      connection.receivedPushes.any (fun old => old.id == push && old.ended) = false) :
    withoutPushHistory (checkPushResult connection event verdict) =
      withoutPushHistory (checkPushResult { connection with receivedPushes := [] } event
        (withoutPushHistory verdict)) := by
  cases next : verdict.next.2 <;> simp only [checkPushResult, withoutPushHistory, next]
  case push push message =>
    rw [unended push message next]
    rfl

theorem checked_verdict_history_independent (connection : ConnState) (history : List PushReception)
    (event : Event) (before after : Verdict)
    (same : withoutPushHistory before = withoutPushHistory after)
    (unended : ∀ push message, before.next.2 = .push push message →
      history.any (fun old => old.id == push && old.ended) = false) :
    withoutPushHistory (checkPushResult { connection with receivedPushes := history } event before) =
      withoutPushHistory (checkPushResult { connection with receivedPushes := [] } event after) := by
  rw [check_push_history_erasure _ _ _ unended]
  rw [check_push_history_erasure (connection := { connection with receivedPushes := [] }) event after
    (by intros; rfl), same]

theorem simple_allowed_history_lift (before after : Verdict) (outcome : Outcome)
    (same : withoutPushHistory after = withoutPushHistory before)
    (noDeferredMay : before.pushMay = [])
    (simple : outcome = .ok ∨ (∃ code, outcome = .connError code) ∨ ∃ code, outcome = .streamError code)
    (allowed : Allowed before outcome) : Allowed after outcome := by
  apply simple_allowed_restore_history after outcome simple
  rw [same]
  exact allowed_without_push_history before outcome noDeferredMay allowed

#print axioms allowed_without_push_history
#print axioms simple_allowed_restore_history
#print axioms message_frame_history_independent
#print axioms decoded_frame_history_independent
#print axioms finish_history_independent
#print axioms check_push_history_erasure
#print axioms checked_verdict_history_independent
#print axioms simple_allowed_history_lift

end Http3Spec
