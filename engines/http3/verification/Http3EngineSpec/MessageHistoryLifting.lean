import Http3EngineSpec.HistoryVerdictLifting

namespace Http3Spec

set_option maxHeartbeats 800000

def MessageState : StreamState → Prop
  | .request _ _ _ | .response _ | .push _ _ => True
  | _ => False

def MessageInput : Event → Prop
  | .frame _ _ | .decodedFrame _ _ _ | .finish _ => True
  | _ => False

def NotPromiseInput : Event → Prop
  | .frame raw _ | .decodedFrame raw _ _ =>
      ∀ push block, (checkPayload raw).frame ≠ some (.pushPromise push block)
  | _ => True

def messagePushId : StreamState → Option Nat
  | .push id _ => some id
  | _ => none

theorem message_step_push_id (connection : ConnState) (stream : StreamState) (event : Event)
    (source : MessageState stream) (input : MessageInput event) :
    messagePushId (streamStep connection stream event).next.2 = messagePushId stream := by
  cases stream <;> simp only [MessageState] at source
  all_goals cases event <;> simp only [MessageInput] at input
  all_goals rfl

theorem message_stream_history_independent (connection : ConnState) (history : List PushReception)
    (stream : StreamState) (event : Event) (source : MessageState stream) (input : MessageInput event)
    (notPromise : NotPromiseInput event) :
    withoutPushHistory (streamStep { connection with receivedPushes := history } stream event) =
      withoutPushHistory (streamStep { connection with receivedPushes := [] } stream event) := by
  cases stream <;> simp only [MessageState] at source
  all_goals cases event <;> simp only [MessageInput] at input
  all_goals first
    | exact message_frame_history_independent connection history _ _ _ _ _ _ notPromise
    | exact decoded_frame_history_independent connection history _ _ _ _ _ _ _ notPromise
    | exact finish_history_independent connection history _ _ _ _ _

theorem message_frame_no_push_may (connection : ConnState)
    (kind : MsgKind) (message : MsgState) (rejected : Bool) (make : MsgState → StreamState)
    (raw : RawFrame) (fields : FieldList)
    (notPromise : ∀ push block, (checkPayload raw).frame ≠ some (.pushPromise push block)) :
    (messageFrame connection kind message rejected make raw fields).pushMay = [] := by
  cases parsed : (checkPayload raw).frame with
  | none => cases kind <;> simp only [messageFrame, parsed, List.flatMap_nil]
  | some frame =>
    cases frame
    case pushPromise push block => exact False.elim (notPromise push block parsed)
    all_goals cases kind <;> simp only [messageFrame, parsed, List.flatMap_nil]

theorem decoded_frame_no_push_may (connection : ConnState)
    (kind : MsgKind) (message : MsgState) (rejected : Bool) (make : MsgState → StreamState)
    (raw : RawFrame) (fields : List Qpack.FieldLine) (recover : Bool)
    (notPromise : ∀ push block, (checkPayload raw).frame ≠ some (.pushPromise push block)) :
    (decodedMessageFrame connection kind message rejected make raw fields recover).pushMay = [] := by
  cases parsed : (checkPayload raw).frame with
  | none => cases kind <;> simp only [decodedMessageFrame, parsed, List.flatMap_nil]
  | some frame =>
    cases frame
    case pushPromise push block => exact False.elim (notPromise push block parsed)
    all_goals cases kind <;> simp only [decodedMessageFrame, parsed, List.flatMap_nil]

theorem message_stream_no_push_may (connection : ConnState) (stream : StreamState) (event : Event)
    (source : MessageState stream) (input : MessageInput event) (notPromise : NotPromiseInput event) :
    (streamStep connection stream event).pushMay = [] := by
  cases stream <;> simp only [MessageState] at source
  all_goals
    cases event with
    | frame raw fields => exact message_frame_no_push_may connection _ _ _ _ raw fields notPromise
    | decodedFrame raw fields recover => exact decoded_frame_no_push_may connection _ _ _ _ raw fields recover notPromise
    | finish bytes => rfl
    | _ => cases input

theorem refresh_stream_history_independent (connection : ConnState) (history : List PushReception)
    (stream : StreamState) :
    refreshStream { connection with receivedPushes := history } stream = refreshStream connection stream := by
  cases stream <;> rfl

theorem check_push_result_push_may (connection : ConnState) (event : Event) (verdict : Verdict) :
    (checkPushResult connection event verdict).pushMay = verdict.pushMay := by
  unfold checkPushResult
  split <;> rfl

def rejectionContext (connection : ConnState) (stream : StreamState) (verdict : Verdict) : Verdict :=
  { verdict with
    rejectRole := connection.role
    rejectProcessed := match stream with
      | .request sid _ _ => connection.processedRequests.contains sid
      | _ => false
    rejectAsked := match stream with
      | .response message => message.peerAskedRejected
      | _ => stream.askedRejected
    rejectSite := .resetStream stream.kind }

theorem rejection_context_history_independent (connection : ConnState) (history : List PushReception)
    (stream : StreamState) (before after : Verdict)
    (same : withoutPushHistory before = withoutPushHistory after) :
    withoutPushHistory (rejectionContext { connection with receivedPushes := history } stream before) =
      withoutPushHistory (rejectionContext { connection with receivedPushes := [] } stream after) := by
  simpa only [rejectionContext, withoutPushHistory] using
    congrArg (rejectionContext connection stream) same

/-- Restore all retained response history to an actual complete HTTP
message step. A non-promise frame or FIN consults only its own push's ended
flag; the live-row history invariant supplies that flag's absence. -/
theorem message_step_history_allowed (connection : ConnState) (history : List PushReception)
    (stream : StreamState) (event : Event) (outcome : Outcome)
    (source : MessageState stream) (input : MessageInput event) (notPromise : NotPromiseInput event)
    (refreshed : refreshStream connection stream = stream)
    (unended : ∀ push, messagePushId stream = some push →
      history.any (fun old => old.id == push && old.ended) = false)
    (simple : outcome = .ok ∨ (∃ code, outcome = .connError code) ∨ ∃ code, outcome = .streamError code)
    (allowed : Allowed (step { connection with receivedPushes := [] } stream event) outcome) :
    Allowed (step { connection with receivedPushes := history } stream event) outcome := by
  have checked : CheckedStreamEvent event := by
    cases event <;> simp only [MessageInput] at input
    all_goals trivial
  have expansion (history : List PushReception) :
      step { connection with receivedPushes := history } stream event =
        checkPushResult { connection with receivedPushes := history } event
          (rejectionContext { connection with receivedPushes := history } stream
            (streamStep { connection with receivedPushes := history } stream event)) := by
    rw [step_checked_stream _ _ _ checked, refresh_stream_history_independent, refreshed]
    rfl
  have base := message_stream_history_independent connection history stream event source input notPromise
  have context := rejection_context_history_independent connection history stream _ _ base
  have nextUnended : ∀ push message,
      (rejectionContext { connection with receivedPushes := history } stream
        (streamStep { connection with receivedPushes := history } stream event)).next.2 = .push push message →
      history.any (fun old => old.id == push && old.ended) = false := by
    intro push message next
    have identity := message_step_push_id { connection with receivedPushes := history } stream event source input
    change (streamStep { connection with receivedPushes := history } stream event).next.2 = .push push message at next
    rw [next] at identity
    exact unended push identity.symm
  apply simple_allowed_history_lift (step { connection with receivedPushes := [] } stream event)
    (step { connection with receivedPushes := history } stream event) outcome
  · rw [expansion history, expansion []]
    exact checked_verdict_history_independent connection history event _ _ context nextUnended
  · rw [expansion [], check_push_result_push_may]
    exact message_stream_no_push_may _ stream event source input notPromise
  · exact simple
  · exact allowed

#print axioms message_step_push_id
#print axioms message_stream_history_independent
#print axioms message_stream_no_push_may
#print axioms refresh_stream_history_independent
#print axioms rejection_context_history_independent
#print axioms message_step_history_allowed

end Http3Spec
