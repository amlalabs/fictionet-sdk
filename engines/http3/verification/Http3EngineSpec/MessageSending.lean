import Http3EngineSpec

/-!
Actual engine sends use the bounded shared sender. RFC 9114 sections 4.1,
4.2 and 4.4; RFC 9110 sections 6.4.1, 6.5.1, 8.6 and 9. The count witnesses
below are proof data, not body buffers in an engine stream.
-/

namespace Http3Engine

open Http3Spec.MessageStream

theorem afterSendSection_streams (c : Config) (s : Connection) (id : Nat) (sec : Section) :
    (afterSendSection c s id sec).streams = s.streams := by
  unfold afterSendSection
  split
  · rfl
  · split <;> rfl

theorem sendRequest_summary (c : Config) (s : Connection) (id : Nat) (target : Target)
    (fields : List FieldLine) (sec : Section) :
    (sendRequest c s id target fields sec).streams id =
      some { kind := .request, isLocal := true, sending := { phase := .body }, sender := (requestSender c target fields).2, requestFields := fields, requestTarget := some target } := by
  simp only [sendRequest, emit, afterSendSection_streams, putStream, ite_true]

theorem admitted_request_summary {c : Config} {s : Connection} {id : Nat} {target : Target}
    {fields : List FieldLine} {sec : Section} {overrideLimit : Bool}
    (accepted : CanRequest c s id target fields sec overrideLimit) :
    (requestSender c target fields).2.phase = .content ∧
    (requestSender c target fields).2.headers = fields ∧ (requestSender c target fields).2.count = 0 := by
  rcases accepted with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, shared⟩
  have initialized := sent_initial_headers c.senderLimits (sendContext c fields (some target))
    (.request target.method) none fields shared
  simp [requestSender, initialized]

theorem request_sender_bounded (c : Config) (target : Target) (fields : List FieldLine) :
    (requestSender c target fields).2.Bounded c.senderLimits :=
  send_bounded _ _ _ _ _ (initial_bounded _) _

theorem advance_sender_bounded (c : Config) (r : Stream)
    (bounded : r.sender.Bounded c.senderLimits) (input : Input) :
    (advanceSender c r input).2.Bounded c.senderLimits :=
  send_bounded _ _ _ _ _ bounded _

theorem sendHeaders_rejects_summary {c : Config} {s : Connection} {r : Stream} {id status : Nat}
    {fields : List FieldLine} {sec : Section} {overrideLimit : Bool}
    (found : s.streams id = some r) (initial : r.sending.phase = .initial)
    (parsed : (values fields ":status").head?.bind decimal = some status)
    (refused : (send c.senderLimits (sendContext c r.requestFields r.requestTarget)
      (.response (requestMethod r) status) (c.http.representation r.requestFields fields)
      {} (.headers fields)).1 ≠ .emitted (.headers fields)) :
    sendHeaders c s id fields sec overrideLimit = none := by
  classical
  simp [sendHeaders, found, initial, parsed, refused]

theorem sendData_summary {c : Config} {s next : Connection} {id : Nat} {bytes : Bytes}
    (accepted : sendData c s id bytes = some next) :
    ∃ r, s.streams id = some r ∧
      (r.tunnel = false → (advanceSender c r (.data bytes)).1 = .emitted (.data bytes)) ∧
      next.streams id = some { r with
        sending := { r.sending with content := r.sending.content + bytes.length },
        sender := if r.tunnel then r.sender else (advanceSender c r (.data bytes)).2 } := by
  classical
  cases found : s.streams id with
  | none => simp [sendData, found] at accepted
  | some r =>
    refine ⟨r, rfl, ?_, ?_⟩
    · intro ordinary
      by_contra refused
      simp [sendData, found, ordinary, refused] at accepted
    · simp only [sendData] at accepted
      split at accepted
      · cases accepted
      · simp only [found, bind, Option.bind] at accepted
        split at accepted
        · cases accepted
        · split at accepted
          · cases accepted
          · cases accepted
            simp [emit, putStream]

theorem sent_data_bounded {c : Config} {s next : Connection} {id : Nat} {bytes : Bytes}
    (accepted : sendData c s id bytes = some next)
    (bounded : ∀ r, s.streams id = some r → r.sender.Bounded c.senderLimits) :
    ∃ r, next.streams id = some r ∧ r.sender.Bounded c.senderLimits := by
  obtain ⟨r, found, _, after⟩ := sendData_summary accepted
  refine ⟨_, after, ?_⟩
  change (if r.tunnel then r.sender else (advanceSender c r (.data bytes)).2).Bounded _
  split
  · exact bounded r found
  · exact advance_sender_bounded c r (bounded r found) _

theorem sendData_total {c : Config} {s next : Connection} {r : Stream} {id : Nat} {bytes : Bytes}
    (accepted : sendData c s id bytes = some next) (found : s.streams id = some r) :
    VarInt (r.sending.content + bytes.length) := by
  classical
  by_contra exhausted
  simp [sendData, found, exhausted] at accepted

theorem sent_content_bounded {c : Config} {s next : Connection} {id : Nat} {bytes : Bytes}
    (accepted : sendData c s id bytes = some next) :
    ∃ r, next.streams id = some r ∧ VarInt r.sending.content := by
  obtain ⟨r, found, _, after⟩ := sendData_summary accepted
  exact ⟨_, after, sendData_total accepted found⟩

theorem sendData_count {c : Config} {s next : Connection} {id : Nat} {bytes : Bytes}
    (accepted : sendData c s id bytes = some next) :
    ∃ before after, s.streams id = some before ∧ next.streams id = some after ∧
      after.sender.count = before.sender.count + (if before.tunnel then 0 else bytes.length) ∧
      after.sender.headers = before.sender.headers ∧ after.sender.trailers = before.sender.trailers := by
  obtain ⟨r, found, emitted, after⟩ := sendData_summary accepted
  refine ⟨r, _, found, after, ?_⟩
  cases tunnel : r.tunnel with
  | true => simp
  | false =>
    have shared := sent_data c.senderLimits (sendContext c r.requestFields r.requestTarget)
      (senderKind c r) (c.http.representation r.requestFields r.sender.headers) r.sender bytes
      (emitted tunnel)
    simp only [Bool.false_eq_true, ite_false, advanceSender, shared]
    simp

theorem step_finishSending {c : Config} {before after : Connection} {id : Nat} {expected : Bool}
    (step : Step c before (.finishSending id expected) after) :
    ∃ next, finishSending c before id expected = some next := by
  rcases step with ⟨_, _, _, _, result, _, _⟩ | ⟨_, _, drain, _⟩
  · cases result with
    | core next core => cases core; exact ⟨_, by assumption⟩
    | escalate next _ _ core => cases core; exact ⟨_, by assumption⟩
    | errorResponse next _ _ _ _ _ _ core => cases core; exact ⟨_, by assumption⟩
    | finalInsteadOfContinue next _ _ _ _ _ _ core => cases core; exact ⟨_, by assumption⟩
    | otherOversizedStatus next _ _ _ _ _ _ core => cases core; exact ⟨_, by assumption⟩
    | cancelAfterReset _ _ _ input => cases input
  · cases drain

namespace Interface

theorem Obligations.sent_message {σ : Type} {trust : SetupTrust} {impl : Engine σ}
    (ob : Obligations trust impl) {config : Config} {state next : σ} {id : Nat} {expected : Bool}
    (valid : ConfigValid config) (reachable : impl.Reachable trust config state)
    (taken : impl.step state (.finishSending id expected) = some next) :
    ∃ r, (impl.view state).streams id = some r ∧ ∀ content : HttpSemantics.Bytes,
      content.length = r.sender.count →
      HttpSemantics.SentMessageValid .http3 (sendContext config r.requestFields r.requestTarget)
        (senderKind config r) (config.http.representation r.requestFields r.sender.headers)
        ⟨Http3Spec.Fields.projectFields r.sender.headers, content,
          Http3Spec.Fields.projectFields r.sender.trailers⟩ := by
  have step := ob.stepSound config state _ next valid reachable taken
  obtain ⟨_, finished⟩ := step_finishSending step
  exact finishSending_shared finished

end Interface

namespace SenderExamples

def fields (method : String) : List FieldLine :=
  targetFields method "/" ++ [⟨ascii "content-length", ascii "2", false⟩]

def row : Stream :=
  { kind := .request, isLocal := true, requestFields := fields "POST",
    requestTarget := some (emptyPathTarget "POST"),
    sending := { phase := .body },
    sender := (requestSender Examples.config (emptyPathTarget "POST") (fields "POST")).2 }

def started : Connection := putStream Examples.fresh 0 row
noncomputable def first : Connection := (sendData Examples.config started 0 [1]).getD started
noncomputable def second : Connection := (sendData Examples.config first 0 [2]).getD first

theorem first_ok : sendData Examples.config started 0 [1] = some first := by
  have shared : (advanceSender Examples.config row (.data [1])).1 = .emitted (.data [1]) := by
    decide +kernel
  simp [row, Examples.config, Http3Spec.varintMax, Wire.Varint.max] at shared
  have accepted : ∃ next, sendData Examples.config started 0 [1] = some next := by
    simp [sendData, started, putStream, row, Examples.config, MaySendContent, SendingResponse,
      VarInt, Http3Spec.varintMax, Wire.Varint.max, shared]
  obtain ⟨next, accepted⟩ := accepted
  simp only [first, accepted, Option.getD_some]

def rowOne : Stream :=
  { row with sending := { row.sending with content := 1 }, sender := { row.sender with count := 1 } }

theorem first_row : first.streams 0 = some rowOne := by
  obtain ⟨r, found, emitted, after⟩ := sendData_summary first_ok
  have same : r = row := by simpa [started, putStream] using found.symm
  subst r
  have shared := sent_data Examples.config.senderLimits (sendContext Examples.config row.requestFields row.requestTarget)
    (senderKind Examples.config row) (Examples.config.http.representation row.requestFields row.sender.headers)
    row.sender [1] (emitted rfl)
  simpa only [rowOne, advanceSender, shared, show row.tunnel = false from rfl, Bool.false_eq_true,
    ite_false, show row.sending.content = 0 from rfl, List.length_cons, List.length_nil,
    show row.sender.count = 0 by decide +kernel, Nat.zero_add] using after

example : finishSending Examples.config first 0 false = none := by
  have incomplete : SenderComplete Examples.config rowOne = false := by decide +kernel
  simp [rowOne, row, Examples.config, Http3Spec.varintMax, Wire.Varint.max] at incomplete
  simp [finishSending, first_row, rowOne, row, Examples.config, Http3Spec.varintMax, Wire.Varint.max, incomplete]

example : sendData Examples.config first 0 [2, 3] = none := by
  have refused : (advanceSender Examples.config rowOne (.data [2, 3])).1 ≠ .emitted (.data [2, 3]) := by
    decide +kernel
  simp [rowOne, row, Examples.config, Http3Spec.varintMax, Wire.Varint.max] at refused
  simp [sendData, first_row, rowOne, row, VarInt, Http3Spec.varintMax, Wire.Varint.max,
    MaySendContent, SendingResponse, Examples.config, refused]

theorem second_ok : sendData Examples.config first 0 [2] = some second := by
  have shared : (advanceSender Examples.config rowOne (.data [2])).1 = .emitted (.data [2]) := by
    decide +kernel
  simp [rowOne, row, Examples.config, Http3Spec.varintMax, Wire.Varint.max] at shared
  have accepted : ∃ next, sendData Examples.config first 0 [2] = some next := by
    simp [sendData, first_row, rowOne, row, Examples.config, MaySendContent, SendingResponse,
      VarInt, Http3Spec.varintMax, Wire.Varint.max, shared]
  obtain ⟨next, accepted⟩ := accepted
  simp only [second, accepted, Option.getD_some]

def rowTwo : Stream :=
  { row with sending := { row.sending with content := 2 }, sender := { row.sender with count := 2 } }

theorem second_row : second.streams 0 = some rowTwo := by
  obtain ⟨r, found, emitted, after⟩ := sendData_summary second_ok
  have same : r = rowOne := by simpa only [first_row, Option.some.injEq] using found.symm
  subst r
  have shared := sent_data Examples.config.senderLimits (sendContext Examples.config rowOne.requestFields rowOne.requestTarget)
    (senderKind Examples.config rowOne) (Examples.config.http.representation rowOne.requestFields rowOne.sender.headers)
    rowOne.sender [2] (emitted rfl)
  have updated : (advanceSender Examples.config rowOne (.data [2])).2 =
      { rowOne.sender with count := rowOne.sender.count + 1 } := shared
  simp only [show rowOne.tunnel = false from rfl, Bool.false_eq_true, ite_false, updated] at after
  simpa only [rowOne, rowTwo, show row.sending.content = 0 from rfl,
    show row.tunnel = false from rfl, List.length_cons, List.length_nil, Nat.reduceAdd] using after

example : ∃ next, finishSending Examples.config second 0 false = some next := by
  have complete : SenderComplete Examples.config rowTwo = true := by decide +kernel
  have shared : (advanceSender Examples.config rowTwo .finish).1 = .emitted .finish := by decide +kernel
  simp [rowTwo, row, Examples.config, Http3Spec.varintMax, Wire.Varint.max] at complete shared
  simp [finishSending, second_row, rowTwo, row,
    Examples.config, Http3Spec.varintMax, Wire.Varint.max, complete, shared]

example : (requestSender Examples.config (emptyPathTarget "POST") (fields "POST")).1 =
    .emitted (.headers (fields "POST")) := by decide +kernel

example : (requestSender Examples.config (emptyPathTarget "TRACE") (fields "TRACE")).1 =
    .emitted (.headers (fields "TRACE")) := by decide +kernel

example : (advanceSender Examples.config
    { row with requestFields := fields "TRACE", requestTarget := some (emptyPathTarget "TRACE"), sender := (requestSender Examples.config (emptyPathTarget "TRACE") (fields "TRACE")).2 }
    (.data [1])).1 = .refused .malformed := by decide +kernel

example : (requestSender { Examples.config with senderLimits := ⟨0, 0⟩ }
    (emptyPathTarget "POST") (fields "POST")).1 = .refused .capacity := by decide +kernel

def headFields : List FieldLine := statusFields 200 ++ [⟨ascii "content-length", ascii "2", false⟩]
def headRequest : Stream :=
  { kind := .request, isLocal := false, requestFields := targetFields "HEAD" "/" }

example : sendHeaders { Examples.config with role := .server }
    (putStream Examples.started 0 headRequest) 0 headFields (literalSection headFields) true = none := by
  apply sendHeaders_rejects_summary (r := headRequest) (status := 200)
  · simp [putStream]
  · rfl
  · decide +kernel
  · decide +kernel

example : (send Examples.config.senderLimits
    (sendContext Examples.config headRequest.requestFields none)
    (.response (requestMethod headRequest) 200) (some 2) {} (.headers headFields)).1 =
      .emitted (.headers headFields) := by decide +kernel

example : (send Examples.config.senderLimits
    (sendContext Examples.config headRequest.requestFields none)
    (.response (requestMethod headRequest) 200) (some 3) {} (.headers headFields)).1 =
      .refused .malformed := by decide +kernel

end SenderExamples

#print axioms request_sender_bounded
#print axioms admitted_request_summary
#print axioms advance_sender_bounded
#print axioms sendData_summary
#print axioms sent_data_bounded
#print axioms sendData_count
#print axioms sent_content_bounded
#print axioms sendHeaders_rejects_summary
#print axioms Interface.Obligations.sent_message
#print axioms finishSending_shared
#print axioms completeResponse_shared

end Http3Engine
