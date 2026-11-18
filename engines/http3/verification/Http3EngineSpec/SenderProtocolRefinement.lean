import Http3EngineSpec.MessageRefinement

namespace Http3Engine.Refinement

open Classical

/-- The retained sender is the actual successor returned by the shared
HTTP/3 message machine. Informational responses use a separate message and
preserve the final-response sender; tunnel DATA preserves the HTTP sender. -/
def HeadersSenderRefines (c : Config) (before after : Connection) (id : Nat)
    (fields : List FieldLine) : Prop :=
  ∃ row next, before.streams id = some row ∧ after.streams id = some next ∧
    ((∃ status, row.sending.phase = .initial ∧
      (values fields ":status").head?.bind decimal = some status ∧
      (Http3Spec.MessageStream.send c.senderLimits (sendContext c row.requestFields row.requestTarget)
        (.response (requestMethod row) status) (c.http.representation row.requestFields fields)
        {} (.headers fields)).1 = .emitted (.headers fields) ∧
      next.sender = if 200 ≤ status then
        (Http3Spec.MessageStream.send c.senderLimits (sendContext c row.requestFields row.requestTarget)
          (.response (requestMethod row) status) (c.http.representation row.requestFields fields)
          {} (.headers fields)).2 else row.sender) ∨
     (row.sending.phase = .body ∧ (advanceSender c row (.headers fields)).1 = .emitted (.headers fields) ∧
       next.sender = (advanceSender c row (.headers fields)).2))

theorem send_headers_sender_refines {c : Config} {before after : Connection} {id : Nat}
    {fields : List FieldLine} {sec : Section} {overrideLimit : Bool}
    (accepted : sendHeaders c before id fields sec overrideLimit = some after) :
    HeadersSenderRefines c before after id fields := by
  unfold sendHeaders at accepted
  cases found : before.streams id with
  | none => simp [found] at accepted
  | some row =>
    simp only [found, Option.bind_eq_bind, Option.bind_some] at accepted
    split at accepted
    · cases accepted
    · cases phase : row.sending.phase with
      | initial =>
        simp only [phase] at accepted
        split at accepted
        · cases accepted
        · cases parsed : (values fields ":status").head?.bind decimal with
          | none => simp [parsed] at accepted
          | some status =>
            simp only [parsed, Option.bind_some] at accepted
            split at accepted
            · cases accepted
            · split at accepted
              · cases accepted
              · rename_i shared
                cases accepted
                refine ⟨row, { row with
                  sending := if 200 ≤ status then { row.sending with phase := .body, status := some status } else row.sending
                  sender := if 200 ≤ status then
                    (Http3Spec.MessageStream.send c.senderLimits (sendContext c row.requestFields row.requestTarget)
                      (.response (requestMethod row) status) (c.http.representation row.requestFields fields)
                      {} (.headers fields)).2 else row.sender
                  tunnel := row.tunnel || decide (SuccessfulConnect row status) }, found, ?_, ?_⟩
                · simp [emit, afterSendSection_streams, putStream]
                · exact Or.inl ⟨status, phase, parsed, Classical.not_not.mp shared, rfl⟩
      | body =>
        simp only [phase] at accepted
        split at accepted
        · cases accepted
        · split at accepted
          · cases accepted
          · rename_i shared
            cases accepted
            refine ⟨row, { row with
              sending := { row.sending with phase := .trailers }
              sender := (advanceSender c row (.headers fields)).2 }, found, ?_, ?_⟩
            · simp [emit, afterSendSection_streams, putStream]
            · exact Or.inr ⟨phase, Classical.not_not.mp shared, rfl⟩
      | trailers | finished | abandoned => simp [phase] at accepted

def FinishSenderRefines (c : Config) (before after : Connection) (id : Nat) : Prop :=
  ∃ row next, before.streams id = some row ∧ after.streams id = some next ∧
    (advanceSender c row .finish).1 = .emitted .finish ∧
    next.sender = (advanceSender c row .finish).2 ∧ next.sendingOpen = false ∧
    ∀ content : HttpSemantics.Bytes, content.length = row.sender.count →
      HttpSemantics.SentMessageValid .http3 (sendContext c row.requestFields row.requestTarget)
        (senderKind c row) (c.http.representation row.requestFields row.sender.headers)
        ⟨Http3Spec.Fields.projectFields row.sender.headers, content,
          Http3Spec.Fields.projectFields row.sender.trailers⟩

theorem finish_sender_refines {c : Config} {before after : Connection} {id : Nat} {expected : Bool}
    (accepted : finishSending c before id expected = some after) :
    FinishSenderRefines c before after id := by
  obtain ⟨row, found, message⟩ := finishSending_shared accepted
  have shared : (advanceSender c row .finish).1 = .emitted .finish := by
    by_contra refused
    simp [finishSending, found, refused] at accepted
  unfold finishSending at accepted
  simp only [found, Option.bind_eq_bind, Option.bind_some] at accepted
  split at accepted
  · cases accepted
  · cases accepted
    refine ⟨row, { row with
      sendingOpen := false
      sender := (advanceSender c row .finish).2
      sending := { row.sending with phase := .finished, complete := true } }, found, ?_, ?_⟩
    · cases row.kind <;> dsimp only [emit]
      all_goals try { simp only [putStream, ite_true] }
      split <;> (try dsimp only [putPush]) <;> simp only [putStream, ite_true]
    · exact ⟨shared, rfl, rfl, message⟩

/-- Application message events update the very shared sender whose rules
admitted the operation; the conclusion also checks complete FIN messages. -/
def LocalMessageRefines (c : Config) (before : Connection) (event : Event) (after : Connection) : Prop :=
  match event with
  | .request id target fields _ _ =>
    (requestSender c target fields).1 = .emitted (.headers fields) ∧
    ∃ row, after.streams id = some row ∧ row.sender = (requestSender c target fields).2
  | .headers id fields _ _ => HeadersSenderRefines c before after id fields
  | .data id bytes => ∃ row next, before.streams id = some row ∧ after.streams id = some next ∧
      (row.tunnel = false → (advanceSender c row (.data bytes)).1 = .emitted (.data bytes)) ∧
      next.sender = if row.tunnel then row.sender else (advanceSender c row (.data bytes)).2
  | .finishSending id _ => FinishSenderRefines c before after id
  | .promise _ _ _ _ _ => MessageAllowed c before event
  | _ => True

theorem core_local_message_refines {c : Config} {before after : Connection} {event : Event}
    (step : CoreStep c before event after) : LocalMessageRefines c before event after := by
  have allowed := core_message_allowed step
  cases step <;> try trivial
  case request id target fields sec overrideLimit valid _ =>
    refine ⟨allowed, {
      kind := .request, isLocal := true, sending := { phase := .body }
      sender := (requestSender c target fields).2, requestFields := fields, requestTarget := some target }, ?_, ?_⟩
    · simp [sendRequest, emit, afterSendSection_streams, putStream]
    · rfl
  case headers id fields sec overrideLimit valid => exact send_headers_sender_refines valid
  case data id bytes valid =>
    obtain ⟨row, found, emitted, next⟩ := sendData_summary valid
    exact ⟨row, _, found, next, emitted, rfl⟩
  case finishSending id expected valid => exact finish_sender_refines valid

#print axioms send_headers_sender_refines
#print axioms finish_sender_refines
#print axioms core_local_message_refines

end Http3Engine.Refinement
