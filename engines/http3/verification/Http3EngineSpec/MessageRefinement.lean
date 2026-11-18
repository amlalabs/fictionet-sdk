import Http3EngineSpec.MessageSending

/-!
The shared HTTP sender governs engine message transitions, rather than just
individual frame encodings. RFC 9114 sections 4.1 through 4.4 and RFC 9110
sections 6.4.1, 6.5.1 and 8.6.
-/

namespace Http3Engine.Refinement

/-- A header send either starts a response through the shared sender or
advances the existing sender through its trailer transition. -/
def HeadersAllowed (c : Config) (s : Connection) (id : Nat) (fields : List FieldLine) : Prop :=
  ∃ row, s.streams id = some row ∧
    ((∃ status, row.sending.phase = .initial ∧
      (Http3Spec.MessageStream.send c.senderLimits
        (sendContext c row.requestFields row.requestTarget) (.response (requestMethod row) status)
        (c.http.representation row.requestFields fields) {} (.headers fields)).1 =
        .emitted (.headers fields)) ∨
     (row.sending.phase = .body ∧ (advanceSender c row (.headers fields)).1 =
        .emitted (.headers fields)))

theorem headers_allowed {c : Config} {s next : Connection} {id : Nat}
    {fields : List FieldLine} {sec : Section} {overrideLimit : Bool}
    (accepted : sendHeaders c s id fields sec overrideLimit = some next) :
    HeadersAllowed c s id fields := by
  classical
  unfold sendHeaders at accepted
  cases found : s.streams id with
  | none => simp [found] at accepted
  | some row =>
    refine ⟨row, found, ?_⟩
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
              · exact Or.inl ⟨status, rfl, Classical.not_not.mp (by assumption)⟩
      | body =>
        simp only [phase] at accepted
        split at accepted
        · cases accepted
        · split at accepted
          · cases accepted
          · exact Or.inr ⟨rfl, Classical.not_not.mp (by assumption)⟩
      | trailers | finished | abandoned => simp [phase] at accepted

/-- The completed message is checked against shared HTTP semantics for
every body with the recorded length. Body bytes need not be retained. -/
def CompletedMessage (c : Config) (s : Connection) (id : Nat) : Prop :=
  ∃ row, s.streams id = some row ∧ ∀ content : HttpSemantics.Bytes,
    content.length = row.sender.count →
    HttpSemantics.SentMessageValid .http3 (sendContext c row.requestFields row.requestTarget)
      (senderKind c row) (c.http.representation row.requestFields row.sender.headers)
      ⟨Http3Spec.Fields.projectFields row.sender.headers, content,
        Http3Spec.Fields.projectFields row.sender.trailers⟩

/-- The protocol condition on the message operation consumed by a step.
Tunnel DATA is an opaque byte stream after successful CONNECT. -/
def MessageAllowed (c : Config) (s : Connection) : Event → Prop
  | .request _ target fields _ _ =>
    (requestSender c target fields).1 = .emitted (.headers fields)
  | .headers id fields _ _ => HeadersAllowed c s id fields
  | .data id bytes => ∃ row, s.streams id = some row ∧
      (row.tunnel = false → (advanceSender c row (.data bytes)).1 = .emitted (.data bytes))
  | .finishSending id _ => CompletedMessage c s id
  | .promise _ _ fields _ _ =>
    HttpSemantics.SentMessageValid .http3 (sendContext c fields none)
      (.request (Http3Spec.semanticsBytes ((values fields ":method").headD []))) none
      ⟨Http3Spec.Fields.projectFields fields, [], []⟩
  | _ => True

theorem core_message_allowed {c : Config} {s next : Connection} {event : Event}
    (step : CoreStep c s event next) : MessageAllowed c s event := by
  cases step <;> try trivial
  case request valid _ => exact valid.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  case headers valid => exact headers_allowed valid
  case data valid =>
    obtain ⟨row, found, emitted, _⟩ := sendData_summary valid
    exact ⟨row, found, emitted⟩
  case finishSending valid => exact finishSending_shared valid
  case promise valid =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, checked⟩ := valid
    exact (Http3Spec.Message.sendCheck_meaning _ _ _ _ [] []).mp checked

theorem result_message_allowed {c : Config} {s next : Connection} {event : Event}
    (step : Result c s event next) : MessageAllowed c s event := by
  cases step <;> first
    | exact core_message_allowed (by assumption)
    | (subst event; trivial)

/-- Every engine step's application message operation is admitted by the
shared HTTP/3 sender. This statement concerns the consumed application
operation; automatic responses require their own output-side join. -/
theorem step_message_allowed {c : Config} {s next : Connection} {event : Event}
    (step : Step c s event next) : MessageAllowed c s event := by
  rcases step with ⟨_, _, _, _, result, _, _⟩ | ⟨_, _, rfl, _⟩
  · exact result_message_allowed result
  · trivial

#print axioms headers_allowed
#print axioms step_message_allowed

end Http3Engine.Refinement
