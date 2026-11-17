import Http3EngineSpec.MessageRefinement

/-! Generated status sections and optional replacement responses have
shared HTTP meaning. A replacement field list is an actual sender submission:
receiving grammar alone cannot authorize its repeated fields or descriptive
Content-Length (RFC 9110 sections 5.2 and 8.6; RFC 9114 sections 4.1 and 4.2). -/

namespace Http3Engine.Refinement

/-- The engine's fixed status-only response uses no extension fields,
trailers, target information or application representation metadata. -/
def statusContext : HttpSemantics.SendContext :=
  { listBased := fun _ => false, extraConnection := fun _ => false
    endToEnd := fun _ => false, peerHttp10 := false, otherMandatory := fun _ => false
    trailerPermitted := fun _ => false, contentTypeValid := fun _ => false
    sensitive := fun _ => false
    target := ⟨[], [], none, [], .direct⟩ }

theorem status_message_valid (method : HttpSemantics.Bytes) (status : Nat)
    (generated : status = 100 ∨ status = 431) :
    HttpSemantics.SentMessageValid .http3 statusContext (.response method status) none
      ⟨Http3Spec.Fields.projectFields (statusFields status), [], []⟩ := by
  have noLength : HttpSemantics.contentLength .http3
      (Http3Spec.Fields.projectFields (statusFields status)) = .absent := by
    rcases generated with rfl | rfl <;> decide +kernel
  apply (Http3Spec.Message.sendCheck_meaning _ _ _ _ _ _).mp
  rcases generated with rfl | rfl
  all_goals
    simp [Http3Spec.Message.sendCheck, Http3Spec.Message.structuralCheck,
      Http3Spec.Message.contentCheck, Http3Spec.Message.lengthCheck,
      Http3Spec.Message.transferCheck, Http3Spec.Message.countCheck,
      HttpSemantics.contentPermitted, HttpSemantics.lengthApplies,
      HttpSemantics.informational, HttpSemantics.successful, noLength]
  all_goals decide +kernel

/-- This check is used at optional-response admission, including HEAD's
representation rule. It covers the complete empty response, not only HEADERS. -/
theorem checked_empty_response {c : Config} {row : Stream} {fields : List FieldLine} {status : Nat}
    (checked : Http3Spec.Message.sendCheck (sendContext c row.requestFields row.requestTarget)
      (.response (requestMethod row) status) (c.http.representation row.requestFields fields)
      (Http3Spec.Fields.projectFields fields) 0 [] = true) :
    HttpSemantics.SentMessageValid .http3 (sendContext c row.requestFields row.requestTarget)
      (.response (requestMethod row) status) (c.http.representation row.requestFields fields)
      ⟨Http3Spec.Fields.projectFields fields, [], []⟩ :=
  (Http3Spec.Message.sendCheck_meaning _ _ _ _ [] []).mp checked

/-- PUSH_PROMISE is a complete bodyless request, so local admission uses
the same shared sender semantics as an ordinary request. -/
theorem promised_message_valid {c : Config} {state : Connection} {parent push : Nat}
    {fields : List FieldLine} {sec : Section} {overrideLimit : Bool}
    (accepted : CanPromise c state parent push fields sec overrideLimit) :
    HttpSemantics.SentMessageValid .http3 (sendContext c fields none)
      (.request (Http3Spec.semanticsBytes ((values fields ":method").headD []))) none
      ⟨Http3Spec.Fields.projectFields fields, [], []⟩ := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, checked⟩ := accepted
  exact (Http3Spec.Message.sendCheck_meaning _ _ _ _ [] []).mp checked

#print axioms status_message_valid
#print axioms checked_empty_response
#print axioms promised_message_valid

end Http3Engine.Refinement
