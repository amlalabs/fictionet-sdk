import Http3EngineSpec.AutomaticMessages

namespace Http3Engine.Refinement

/-- A STOP_SENDING carrying H3_MESSAGE_ERROR does produce the RESET command
that the old output-only test mistook for a malformed received request.
The receive-event guard excludes that concrete case. -/
theorem stopped_request_is_not_message_fault (c : Config) (state : Connection)
    (id : Nat) (row : Stream) (found : state.streams id = some row)
    (server : c.role = .server) (request : row.kind = .request)
    (sending : row.sendingOpen = true) (http : row.tunnel = false) :
    DetectedStreamError state (receiveStop c state id .message) id .message ∧
      ¬ MessageReceiveEvent (.stop id .message) id := by
  have known : Http3Spec.knownErrorCode 0x10e = some .messageError := by decide
  have meaning : peerCode c row .message = .message := by
    simp [peerCode, Error.code, Http3Spec.H3Error.code, Http3Spec.codeMeanings, known,
      Http3Spec.unexpectedCode, Http3Spec.expectedCode, Http3Spec.CodeSite.onMessage,
      request, Error.ofHttpError]
  constructor
  · refine ⟨[.reset id .message], ?_, Or.inl (by simp)⟩
    simp [receiveStop, found, request, meaning, sending, http, server, emit, putStream]
  · simp [MessageReceiveEvent]

/-- Even an ordinary locally admitted 431 is an application send, so it
cannot trigger the received-header-size replacement alternative. -/
theorem sent_headers_are_not_receive_errors (id target : Nat) (fields : List FieldLine)
    (sec : Section) (overrideLimit : Bool) :
    ¬ MessageReceiveEvent (.headers id fields sec overrideLimit) target := by
  simp [MessageReceiveEvent]

#print axioms stopped_request_is_not_message_fault
#print axioms sent_headers_are_not_receive_errors

end Http3Engine.Refinement
