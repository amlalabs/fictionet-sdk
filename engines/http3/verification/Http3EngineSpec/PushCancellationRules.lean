import Http3EngineSpec.ProtocolState

namespace Http3Spec

/-- RFC 9114 sections 4.6 and 7.2.3 permit a client to decline a promised
resource. Before its push stream arrives it uses CANCEL_PUSH; after stream
arrival it can abort reading with H3_REQUEST_CANCELLED. This permission is
about the promised resource. Sending a control frame still requires the
independent control-stream lifecycle rules in CanSendControlFrame. -/
def ClientMayCancelPush (connection : ConnState) (push : Nat) : Prop :=
  connection.role = .client ∧ push ≤ varintMax ∧ beyondMaxPushId connection.maxPushId push = false ∧
    ∃ fields, (push, fields) ∈ connection.promised

theorem client_push_stop_code :
    CanSendCode .client (.stopSending .push) false false .requestCancelled := by
  simp [CanSendCode]

#print axioms ClientMayCancelPush
#print axioms client_push_stop_code

end Http3Spec
