import Quic.Witnesses.Fixtures

section

namespace QuicSpec.Satisfiable
open QuicSpec QuicSpec.WireProofs
/-- The rules of `rfc/quic` met at once by the connection of this file:
`satisfiable` and the transport parameters, recovery and connection rules
above. -/
theorem satisfiable_all :
    (PayloadSendOk clientCtx clientSend clientFrames clientPayload ∧
      PayloadAcceptAllowed serverPacket serverRecv clientPayload clientFrames ∧
      FrameResponsesOk clientRecv (.pathChallenge challenge) clientFrames ∧
      Connection.HandshakeDoneSent .server true serverOneRtt) ∧
    (Connection.ParametersSendOk .client false clientScid clientParams ∧
      Connection.ParametersOutcomeOk .server serverIds clientParams none) ∧
    (Recovery.RttUpdateOk true true (Recovery.initialEstimator 333) 30 0 firstEstimate ∧
      Recovery.RttUpdateOk false true firstEstimate 40 5 secondEstimate ∧
      Recovery.LossDeclarationOk 3 (9 / 8 * 30) 100 4 false false ⟨1, 10, true, true, 1200⟩ true) ∧
    (Connection.CryptoBufferOk 4096 ∧
      Connection.IdlePeriodOk (Connection.effectiveIdleTimeout 30000 10000) 100 (some 10000) ∧
      Connection.KeysDiscardedOk .client true false true false false) :=
  ⟨⟨satisfiable.1, satisfiable.2.1, satisfiable.2.2.1, satisfiable.2.2.2.1⟩, params_exchanged,
    ⟨client_recovery_more.1, client_recovery_more.2.1, client_recovery_more.2.2.2.2.1⟩,
    ⟨client_connection.1, client_connection.2.1, client_connection.2.2.1⟩⟩

/-- RFC 9000 7.3: "An endpoint MUST treat the absence of the
initial_source_connection_id transport parameter from either endpoint ...
as a connection error of type TRANSPORT_PARAMETER_ERROR": a client that sends
no parameters, and a server that does not close on that, each break the
rules. -/
theorem do_nothing_fails_params :
    ¬ Connection.ParametersSendOk .client false clientScid [] ∧
    ¬ Connection.ParametersOutcomeOk .server serverIds [] none := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := h.2.2.2.2
    simp [parameterValue] at this
  · simp only [Connection.ParametersOutcomeOk] at h
    exact h _ (.noInitialScid rfl)

end QuicSpec.Satisfiable

end
