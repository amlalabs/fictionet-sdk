import Http3EngineSpec.HistoryMessageProtocols

namespace Http3Engine.Refinement

theorem ReceivingHistory.acknowledged {c : Config} {state : Connection}
    {history : List Http3Spec.PushReception} (valid : ReceivingHistory c state history)
    (id : Nat) (sec : Section) :
    ReceivingHistory c (acknowledgedSection state id sec) history := by
  refine ⟨?_, ?_, ?_⟩
  · simpa only [acknowledged_snapshot] using valid.current
  · simpa only [acknowledged_snapshot] using valid.recorded
  · simpa only [acknowledged_streams] using valid.unended

theorem ReceivingHistory.pending {c : Config} {state : Connection}
    {history : List Http3Spec.PushReception} (valid : ReceivingHistory c state history)
    {id : Nat} {row : Stream} (found : state.streams id = some row) (pending : List Pending) :
    ReceivingHistory c (putStream state id { row with pending := pending }) history := by
  refine ⟨?_, ?_, ?_⟩
  · simpa only [pending_snapshot] using valid.current
  · simpa only [pending_snapshot] using valid.recorded
  · intro other push retained present live kind
    by_cases same : other = id
    · subst other
      have equality : retained = { row with pending := pending } := by
        simpa [putStream] using present.symm
      subst retained
      exact valid.unended id push row found live kind
    · exact valid.unended other push retained (by simpa [putStream, same] using present) live kind

theorem MessageCertificates.acknowledged {c : Config} {state : Connection} {id : Nat} {row : Stream}
    (facts : MessageCertificates c state id row) (sec : Section) (bounded : VarInt id) :
    MessageCertificates c (acknowledgedSection state id sec) id row := by
  refine ⟨acknowledged_encoding facts.encoding id sec bounded, ?_, ?_, ?_, ?_, ?_,
    facts.live, facts.message, ?_, ?_, ?_⟩
  · simpa only [ResponseState, acknowledged_streams] using facts.responses
  · simpa only [ReceivingState, acknowledged_streams] using facts.received
  · unfold acknowledgedSection
    split <;> exact facts.context
  · unfold acknowledgedSection
    split <;> exact facts.declarations
  · simpa only [acknowledged_streams] using facts.found
  · simpa only [acknowledged_snapshot] using facts.method
  · simpa only [receivingRejection, acknowledged_snapshot] using facts.rejection
  · simpa only [acknowledged_snapshot] using facts.refreshed

#print axioms ReceivingHistory.acknowledged
#print axioms ReceivingHistory.pending
#print axioms MessageCertificates.acknowledged

end Http3Engine.Refinement
