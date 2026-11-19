import Http3EngineSpec.PeerOpenRefinement
import Http3EngineSpec.ProtocolStepLifting

namespace Http3Engine.Refinement

inductive OpenProtocolRefines (c : Config) (state : Connection) (id : Nat) : Connection → Prop where
  | unidirectional (direction : 2 ≤ id % 4)
      (allowed : Http3Spec.Allowed (Http3Spec.step (promiseSnapshot c state) .fresh .newUni) .ok) :
      OpenProtocolRefines c state id
        (putStream state id { kind := .prefix, isLocal := false, sendingOpen := false })
  | prohibited (direction : id % 4 = 1)
      (allowed : Http3Spec.Allowed (Http3Spec.step (promiseSnapshot c state) .fresh (.newBidi id))
        (.connError .streamCreationError)) :
      OpenProtocolRefines c state id (connectionError state .streamCreation)
  | request (direction : id % 4 = 0)
      (allowed : Http3Spec.Allowed (Http3Spec.step (promiseSnapshot c state) .fresh (.newBidi id)) .ok) :
      OpenProtocolRefines c state id (putStream state id { kind := .request, isLocal := false })
  | rejected (direction : id % 4 = 0)
      (allowed : Http3Spec.Allowed (Http3Spec.step (promiseSnapshot c state) .fresh (.newBidi id))
        (.reject (some Error.requestRejected.code))) :
      OpenProtocolRefines c state id
        (cancelStream c (putStream state id { kind := .request, isLocal := false }) id .requestRejected true)

/-- QUIC provenance is numeric initiator/direction information and fresh
allocation, not a protocol-acceptance assumption. A fresh request at or
above GOAWAY is rejected using the protocol's actual cancellation rule. -/
theorem peer_open_protocol_refines (c : Config) (state : Connection) (id : Nat)
    (provider : ProviderPeerStream c id) (fresh : ProviderFreshStream state id) :
    OpenProtocolRefines c state id (peerOpen c state id) := by
  by_cases uni : 2 ≤ id % 4
  · rw [(peerOpen_uni c state id (promiseSnapshot c state) provider fresh uni).1]
    apply OpenProtocolRefines.unidirectional uni
    rw [Http3Spec.step_checked_stream _ _ .newUni trivial]
    simp [Http3Spec.refreshStream, Http3Spec.checkedStreamStep, Http3Spec.checkPushResult,
      Http3Spec.streamStep, Http3Spec.Allowed]
  · by_cases serverBidi : id % 4 = 1
    · rw [(peerOpen_server_bidi c state id (promiseSnapshot c state) provider fresh serverBidi rfl).1]
      apply OpenProtocolRefines.prohibited serverBidi
      rw [Http3Spec.step_checked_stream _ _ (.newBidi id) trivial]
      apply Http3Spec.checked_stream_connection
      exact Or.inl (List.mem_append_left _
        (peerOpen_server_bidi c state id (promiseSnapshot c state) provider fresh serverBidi rfl).2)
    · have clientBidi : id % 4 = 0 := by omega
      have server : c.role = .server := by
        have parity := provider.2
        cases role : c.role <;> simp_all
        omega
      obtain ⟨effect, _, _, _⟩ := peerOpen_client_bidi c state id (promiseSnapshot c state)
        provider fresh clientBidi rfl rfl
      rw [effect]
      split
      · rename_i covered
        apply OpenProtocolRefines.rejected clientBidi
        rw [Http3Spec.step_checked_stream _ _ (.newBidi id) trivial]
        simp [Http3Spec.refreshStream, Http3Spec.checkedStreamStep, Http3Spec.checkPushResult,
          Http3Spec.streamStep, promiseSnapshot, server, Http3Spec.isClientBidi, clientBidi,
          Http3Spec.Allowed, Error.code, Http3Spec.knownErrorCode, Http3Spec.CanSendCode,
          Http3Spec.StreamState.kind, Http3Spec.H3Error.code, Http3Spec.varintMax, Wire.Varint.max]
      · rename_i uncovered
        apply OpenProtocolRefines.request clientBidi
        rw [Http3Spec.step_checked_stream _ _ (.newBidi id) trivial]
        have clear : Http3Spec.goawayCovers state.sentGoaway id = false := by
          simpa only [promiseSnapshot, Bool.not_eq_true] using uncovered
        simp [Http3Spec.refreshStream, Http3Spec.checkedStreamStep, Http3Spec.checkPushResult,
          Http3Spec.streamStep, promiseSnapshot, server, Http3Spec.isClientBidi, clientBidi,
          Http3Spec.Allowed, clear]

#print axioms peer_open_protocol_refines

end Http3Engine.Refinement
