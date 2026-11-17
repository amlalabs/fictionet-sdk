import Http3EngineSpec

namespace Http3Engine.Refinement

theorem peer_open_provenance (c : Config) (state : Connection) (id : Nat)
    (provider : ProviderPeerStream c id) (fresh : ProviderFreshStream state id) :
    ¬ (state.streams id ≠ none ∨ ¬ VarInt id ∨
      id % 2 = (if c.role = .client then 0 else 1)) := by
  rcases provider with ⟨bound, origin⟩
  unfold ProviderStreamId at bound
  unfold ProviderFreshStream at fresh
  cases role : c.role <;> simp_all

theorem peerOpen_uni (c : Config) (state : Connection) (id : Nat)
    (connection : Http3Spec.ConnState)
    (provider : ProviderPeerStream c id) (fresh : ProviderFreshStream state id)
    (unidirectional : 2 ≤ id % 4) :
    peerOpen c state id =
      putStream state id { kind := .prefix, isLocal := false, sendingOpen := false } ∧
    (Http3Spec.streamStep connection .fresh .newUni).must = [] ∧
    (Http3Spec.streamStep connection .fresh .newUni).next = (connection, .awaitingType) := by
  have first := peer_open_provenance c state id provider fresh
  have notZero : id % 4 ≠ 0 := by omega
  have notOne : id % 4 ≠ 1 := by omega
  simp [peerOpen, first, notZero, notOne, Http3Spec.streamStep]

theorem peerOpen_server_bidi (c : Config) (state : Connection) (id : Nat)
    (connection : Http3Spec.ConnState)
    (provider : ProviderPeerStream c id) (_fresh : ProviderFreshStream state id)
    (serverBidi : id % 4 = 1) (role : connection.role = c.role) :
    peerOpen c state id = connectionError state .streamCreation ∧
    Http3Spec.Err.conn .streamCreationError ∈
      (Http3Spec.streamStep connection .fresh (.newBidi id)).must := by
  have client : c.role = .client := by
    have origin := provider.2
    cases endpoint : c.role <;> simp_all
    omega
  simp [peerOpen, serverBidi, Http3Spec.streamStep, role, client,
    Http3Spec.isServerBidi, Http3Spec.errIf]

theorem peerOpen_client_bidi (c : Config) (state : Connection) (id : Nat)
    (connection : Http3Spec.ConnState)
    (provider : ProviderPeerStream c id) (fresh : ProviderFreshStream state id)
    (clientBidi : id % 4 = 0) (role : connection.role = c.role)
    (goaway : connection.sentGoaway = state.sentGoaway) :
    peerOpen c state id =
      (if Http3Spec.goawayCovers connection.sentGoaway id then
        cancelStream c (putStream state id { kind := .request, isLocal := false })
          id .requestRejected true
       else putStream state id { kind := .request, isLocal := false }) ∧
    (Http3Spec.streamStep connection .fresh (.newBidi id)).must = [] ∧
    (Http3Spec.streamStep connection .fresh (.newBidi id)).mustReject =
      Http3Spec.goawayCovers state.sentGoaway id ∧
    (Http3Spec.streamStep connection .fresh (.newBidi id)).next =
      (connection, .request id {} false) := by
  classical
  have first := peer_open_provenance c state id provider fresh
  have server : c.role = .server := by
    have origin := provider.2
    cases endpoint : c.role <;> simp_all
    omega
  unfold peerOpen
  rw [ite_eq_right first]
  simp only [clientBidi, Nat.zero_ne_one, ↓reduceIte,
    Http3Spec.streamStep, role, server, Http3Spec.isClientBidi, beq_self_eq_true,
    goaway, and_true]
  cases gone : state.sentGoaway <;> simp [Http3Spec.goawayCovers]

#print axioms peer_open_provenance
#print axioms peerOpen_uni
#print axioms peerOpen_server_bidi
#print axioms peerOpen_client_bidi

end Http3Engine.Refinement
