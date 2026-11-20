import Http3EngineSpec.ControlFrameSending

/-! The engine's admissions meet the protocol's recommendations and the rules
whose facts come from other layers (`Http3Spec`, section 9a of the protocol
state rules). RFC 9114 sections 3.1, 3.2, 4.1, 4.1.1, 4.4, 5.2, 6.1, 6.2,
6.2.3 and 10.9; RFC 9204 section 7.4. -/

namespace Http3Engine.Refinement

/-- RFC 9114 sections 6.1 and 6.2: a valid configuration grants the peer the
three unidirectional streams, and the recommended request streams and
flow-control credit. -/
theorem config_transport_recommended {c : Config} (valid : ConfigValid c) :
    Http3Spec.TransportParamsOk c.maxUnidirectional ∧
    Http3Spec.TransportParamsRecommended c.role c.maxBidirectional c.bidirectionalCredit
      c.unidirectionalCredit := by
  unfold Http3Spec.TransportParamsOk Http3Spec.TransportParamsRecommended
  exact ⟨valid.2.2.1, valid.2.2.2.2.1, valid.2.2.2.1⟩

/-- RFC 9114 sections 3.1 and 3.2: a client start on a network setup has a
verified certificate before any origin is used, and indicated the target
host. -/
theorem negotiated_client_connection {c : Config} {n : Negotiated} {facts : NetworkSetup}
    (valid : NegotiatedValid c n) (network : n.origin = .network facts)
    (client : c.role = .client) :
    Http3Spec.ClientConnectionOk
      ⟨facts.certificateVerified, facts.domainTarget, facts.sniSent,
        facts.alternativeHostIndication⟩ true := by
  have origin := valid.1
  simp only [network] at origin
  obtain ⟨verified, host⟩ := origin.2.2.2.2 client
  unfold Http3Spec.ClientConnectionOk
  exact ⟨fun _ => verified, host⟩

/-- RFC 9114 section 10.9: early data is attempted only with the replay
mitigations applied. -/
theorem negotiated_replay {c : Config} {n : Negotiated} (valid : NegotiatedValid c n) :
    Http3Spec.ZeroRttReplayOk n.earlyAttempted n.replayMitigationsApplied := by
  unfold Http3Spec.ZeroRttReplayOk
  exact valid.2.2.1

/-- RFC 9114 section 4.1.1: every admitted request cancellation uses the
recommended code for its role and processing state. -/
theorem cancel_code_recommended {c : Config} {r : Stream} {error : Error}
    (admitted : CanCancelRequest c r error) :
    Http3Spec.CancelCodeRecommended c.role r.processed r.peerAskedRejected error.code := by
  obtain ⟨_, choice⟩ := admitted
  unfold Http3Spec.CancelCodeRecommended
  cases role : c.role
  · simp only [role, reduceCtorEq, ite_false] at choice
    rcases choice with rfl | ⟨asked, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨asked, rfl⟩
  · simp only [role, ite_true] at choice
    cases processed : r.processed
    · simp only [processed, Bool.false_eq_true, ite_false] at choice ⊢
      rw [choice]
      rfl
    · simp only [processed, ite_true] at choice ⊢
      rw [choice]
      rfl

/-- RFC 9114 section 4.1: `stopReading` asks the client to stop sending with
H3_NO_ERROR, the recommended code. -/
theorem stop_reading_code_recommended :
    Http3Spec.RequestStopCodeRecommended Error.noError.code := by
  unfold Http3Spec.RequestStopCodeRecommended
  rfl

/-- RFC 9114 section 5.2: `CoreStep.gracefulClose` closes with H3_NO_ERROR,
the recommended code for a completed graceful shutdown. -/
theorem graceful_close_code_recommended :
    Http3Spec.GracefulCloseCodeRecommended Error.noError.code := by
  unfold Http3Spec.GracefulCloseCodeRecommended
  rfl

/-- RFC 9114 section 6.2.3: a reserved stream the engine resets carries
H3_NO_ERROR or a reserved error code. -/
theorem unknown_reset_code_recommended {c : Config} {s : Connection} {id kind : Nat}
    {error : Option Error} (admitted : CanOpenUnknown c s id kind error) {e : Error}
    (chosen : error = some e) :
    Http3Spec.ReservedStreamResetCode e.code := by
  obtain ⟨_, _, _, _, _, _, codes⟩ := admitted
  unfold Http3Spec.ReservedStreamResetCode
  rcases codes e chosen with rfl | ⟨n, rfl, _, reserved⟩
  · exact Or.inl rfl
  · exact Or.inr reserved

/-- RFC 9114 section 4.4: an accepted FIN on a CONNECT tunnel is sent only
when the client no longer expects data from the target. -/
theorem finish_tunnel_recommended {c : Config} {s next : Connection} {id : Nat}
    {expected : Bool} (accepted : finishSending c s id expected = some next) :
    ∃ r, s.streams id = some r ∧
      (r.tunnel = true → Http3Spec.CanCloseTunnelSending expected) := by
  cases found : s.streams id with
  | none => simp [finishSending, found] at accepted
  | some r =>
    refine ⟨r, rfl, fun tunnel => ?_⟩
    unfold Http3Spec.CanCloseTunnelSending
    cases waiting : expected
    · rfl
    · have bad : r.sendingOpen = false ∨ r.sending.phase = .initial ∨
          (r.tunnel = true ∧ expected = true) ∨ SenderComplete c r = false ∨
          (advanceSender c r .finish).1 ≠ .emitted .finish :=
        Or.inr (Or.inr (Or.inl ⟨tunnel, waiting⟩))
      simp [finishSending, found, bad] at accepted

/-- RFC 9204 section 7.4: the section parser's string limit covers the
largest field the advertised SETTINGS_MAX_FIELD_SECTION_SIZE admits, with its
Huffman allowance. -/
theorem section_limits_cover_field (a : Interface.Adapter) (c : Config) :
    (a.sectionLimits c).CoversField (30 * c.fieldMax + 7) :=
  Qpack.Limits.string_budget_covers a.limits (30 * c.fieldMax + 7)

#print axioms config_transport_recommended
#print axioms negotiated_client_connection
#print axioms negotiated_replay
#print axioms cancel_code_recommended
#print axioms stop_reading_code_recommended
#print axioms graceful_close_code_recommended
#print axioms unknown_reset_code_recommended
#print axioms finish_tunnel_recommended
#print axioms section_limits_cover_field

end Http3Engine.Refinement
