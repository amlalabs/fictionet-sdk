import Http3EngineSpec.LocalErrorOperations

namespace Http3Engine.Refinement

/-- The events with actual receiver interpretations in PeerDispatchRefines. -/
def PeerDispatchEvent : Event → Prop
  | .peerOpen _ | .prefix _ _ _ | .pushId _ _ | .frame _ _ _ _ _ | .dataChunk _ _
  | .sectionRequired _ _ _ | .sectionPrefix _ _ _ | .sectionComplete _ _ _ _ _
  | .sectionTooLarge _ _ | .encoder _ _ | .decoder _ _ | .malformed _ _
  | .finish _ | .reset _ _ | .stop _ _ | .unknownData _ _ | .resume _ _ _ _ => True
  | _ => False

/-- Local cancellation and administrative work cannot fabricate one of
the stream errors eligible for escalation. The sole local source is a
server-side CONNECT tunnel failure, on that actual tunnel (RFC 9114 4.4). -/
def EscalationSource (c : Config) (before : Connection) (event : Event) (id : Nat) (error : Error) : Prop :=
  PeerDispatchEvent event ∨
  (event = .tunnelFailure id ∧ c.role = .server ∧ error = .connect ∧
    ∃ row, before.streams id = some row ∧ row.tunnel = true)

theorem cancel_request_not_promotable {c : Config} {row : Stream} {error : Error}
    (allowed : CanCancelRequest c row error) : ¬ Promotable error := by
  cases role : c.role <;> cases processed : row.processed <;>
    simp only [CanCancelRequest, role, processed, reduceCtorEq, ite_true, ite_false,
      Bool.false_eq_true] at allowed
  all_goals obtain ⟨_, allowed⟩ := allowed
  all_goals first
    | (subst error; simp [Promotable])
    | (rcases allowed with rfl | ⟨_, rfl⟩ <;> simp [Promotable])

theorem core_escalation_source {c : Config} {before after : Connection} {event : Event}
    (step : CoreStep c before event after) {id : Nat} {error : Error}
    (detected : DetectedStreamError before after id error) (kind : Promotable error) :
    EscalationSource c before event id error := by
  have impossible (quiet : NoNewPromotable before after) : EscalationSource c before event id error :=
    False.elim (quiet.not_detected kind detected)
  cases step <;> try { exact Or.inl trivial }
  case startup => exact impossible ((NoNewPromotable.requestStartup before).trans (.flush _))
  case openQpack critical _ => exact impossible (.critical _ critical)
  case allocate direction _ =>
    apply impossible
    intro target code ordinary
    cases direction <;> simp [allocate, Http3Engine.emit, abortCount]
  case abandonAllocation direction stream _ =>
    apply impossible
    intro target code ordinary
    have different : code ≠ .noError := by intro same; simp [Promotable, same] at ordinary
    cases direction <;> simp [abandonAllocation, Http3Engine.emit, abortCount, Ne.symm different]
  case retireStream => exact impossible (.lower rfl)
  case retirePush => exact impossible (.lower rfl)
  case allocated request stream _ _ _ _ _ _ =>
    apply impossible
    intro target code ordinary
    cases direction : request.direction <;> simp [allocationComplete, direction, Http3Engine.emit, abortCount]
  case allocationFailed request reason _ _ _ _ =>
    apply impossible
    intro target code ordinary
    cases direction : request.direction <;> simp [allocationFailed, direction, Http3Engine.emit, abortCount]
  case opened request critical stream _ _ _ _ _ =>
    exact impossible ((NoNewPromotable.startup c before critical stream).trans (.flush _))
  case openFailed request reason _ _ _ =>
    apply impossible
    intro target code ordinary
    cases reason <;> simp [startupFailed, connectionError, Http3Engine.emit, abortCount]
  case request stream target fields sec _ _ =>
    apply impossible
    intro target code ordinary
    simp [sendRequest, Http3Engine.emit, after_send_section_lower, putStream, abortCount]
  case headers stream fields sec overrideLimit accepted => exact impossible (.headers accepted)
  case data stream bytes accepted => exact impossible (.data accepted)
  case finishSending stream expected accepted => exact impossible (.finish accepted)
  case promise parent push fields sec _ _ =>
    apply impossible
    intro target code ordinary
    simp [sendPromise, Http3Engine.emit, after_send_section_lower, putPush, abortCount]
  case openPush stream push _ =>
    apply impossible
    intro target code ordinary
    simp [openPush, Http3Engine.emit, putStream, putPush, abortCount]
  case increasePush push _ =>
    apply impossible
    intro target code ordinary
    simp [increasePush, Http3Engine.emit, abortCount]
  case cancelPush push _ => exact impossible (.cancelPush c before push)
  case cancelReceivedPush push _ => exact impossible (.rejectPush c before push)
  case cancelRequest stream code allowed =>
    obtain ⟨row, _, allowed⟩ := allowed
    exact impossible (.cancel c before stream code _ (cancel_request_not_promotable allowed))
  case stopReading stream accepted => exact impossible (.stopReading accepted)
  case goaway bound _ => exact impossible (.goaway c before bound)
  case encode instruction source table _ =>
    apply impossible
    intro target code ordinary
    simp [encodeInstruction, Http3Engine.emit, abortCount]
  case feedbackOne instruction accepted => exact impossible (.feedback accepted)
  case unknownFrame stream tag bytes _ =>
    apply impossible
    intro target code ordinary
    simp [Http3Engine.emit, abortCount]
  case unknownStream stream tag bytes code allowed _ => exact impossible (.unknown c before stream tag bytes code allowed)
  case tick => exact impossible (.lower rfl)
  case activity => exact impossible (.lower rfl)
  case earlyOutcome epoch accepted _ _ =>
    apply impossible
    intro target code ordinary
    unfold earlyOutcome
    split
    · exact Nat.le_refl _
    · split <;> simp [abortCount]
  case earlyRestarted =>
    apply impossible
    intro target code ordinary
    simp [earlyRestarted, initial, abortCount]
  case expirePush push promise _ _ _ _ =>
    apply impossible
    split
    · exact .refl _
    · exact (NoNewPromotable.lower rfl).trans (.cancel c _ _ .requestCancelled false (by simp [Promotable]))
  case excessive => exact impossible (.connection _ _)
  case keepalive => exact impossible (.emit _ _ _ (by intros; simp [abortCount]))
  case idleClose => exact impossible (.lower (by simp [Http3Engine.emit]))
  case gracefulClose => exact impossible (.connection _ _)
  case abortConnection => exact impossible (.connection _ _)
  case transportClosed => exact impossible (.lower (by simp [providerClosed, Http3Engine.emit]))
  case tunnelFailure stream allowed =>
    obtain ⟨same, code⟩ := cancel_stream_error_exact c before stream id .connect error false (by decide) detected
    subst stream
    exact Or.inr ⟨rfl, allowed.1, code, allowed.2⟩
  case originInvalid =>
    have changed : NoNewPromotable before { before with originUsable := false } := .lower rfl
    have folded := NoNewPromotable.fold before.pushIds (rejectPush c)
      (fun state push => .rejectPush c state push) { before with originUsable := false }
    exact impossible (changed.trans (folded.trans (.emit _ [] _ (by intros; simp [abortCount]))))
  case fallback => exact impossible (.lower (by simp [Http3Engine.emit]))
  case drain lower upper _ _ _ => exact impossible (.drain before lower upper)

#print axioms cancel_request_not_promotable
#print axioms core_escalation_source

end Http3Engine.Refinement
