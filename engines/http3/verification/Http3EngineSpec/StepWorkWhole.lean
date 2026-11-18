import Http3EngineSpec.StepWorkEvents

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

noncomputable section

/-!
Local, scheduler and lifecycle transitions, and the whole core step.

Transitions that are one expression without branches or recursion
(`requestCritical`, `startup`, `retireStream`, `retirePush`,
`increasePush`, `earlyRestarted`, `flushFeedback`, `feedbackOne`, the
allocation callbacks and the other record updates below) are charged the
list walks of that expression, read off the definition: the value is the
engine's own function. Transitions that branch or fold over rows or pushes
(`sendGoaway`, `originInvalid`) are mirrored and proved equal, as for peer input.

The local sending transitions (`request`, `headers`, `data`,
`finishSending`, `promise`) are not counted here: they run the shared HTTP
message sender and re-decode the local section against the local encoder
table. They are trusted local inputs; see the report.
-/

namespace Http3Engine.Work

open Http3Engine.Refinement (PendingState)
open Http3Engine.RowCount (rowLimit)

/-! ## Straight-line local transitions -/

def requestCriticalW (s : Connection) (kind : Critical) : Connection × Nat :=
  (requestCritical s kind, 2 * s.lower.length + 4)

def requestStartupW (s : Connection) : Connection × Nat :=
  if s.opening.isSome || s.applicationUni.isSome then (s, 2) else
  match nextCritical s with
  | none => (s, 4)
  | some kind => let x := requestCriticalW s kind; (x.1, x.2 + 4)

theorem requestStartupW_value (s : Connection) : (requestStartupW s).1 = requestStartup s := by
  unfold requestStartupW requestStartup
  split
  · rfl
  · cases nextCritical s <;> rfl

theorem requestStartupW_work (s : Connection) : (requestStartupW s).2 ≤ 2 * s.lower.length + 8 := by
  unfold requestStartupW
  split
  · omega
  · split <;> simp [requestCriticalW]

/-- Owed feedback is folded once and mapped once into decoder output. -/
def flushFeedbackW (s : Connection) : Connection × Nat :=
  (flushFeedback s, 3 * s.qpack.feedback.length + 6)

theorem requestStartup_feedback (s : Connection) :
    (requestStartup s).qpack.feedback = s.qpack.feedback := by
  unfold requestStartup
  split
  · rfl
  · split <;> rfl

def startupW (c : Config) (s : Connection) (kind : Critical) (id : Nat) : Connection × Nat :=
  (startup c s kind id, 2 * s.lower.length + s.deferredControl.length + 8)

theorem startup_feedback (c : Config) (s : Connection) (kind : Critical) (id : Nat) :
    (startup c s kind id).qpack.feedback = s.qpack.feedback := by
  cases kind <;> rfl

def retireStreamW (s : Connection) (id : Nat) : Connection × Nat := (retireStream s id, s.streamIds.length + 2)

def retirePushW (s : Connection) (push : Nat) : Connection × Nat :=
  (retirePush s push, s.pushIds.length + s.pushPermissions.length + 3)

/-- The new grants are appended once; admission bounds them by
`maximumRememberedPushes` (RFC 9114 section 7.2.7). -/
def increasePushW (s : Connection) (push : Nat) : Connection × Nat :=
  (increasePush s push, s.pushPermissions.length + (push + 1 - grantedPushes s) + 4)

theorem increasePushW_work {c : Config} {s : Connection} {push : Nat} (admitted : CanIncreasePush c s push) :
    (increasePushW s push).2 ≤ c.maximumRememberedPushes + 4 := by
  have := admitted.2.2.2.1
  simp only [increasePushW]
  omega

/-- The rejected attempt's rows are scanned once for request notices. -/
def earlyRestartedW (c : Config) (s : Connection) (epoch : Nat) : Connection × Nat :=
  (earlyRestarted c s epoch, 3 * s.streamIds.length + 4)

def feedbackOneW (s : Connection) (i : DecoderInstr) : Option Connection × Nat :=
  (feedbackOne s i, 2 * s.qpack.feedback.length + 6)

/-! ## Local folds -/

def originInvalidW (c : Config) (s : Connection) : Connection × Nat :=
  let a := foldW (rejectPushW c) s.pushIds { s with originUsable := false }
  let e := emitW a.1 [] [.newConnection]
  (e.1, a.2 + e.2 + 1)

theorem originInvalidW_value (c : Config) (s : Connection) :
    (originInvalidW c s).1 = emit (s.pushIds.foldl (rejectPush c) { s with originUsable := false }) [] [.newConnection] := by
  unfold originInvalidW
  simp only [emitW]
  rw [foldW_value (rejectPushW c) (rejectPush c) (rejectPushW_value c)]

theorem originInvalidW_work (c : Config) (s : Connection) :
    (originInvalidW c s).2 ≤ 29 * s.pushIds.length + 4 := by
  have := foldW_work (rejectPushW c) 28 (rejectPushW_work c) s.pushIds { s with originUsable := false }
  unfold originInvalidW
  simp only [emitW, List.length_cons, List.length_nil]
  omega

def goawayRequestW (c : Config) (bound : Nat) (t : Connection) (id : Nat) : Connection × Nat :=
  match t.streams id with
  | some r =>
    if r.kind = .request ∧ bound ≤ id ∧ r.processed = false then
      let x := cancelStreamW c t id .requestRejected true; (x.1, x.2 + 2)
    else (t, 2)
  | none => (t, 1)

theorem goawayRequestW_value (c : Config) (bound : Nat) (t : Connection) (id : Nat) :
    (goawayRequestW c bound t id).1 =
      match t.streams id with
      | some r => if r.kind = .request ∧ bound ≤ id ∧ r.processed = false then
          cancelStream c t id .requestRejected true else t
      | none => t := by
  unfold goawayRequestW
  cases t.streams id with
  | none => rfl
  | some r =>
    dsimp only
    split_ifs
    · exact cancelStreamW_value _ _ _ _ _
    · rfl

theorem goawayRequestW_work (c : Config) (bound : Nat) (t : Connection) (id : Nat) :
    (goawayRequestW c bound t id).2 ≤ 22 := by
  unfold goawayRequestW
  split
  · split_ifs
    · have := cancelStreamW_work c t id .requestRejected true
      simp only
      omega
    · simp
  · simp

def sendGoawayW (c : Config) (s : Connection) (bound : Nat) : Connection × Nat :=
  let next := emitControlW { s with sentGoaway := some bound } (.goaway bound)
  if c.role = .client then
    let x := foldW (goawayPushW c bound) s.pushIds next.1; (x.1, next.2 + x.2 + 1)
  else let x := foldW (goawayRequestW c bound) s.streamIds next.1; (x.1, next.2 + x.2 + 1)

theorem sendGoawayW_value (c : Config) (s : Connection) (bound : Nat) :
    (sendGoawayW c s bound).1 = sendGoaway c s bound := by
  unfold sendGoawayW sendGoaway
  dsimp only
  rw [emitControlW_value]
  split_ifs
  · exact foldW_value (goawayPushW c bound) _ (goawayPushW_value c bound) _ _
  · exact foldW_value (goawayRequestW c bound) _ (goawayRequestW_value c bound) _ _

/-- RFC 9114 section 5.2: a local GOAWAY visits each live push (client) or
each live row (server) once. -/
theorem sendGoawayW_work (c : Config) (s : Connection) (bound : Nat) :
    (sendGoawayW c s bound).2 ≤ 30 * s.pushIds.length + 23 * s.streamIds.length + 5 := by
  have control := emitControlW_work { s with sentGoaway := some bound } (.goaway bound)
  have pushes := foldW_work (goawayPushW c bound) 29 (goawayPushW_work c bound) s.pushIds
    (emitControlW { s with sentGoaway := some bound } (.goaway bound)).1
  have rows := foldW_work (goawayRequestW c bound) 22 (goawayRequestW_work c bound) s.streamIds
    (emitControlW { s with sentGoaway := some bound } (.goaway bound)).1
  unfold sendGoawayW
  dsimp only
  split_ifs <;> simp only <;> omega

/-! ## Close notifications -/

/-- RFC 9114 sections 4.1.1 and 5.4: at connection closure each live row
gets at most two notices; one walk of the rows. -/
def closeNotificationsW (c : Config) (before after : Connection) : Connection × Nat :=
  (closeNotifications c before after, 4 * after.streamIds.length + 2)

/-! ## The core step -/

/-- The counted transitions an event can select. Most events determine one;
a codec fault may be escalated or not, and an open callback is either an
application allocation or a critical startup. -/
def counted (c : Config) (s : Connection) : Event → List (Connection × Nat)
  | .sendOpportunity =>
    let a := requestStartupW s
    let b := flushFeedbackW a.1
    [(b.1, a.2 + b.2)]
  | .openQpack kind => [requestCriticalW s kind]
  | .allocate dir => [(allocate s dir, 4)]
  | .abandonAllocation dir id => [(abandonAllocation s dir id, 4)]
  | .retireStream id => [retireStreamW s id]
  | .retirePush push => [retirePushW s push]
  | .opened request id =>
    (allocationComplete s request id, 4) ::
      [Critical.control, Critical.encoder, Critical.decoder].map fun kind =>
        let a := startupW c s kind id
        let b := flushFeedbackW a.1
        (b.1, a.2 + b.2)
  | .openFailed request reason => [(allocationFailed s request reason, 4), (startupFailed s reason, 4)]
  | .peerOpen id => [peerOpenW c s id]
  | .prefix id kind stop => [peerPrefixW c s id kind stop]
  | .pushId id push => [peerPushIdW c s id push]
  | .frame id f d e r => [receiveFrameW c s id f d e r]
  | .sectionPrefix id push pfx => [receiveSectionPrefixW c s id push pfx]
  | .sectionRequired id push encoded => [receiveSectionRequiredW c s id push encoded]
  | .sectionComplete id sec d e r => [receiveSectionCompleteW c s id sec d e r]
  | .sectionTooLarge id _ => [receiveSectionTooLargeW c s id]
  | .dataChunk id bytes => [receiveFrameW c s id (.data bytes) false false false]
  | .encoder id i => [receiveEncoderW c s id i]
  | .decoder id i => [receiveDecoderW s id i]
  | .malformed id fault => [faultResultW c s id fault false, faultResultW c s id fault true]
  | .finish id => [receiveFinishW c s id]
  | .reset id error => [receiveResetW c s id error]
  | .stop id error => [receiveStopW c s id error]
  | .unknownData _ bytes => [receiveUnknownW c s bytes.length]
  | .resume id d e r => [resumeW c s id d e r]
  | .openPush id push => [(openPush s id push, 6)]
  | .increasePush push => [increasePushW s push]
  | .cancelPush push =>
    let p := (s.pushes push).getD {}
    let a := putPushW s push { p with cancelled := true }
    let e := emitW a.1 [.frame (s.localControl.getD 0) (.cancelPush push)] []
    match p.stream with
    | none => [(e.1, a.2 + e.2 + 1)]
    | some id => let x := cancelStreamW c e.1 id .requestCancelled; [(x.1, a.2 + e.2 + x.2 + 1)]
  | .cancelReceivedPush push => [rejectPushW c s push]
  | .cancelRequest id error => [cancelStreamW c s id error (error == .requestRejected)]
  | .stopReading id => match stopReading c s id with
    | some next => [(next, 10)]
    | none => []
  | .sendGoaway bound => [sendGoawayW c s bound]
  | .encode i _ =>
    let applied := applyEncoder c.staticTable s.peerSettings.table s.qpack.encoding i
    match applied.1 with
    | some table => [(encodeInstruction s i table, applied.2 + 3)]
    | none => []
  | .feedback i => match feedbackOne s i with
    | some next => [(next, (feedbackOneW s i).2)]
    | none => []
  | .sendUnknown id kind bytes => [(emit s [.frame id (.unknown kind bytes)] [], 2)]
  | .openUnknown id kind bytes error => [(openUnknown s id kind bytes error, 6)]
  | .tick now => [({ s with now := now }, 1)]
  | .transportActivity => [({ s with lastActivity := s.now }, 1)]
  | .earlyOutcome _ accepted => [(earlyOutcome c s accepted, 3)]
  | .earlyRestarted _ epoch => [earlyRestartedW c s epoch]
  | .expirePush push => match s.pushes push with
    | some p => match p.stream with
      | some id => let x := cancelStreamW c (putPush s push { p with cancelled := true }) id .requestCancelled
        [(x.1, x.2 + 4)]
      | none => [(s, 2)]
    | none => []
  | .excessive => [(connectionError s .excessiveLoad, s.pushIds.length + 6)]
  | .keepalive => [(emit s [.keepalive] [], 3)]
  | .idleClose => [(emit { s with closed := true } []
      ([.closed .idleTimeout] ++ if c.role = .client then [.newConnection] else []), 4)]
  | .gracefulClose => [(connectionError s .noError, 4)]
  | .abortConnection => [(connectionError s .noError, 4)]
  | .transportClosed cause => [(providerClosed c s cause, 4)]
  | .tunnelFailure id => [cancelStreamW c s id .connect]
  | .originInvalid => [originInvalidW c s]
  | .serviceUnavailable => [(emit s [] [.fallback], 2)]
  | .drain lowerCount upperCount =>
    [({ s with lower := s.lower.drop lowerCount, upper := s.upper.drop upperCount }, lowerCount + upperCount + 2)]
  | _ => []

/-- The local sending inputs, not counted here (see the module comment). -/
def SendingEvent : Event → Prop
  | .request .. | .headers .. | .data .. | .finishSending .. | .promise .. => True
  | _ => False

macro "single" v:term : tactic =>
  `(tactic| exact Or.inr ⟨_, List.mem_singleton_self _, $v⟩)

/-- Every core step that is not a local sending input is one of the counted
transitions its event selects: the counted value is the step's successor. -/
theorem core_counted {c : Config} {s t : Connection} {e : Event} (step : CoreStep c s e t) :
    SendingEvent e ∨ ∃ p ∈ counted c s e, p.1 = t := by
  classical
  cases step with
  | startup => single (by simp only [requestStartupW_value, flushFeedbackW])
  | openQpack => single rfl
  | allocate => single rfl
  | abandonAllocation => single rfl
  | retireStream => single rfl
  | retirePush => single rfl
  | allocated => exact Or.inr ⟨_, List.mem_cons_self, rfl⟩
  | allocationFailed => exact Or.inr ⟨_, List.mem_cons_self, rfl⟩
  | opened request kind id =>
    right
    refine ⟨_, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨kind, by cases kind <;> simp, rfl⟩), ?_⟩
    rfl
  | openFailed => exact Or.inr ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), rfl⟩
  | peerOpen => single (peerOpenW_value _ _ _)
  | «prefix» => single (peerPrefixW_value _ _ _ _ _)
  | pushId => single (peerPushIdW_value _ _ _ _)
  | frame => single (receiveFrameW_value _ _ _ _ _ _ _)
  | sectionPrefix => single (receiveSectionPrefixW_value _ _ _ _ _)
  | sectionRequired => single (receiveSectionRequiredW_value _ _ _ _ _)
  | sectionComplete => single (receiveSectionCompleteW_value _ _ _ _ _ _ _)
  | sectionTooLarge => single (receiveSectionTooLargeW_value _ _ _)
  | dataChunk => single (receiveFrameW_value _ _ _ _ _ _ _)
  | encoder => single (receiveEncoderW_value _ _ _ _)
  | decoder => single (receiveDecoderW_value _ _ _)
  | malformed id fault _ escalate =>
    right
    cases escalate
    · exact ⟨_, List.mem_cons_self, faultResultW_value _ _ _ _ _⟩
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), faultResultW_value _ _ _ _ _⟩
  | finish => single (receiveFinishW_value _ _ _)
  | reset => single (receiveResetW_value _ _ _ _)
  | stop => single (receiveStopW_value _ _ _ _)
  | ignored => single (receiveUnknownW_value _ _ _)
  | resume => single (resumeW_value _ _ _ _ _ _)
  | request => exact Or.inl trivial
  | headers => exact Or.inl trivial
  | data => exact Or.inl trivial
  | finishSending => exact Or.inl trivial
  | promise => exact Or.inl trivial
  | openPush => single rfl
  | increasePush => single rfl
  | cancelPush push valid =>
    right
    simp only [counted, putPushW, emitW]
    unfold Http3Engine.cancelPush
    dsimp only
    generalize ((s.pushes push).getD {}).stream = stream
    cases stream
    · exact ⟨_, List.mem_singleton_self _, rfl⟩
    · exact ⟨_, List.mem_singleton_self _, cancelStreamW_value _ _ _ _ _⟩
  | cancelReceivedPush => single (rejectPushW_value _ _ _)
  | cancelRequest => single (cancelStreamW_value _ _ _ _ _)
  | stopReading next id valid =>
    right
    simp only [counted, valid]
    exact ⟨_, List.mem_singleton_self _, rfl⟩
  | goaway => single (sendGoawayW_value _ _ _)
  | encode i source next valid =>
    right
    simp only [counted]
    rw [applyEncoder_value, valid.2.1]
    exact ⟨_, List.mem_singleton_self _, rfl⟩
  | feedbackOne next i valid =>
    right
    simp only [counted, valid]
    exact ⟨_, List.mem_singleton_self _, rfl⟩
  | unknownFrame => single rfl
  | unknownStream => single rfl
  | tick => single rfl
  | activity => single rfl
  | earlyOutcome => single rfl
  | earlyRestarted => single rfl
  | expirePush push p found _ hasStream _ =>
    right
    simp only [counted, found]
    cases stream : p.stream with
    | none => exact absurd stream hasStream
    | some id =>
      exact ⟨_, List.mem_singleton_self _, by simp only [stream]; exact cancelStreamW_value _ _ _ _ _⟩
  | excessive => single rfl
  | keepalive => single rfl
  | idleClose => single rfl
  | gracefulClose => single rfl
  | abortConnection => single rfl
  | transportClosed => single rfl
  | tunnelFailure => single (cancelStreamW_value _ _ _ _ _)
  | originInvalid => single (originInvalidW_value _ _)
  | fallback => single rfl
  | drain => single rfl


/-- Queued local state the local and lifecycle inputs walk. The engine's
provisioned capacity bounds it (`Output.Bounded`); `Run` alone does not. -/
def queueSize (s : Connection) : Nat :=
  2 * s.lower.length + s.deferredControl.length + 3 * s.qpack.feedback.length

/-- The work bound of each input class on a reachable state. -/
def eventBound (c : Config) (s : Connection) : Event → Nat
  | .sendOpportunity | .openQpack _ | .opened _ _ | .feedback _ => queueSize s + 14
  | .retireStream _ => rowLimit c + 2
  | .retirePush _ | .excessive => s.pushIds.length + s.pushPermissions.length + 6
  | .peerOpen _ => 29
  | .prefix _ _ _ => 8
  | .pushId _ _ => s.pushPermissions.length + 36
  | .frame _ f _ _ _ => stateBound c s + 7 * frameEntries f
  | .sectionPrefix _ _ _ => 14
  | .sectionRequired _ _ _ => 4 * rowLimit c + 20
  | .sectionComplete _ sec _ _ _ => stateBound c s + 2 * sec.lines.length
  | .sectionTooLarge _ _ => 22
  | .dataChunk _ _ | .resume _ _ _ _ => stateBound c s
  | .encoder _ _ => (settingsValues c.localSettings).table / 5 + 118
  | .decoder _ _ => 3 * outstandingStorage s.qpack.outstanding + 8
  | .malformed _ _ | .cancelRequest _ _ | .tunnelFailure _ => 21
  | .finish _ | .stop _ _ => 40
  | .reset _ _ => 36
  | .unknownData _ _ => 6
  | .increasePush push => s.pushPermissions.length + (push + 1 - grantedPushes s) + 4
  | .cancelPush _ | .expirePush _ => 25
  | .cancelReceivedPush _ => 28
  | .sendGoaway _ => 30 * s.pushIds.length + 23 * rowLimit c + 5
  | .encode _ _ => 99 + 6 * s.qpack.encoding.entries.length + 17
  | .earlyRestarted _ _ => 3 * rowLimit c + 4
  | .originInvalid => 29 * s.pushIds.length + 4
  | .drain lowerCount upperCount => lowerCount + upperCount + 2
  | _ => 10

macro "bound_single" v:term : tactic =>
  `(tactic| (simp only [counted, List.mem_singleton] at *; subst_vars; exact $v))

/-- Every counted transition an input selects, on a reachable state, stays
within its class bound: configuration, live pushes and grants, outstanding
local sections, the event's own entries, and (for local inputs) the queues. -/
theorem counted_bound {c : Config} {s : Connection} (reach : Reach c s) (e : Event)
    (p : Connection × Nat) (member : p ∈ counted c s e) : p.2 ≤ eventBound c s e := by
  classical
  have rows := reach.rows
  cases e with
  | sendOpportunity =>
    simp only [counted, List.mem_singleton] at member; subst member
    have := requestStartupW_work s
    simp only [flushFeedbackW, requestStartupW_value, requestStartup_feedback, eventBound, queueSize]
    omega
  | openQpack kind => bound_single (by simp [requestCriticalW, eventBound, queueSize]; omega)
  | allocate => bound_single (by simp [eventBound])
  | abandonAllocation => bound_single (by simp [eventBound])
  | retireStream => bound_single (by simp only [retireStreamW, eventBound]; omega)
  | retirePush => bound_single (by simp only [retirePushW, eventBound]; omega)
  | opened request id =>
    simp only [counted, List.mem_cons, List.mem_map] at member
    rcases member with rfl | ⟨kind, _, rfl⟩
    · simp [eventBound]
    · simp only [startupW, flushFeedbackW, startup_feedback, eventBound, queueSize]
      omega
  | openFailed =>
    simp only [counted, List.mem_cons, List.mem_singleton] at member
    rcases member with rfl | rfl | h <;> simp_all [eventBound]
  | peerOpen => bound_single (peerOpenW_work _ _ _)
  | «prefix» => bound_single (peerPrefixW_work _ _ _ _ _)
  | pushId => bound_single (peerPushIdW_work _ _ _ _)
  | frame id f d x r =>
    simp only [counted, List.mem_singleton] at member; subst member
    have work := receiveFrameW_work c s id f d x r c.fieldMax
      (advertised_fieldMax reach.valid) reach.catalog reach.shape
    have decode := reach.sectionDecode f
    simp only [eventBound, stateBound]
    omega
  | sectionPrefix => bound_single (receiveSectionPrefixW_work _ _ _ _ _)
  | sectionRequired id push encoded =>
    simp only [counted, List.mem_singleton] at member; subst member
    have := receiveSectionRequiredW_work c s id push encoded reach.catalog reach.shape
    simp only [eventBound]
    omega
  | sectionComplete id sec d x r =>
    simp only [counted, List.mem_singleton] at member; subst member
    have work := receiveSectionCompleteW_work c s id sec d x r c.fieldMax
      (advertised_fieldMax reach.valid) reach.catalog reach.shape
    have decode := reach.decode sec
    simp only [eventBound, stateBound]
    omega
  | sectionTooLarge => bound_single (receiveSectionTooLargeW_work _ _ _)
  | dataChunk id bytes =>
    simp only [counted, List.mem_singleton] at member; subst member
    have work := receiveFrameW_work c s id (.data bytes) false false false c.fieldMax
      (advertised_fieldMax reach.valid) reach.catalog reach.shape
    simp only [frameEntries, sectionDecodeWork] at work
    simp only [eventBound, stateBound]
    omega
  | encoder id i =>
    simp only [counted, List.mem_singleton] at member; subst member
    have := receiveEncoderW_work c s id i
    have := reach.encode i
    simp only [eventBound]
    omega
  | decoder => bound_single (receiveDecoderW_work _ _ _)
  | malformed id fault =>
    simp only [counted, List.mem_cons, List.mem_singleton] at member
    rcases member with rfl | rfl | h
    · exact faultResultW_work _ _ _ _ _
    · exact faultResultW_work _ _ _ _ _
    · simp at h
  | finish => bound_single (receiveFinishW_work _ _ _ reach.shape)
  | reset => bound_single (receiveResetW_work _ _ _ _)
  | stop => bound_single (receiveStopW_work _ _ _ _)
  | unknownData => bound_single (receiveUnknownW_work _ _ _)
  | resume id d x r =>
    simp only [counted, List.mem_singleton] at member; subst member
    have work := resumeW_work c s id d x r c.fieldMax (advertised_fieldMax reach.valid) reach.catalog reach.shape
    have decode : pendingDecode c s id c.fieldMax ≤ decodeBound c := by
      unfold pendingDecode
      split
      · exact reach.sectionDecode _
      · omega
    simp only [eventBound, stateBound]
    omega
  | request | headers | data | finishSending | promise => simp [counted] at member
  | openPush => bound_single (by simp [eventBound])
  | increasePush => bound_single (by simp [increasePushW, eventBound])
  | cancelPush push =>
    simp only [counted, putPushW, emitW] at member
    split at member
    · simp only [List.mem_singleton] at member; subst member; simp [eventBound]
    · simp only [List.mem_singleton] at member; subst member
      generalize hx : cancelStreamW c _ _ .requestCancelled false = x
      have : x.2 ≤ 20 := by rw [← hx]; exact cancelStreamW_work _ _ _ _ _
      simp only [eventBound, List.length_cons, List.length_nil]
      omega
  | cancelReceivedPush => bound_single (rejectPushW_work _ _ _)
  | cancelRequest => bound_single (Nat.le_trans (cancelStreamW_work _ _ _ _ _) (by simp [eventBound]))
  | stopReading id =>
    simp only [counted] at member
    split at member
    · simp only [List.mem_singleton] at member; subst member; simp [eventBound]
    · simp at member
  | sendGoaway bound =>
    simp only [counted, List.mem_singleton] at member; subst member
    have := sendGoawayW_work c s bound
    simp only [eventBound]
    omega
  | encode i source =>
    simp only [counted] at member
    split at member
    · simp only [List.mem_singleton] at member; subst member
      have := applyEncoder_work c.staticTable s.peerSettings.table s.qpack.encoding i
      rw [static_length c reach.valid] at this
      simp only [eventBound]
      omega
    · simp at member
  | feedback i =>
    simp only [counted] at member
    split at member
    · simp only [List.mem_singleton] at member; subst member
      simp only [feedbackOneW, eventBound, queueSize]
      omega
    · simp at member
  | sendUnknown => bound_single (by simp [eventBound])
  | openUnknown => bound_single (by simp [eventBound])
  | tick => bound_single (by simp [eventBound])
  | transportActivity => bound_single (by simp [eventBound])
  | earlyOutcome => bound_single (by simp [eventBound])
  | earlyRestarted => bound_single (by simp only [earlyRestartedW, eventBound]; omega)
  | expirePush push =>
    simp only [counted] at member
    split at member
    · split at member
      · simp only [List.mem_singleton] at member; subst member
        simp only [eventBound]
        generalize hx : cancelStreamW c _ _ .requestCancelled false = x
        have : x.2 ≤ 20 := by rw [← hx]; exact cancelStreamW_work _ _ _ _ _
        omega
      · simp only [List.mem_singleton] at member; subst member; simp [eventBound]
    · simp at member
  | excessive => bound_single (by simp only [eventBound]; omega)
  | keepalive => bound_single (by simp [eventBound])
  | idleClose => bound_single (by simp [eventBound])
  | gracefulClose => bound_single (by simp [eventBound])
  | abortConnection => bound_single (by simp [eventBound])
  | transportClosed => bound_single (by simp [eventBound])
  | tunnelFailure => bound_single (by have := cancelStreamW_work c s ‹Nat› .connect false; simp only [eventBound]; omega)
  | originInvalid => bound_single (originInvalidW_work _ _)
  | serviceUnavailable => bound_single (by simp [eventBound])
  | drain => bound_single (by simp [eventBound])

/-- Check 5 for the core step: every `CoreStep` from a state reachable by
`Run` from `initial` that is not a local sending input is a counted
transition whose work is within its class bound. -/
theorem core_step_work {c : Config} {n : Negotiated} {events : List Event} {s t : Connection} {e : Event}
    (valid : ConfigValid c) (run : Run c (initial c n) events s) (step : CoreStep c s e t) :
    SendingEvent e ∨ ∃ p ∈ counted c s e, p.1 = t ∧ p.2 ≤ eventBound c s e := by
  rcases core_counted step with sending | ⟨p, member, value⟩
  · exact Or.inl sending
  · exact Or.inr ⟨p, member, value, counted_bound (reach_of_run valid run) e p member⟩

/-- Closure notices walk the rows once (RFC 9114 sections 4.1.1 and 5.4). -/
theorem closeNotifications_work {c : Config} {n : Negotiated} {events : List Event}
    {s : Connection} (valid : ConfigValid c) (run : Run c (initial c n) events s) (before : Connection) :
    (closeNotificationsW c before s).1 = closeNotifications c before s ∧
      (closeNotificationsW c before s).2 ≤ 4 * rowLimit c + 2 := by
  have := RowCount.run_rows_bound valid run
  exact ⟨rfl, by simp only [closeNotificationsW]; omega⟩

end Http3Engine.Work

end

#print axioms Http3Engine.Work.core_counted
#print axioms Http3Engine.Work.counted_bound
#print axioms Http3Engine.Work.core_step_work
#print axioms Http3Engine.Work.sendGoawayW_work
#print axioms Http3Engine.Work.closeNotifications_work
