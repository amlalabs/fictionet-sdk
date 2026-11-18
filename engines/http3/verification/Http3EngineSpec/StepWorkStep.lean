import Http3EngineSpec.StepWorkSending

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

noncomputable section

/-!
Check 5 over the whole `Step` relation (RFC 9114 sections 4.1.1, 4.1.2, 4.2.2,
5.2, 5.4 and 8): the permitted `Result` alternatives, the wire error-code
choices and the closure notices, composed with the counted core steps of
`StepWorkSending`.

* `escalate` runs the counted core step and replaces its successor by one
  connection error.
* `errorResponse` and `otherOversizedStatus` run the counted core step, then
  check and send a replacement response. Its field list and section are the
  local responder's own inputs, checked against the encoder state after the
  triggering input (the state that writes the section), so their work is
  stated in those terms.
* `finalInsteadOfContinue` runs the counted core step, then the counted
  complete response (`completeResponseW`).
* `cancelAfterReset` is a counted reset followed by a counted cancellation.
* `WireChoices` only replaces error codes of commands the counted
  transition itself appended (RFC 9114 section 8.1). Choosing a permitted
  code for a command is part of writing that command, which `emitW` charges
  once per appended command; it is charged no further work. In the same way
  the replacement alternatives' tests and relabeling of the core step's
  freshly appended commands (`DetectedStreamError`, the STOP_SENDING
  membership, the 431 substitution) are charged one operation: they read
  commands the counted transition paid for when it appended them.
* `closeNotifications` is mirrored (`closeNotificationsW_value`): one walk
  of the rows, which stay within `rowLimit c` (`RowCount.run_rows_bound` on
  the extended run).
-/

namespace Http3Engine.Work

open Http3Engine.RowCount (rowLimit)

/-! ## Closure notices -/

/-- RFC 9114 sections 4.1.1 and 5.4: one row's closure notices. The retry
decision is one `HttpServices` policy call. -/
def closeRowW (c : Config) (t : Connection) (id : Nat) : Connection × Nat := by
  classical
  exact match t.streams id with
  | none => (t, 1)
  | some r =>
    let upper : List Upper := (if r.tunnel then [.tunnelClosed id true] else []) ++
      (if c.role = .client ∧ r.kind = .request ∧ r.receiving.complete = false ∧
        r.cancellationNotified = false then
        [.cancelled id .general (decide (RetrySafe c r
          (decide (∃ bound, t.peerGoaway = some bound ∧ bound ≤ id))))] else [])
    let e := emitW t [] upper
    (e.1, e.2 + 4)

theorem closeRowW_work (c : Config) (t : Connection) (id : Nat) : (closeRowW c t id).2 ≤ 7 := by
  classical
  unfold closeRowW
  split
  · simp
  · simp only [emitW, List.length_nil, List.length_append]
    split_ifs <;> simp

/-- The counted `closeNotifications`. -/
def closeNotificationsW (c : Config) (before after : Connection) : Connection × Nat := by
  classical
  exact if before.closed = false ∧ after.closed = true then
    let x := foldW (closeRowW c) after.streamIds after
    (x.1, x.2 + 1)
  else (after, 1)

theorem closeNotificationsW_value (c : Config) (before after : Connection) :
    (closeNotificationsW c before after).1 = closeNotifications c before after := by
  classical
  unfold closeNotificationsW closeNotifications
  split_ifs
  · refine foldW_value (closeRowW c) _ ?_ _ _
    intro t id
    unfold closeRowW
    dsimp only
    cases t.streams id <;> rfl
  · rfl

theorem closeNotificationsW_work (c : Config) (before after : Connection) :
    (closeNotificationsW c before after).2 ≤ 8 * after.streamIds.length + 2 := by
  classical
  have := foldW_work (closeRowW c) 7 (closeRowW_work c) after.streamIds after
  unfold closeNotificationsW
  split_ifs
  · simp only; omega
  · simp

theorem closeRowW_streamIds (c : Config) (t : Connection) (id : Nat) :
    (closeRowW c t id).1.streamIds = t.streamIds := by
  unfold closeRowW
  cases t.streams id <;> rfl

theorem foldW_streamIds {α : Type} (f : Connection → α → Connection × Nat)
    (same : ∀ t a, (f t a).1.streamIds = t.streamIds) (items : List α) (t : Connection) :
    (foldW f items t).1.streamIds = t.streamIds := by
  induction items generalizing t with
  | nil => rfl
  | cons a rest ih => simp only [foldW, ih, same]

theorem closeNotifications_streamIds (c : Config) (before after : Connection) :
    (closeNotifications c before after).streamIds = after.streamIds := by
  classical
  rw [← closeNotificationsW_value]
  unfold closeNotificationsW
  split_ifs
  · exact foldW_streamIds (closeRowW c) (closeRowW_streamIds c) _ _
  · rfl

/-! ## Runs extend by one step -/

theorem run_snoc {c : Config} {s t u : Connection} {events : List Event} {e : Event}
    (run : Run c s events t) (step : Step c t e u) : Run c s (events ++ [e]) u := by
  induction run with
  | nil => exact Run.cons _ _ _ _ _ step (Run.nil _)
  | cons s next final event rest first tail ih => exact Run.cons _ _ _ _ _ first (ih step)

/-! ## The `Result` alternatives -/

/-- RFC 9114 sections 4.1.2 and 4.2.2: the counted replacement error
response. The encoding check is against the encoder state after the
triggering input; the response grammar, `sendCheck` and the length checks
are shared calls, each reading the request method. -/
def errorResponseW (c : Config) (before next : Connection) (id : Nat) (r : Stream)
    (fields : List FieldLine) (sec : Section) (clean : Bool) : Connection × Nat := by
  classical
  exact
    let enc := encodesFieldsW c next id fields sec
    let a := afterSendSectionW c { next with lower := before.lower } id sec
    let out : List Lower := [.frame id (.headers sec)] ++
      (if clean then [.finish id] else [.reset id .message]) ++
      (if .stop id .message ∈ next.lower.drop before.lower.length then [.stop id .message] else [])
    let e := emitW a.1 out []
    (e.1, enc.2 + a.2 + e.2 + 3 * r.requestFields.length + 12)

theorem errorResponseW_work (c : Config) (before next : Connection) (id : Nat) (r : Stream)
    (fields : List FieldLine) (sec : Section) (clean : Bool) :
    (errorResponseW c before next id r fields sec clean).2 ≤
      sectionBound c next fields sec + 3 * r.requestFields.length + 22 := by
  classical
  have encodes := encodesFieldsW_work c next id fields sec
  have after := afterSendWork_le c.staticTable next.qpack.encoding sec
  unfold errorResponseW sectionBound
  simp only [afterSendSectionW_work_eq, emitW, List.length_append, List.length_cons, List.length_nil]
  split_ifs <;> simp only [List.length_cons, List.length_nil] <;> omega

/-- RFC 9114 sections 4.2.2 and 10.5.1: the counted replacement of the
automatic 431 response by another 4xx response. -/
def oversizedStatusW (c : Config) (before next : Connection) (id : Nat) (r : Stream)
    (fields : List FieldLine) (sec : Section) (added : List Lower) : Connection × Nat :=
  let enc := encodesFieldsW c next id fields sec
  let a := afterSendSectionW c { next with lower := before.lower ++ added.map (fun out =>
    if out = .frame id (.headers (literalSection (statusFields 431))) then .frame id (.headers sec) else out) }
    id sec
  (a.1, enc.2 + a.2 + 3 * r.requestFields.length + 13)

theorem oversizedStatusW_work (c : Config) (before next : Connection) (id : Nat) (r : Stream)
    (fields : List FieldLine) (sec : Section) (added : List Lower) :
    (oversizedStatusW c before next id r fields sec added).2 ≤
      sectionBound c next fields sec + 3 * r.requestFields.length + 16 := by
  have encodes := encodesFieldsW_work c next id fields sec
  have after := afterSendWork_le c.staticTable next.qpack.encoding sec
  unfold oversizedStatusW sectionBound
  simp only [afterSendSectionW_work_eq]
  omega

/-- The counted alternatives of `Result`, each with the work bound its own
inputs add to the core step's class bound. -/
inductive ResultCounted (c : Config) (s : Connection) (e : Event) : Connection × Nat → Nat → Prop where
  | core (p : Connection × Nat) (member : p ∈ coreCounted c s e) : ResultCounted c s e p 0
  | escalate (p : Connection × Nat) (member : p ∈ coreCounted c s e) (error : Error) :
      ResultCounted c s e (connectionError s error, p.2 + 5) 5
  | errorResponse (p : Connection × Nat) (member : p ∈ coreCounted c s e) (id : Nat) (r : Stream)
      (fields : List FieldLine) (sec : Section) (clean : Bool) :
      ResultCounted c s e
        ((errorResponseW c s p.1 id r fields sec clean).1,
          p.2 + (errorResponseW c s p.1 id r fields sec clean).2)
        (sectionBound c p.1 fields sec + 3 * r.requestFields.length + 22)
  | finalInsteadOfContinue (p : Connection × Nat) (member : p ∈ coreCounted c s e) (id : Nat)
      (fields : List FieldLine) (sec : Section) (body : Bytes) (response : Connection)
      (sent : (completeResponseW c { p.1 with lower := s.lower } id fields sec body).1 = some response) :
      ResultCounted c s e
        (response, p.2 + (completeResponseW c { p.1 with lower := s.lower } id fields sec body).2)
        (sectionBound c p.1 fields sec + 2 * fields.length + 7 * requestFieldsOf p.1 id + 85)
  | otherOversizedStatus (p : Connection × Nat) (member : p ∈ coreCounted c s e) (id : Nat) (r : Stream)
      (fields : List FieldLine) (sec : Section) (added : List Lower) :
      ResultCounted c s e
        ((oversizedStatusW c s p.1 id r fields sec added).1,
          p.2 + (oversizedStatusW c s p.1 id r fields sec added).2)
        (sectionBound c p.1 fields sec + 3 * r.requestFields.length + 16)
  | cancelAfterReset (id : Nat) (error chosen : Error) (known : Bool) :
      ResultCounted c s e
        ((cancelStreamW c (receiveResetW c s id error).1 id chosen known).1,
          (receiveResetW c s id error).2 + (cancelStreamW c (receiveResetW c s id error).1 id chosen known).2 + 2)
        58

/-- Every `Result` is one of the counted alternatives. -/
theorem result_counted {c : Config} {s t : Connection} {e : Event} (result : Result c s e t) :
    ∃ p x, ResultCounted c s e p x ∧ p.1 = t := by
  classical
  cases result with
  | core next core =>
    obtain ⟨p, member, value⟩ := core_counted_all core
    exact ⟨p, 0, .core p member, value⟩
  | escalate next id error core =>
    obtain ⟨p, member, _⟩ := core_counted_all core
    exact ⟨_, 5, .escalate p member error, rfl⟩
  | errorResponse next id r status fields sec clean core =>
    obtain ⟨p, member, value⟩ := core_counted_all core
    refine ⟨_, _, .errorResponse p member id r fields sec clean, ?_⟩
    subst value
    simp only [errorResponseW, emitW, afterSendSectionW_value]
  | finalInsteadOfContinue next base _ id fields sec body core continued baseState accepted =>
    obtain ⟨p, member, value⟩ := core_counted_all core
    subst value baseState
    have sent : (completeResponseW c { p.1 with lower := s.lower } id fields sec body).1 = some t := by
      rw [completeResponseW_value]; exact accepted
    exact ⟨_, _, .finalInsteadOfContinue p member id fields sec body t sent, rfl⟩
  | otherOversizedStatus next id r status fields sec added core =>
    obtain ⟨p, member, value⟩ := core_counted_all core
    refine ⟨_, _, .otherOversizedStatus p member id r fields sec added, ?_⟩
    subst value
    simp only [oversizedStatusW, afterSendSectionW_value]
  | cancelAfterReset id r error =>
    refine ⟨_, _, .cancelAfterReset id error (if r.processed then .requestCancelled else .requestRejected)
      (!r.processed), ?_⟩
    simp only [cancelStreamW_value, receiveResetW_value]

theorem resultCounted_bound {c : Config} {s : Connection} {e : Event} (reach : Reach c s)
    {p : Connection × Nat} {x : Nat} (counted : ResultCounted c s e p x) : p.2 ≤ coreBound c s e + x := by
  cases counted with
  | core p member => exact Nat.le_trans (core_bound reach e p member) (Nat.le_add_right _ _)
  | escalate p member error =>
    have := core_bound reach e p member
    simp only
    omega
  | errorResponse p member id r fields sec clean =>
    have core := core_bound reach e p member
    have := errorResponseW_work c s p.1 id r fields sec clean
    simp only
    omega
  | finalInsteadOfContinue p member id fields sec body response sent =>
    have core := core_bound reach e p member
    have := completeResponseW_work c { p.1 with lower := s.lower } id fields sec body
    simp only [sectionBound, encodesBound, requestFieldsOf] at this ⊢
    omega
  | otherOversizedStatus p member id r fields sec added =>
    have core := core_bound reach e p member
    have := oversizedStatusW_work c s p.1 id r fields sec added
    simp only
    omega
  | cancelAfterReset id error chosen known =>
    have := receiveResetW_work c s id error
    have := cancelStreamW_work c (receiveResetW c s id error).1 id chosen known
    simp only
    omega

/-! ## The step -/

/-- Check 5 for the `Step` relation: from every state reachable by `Run`
from `initial`, a step is either a counted `Result` alternative relabeled by
wire error-code choices and followed by the counted closure notices, whose
total work is within the core step's class bound, the alternative's own
inputs, and one walk of at most `rowLimit c` rows; or a drain of a closed
connection, the counted drain transition. -/
theorem step_work {c : Config} {n : Negotiated} {events : List Event} {s t : Connection} {e : Event}
    (valid : ConfigValid c) (run : Run c (initial c n) events s) (step : Step c s e t) :
    (∃ p x chosen, ResultCounted c s e p x ∧ WireChoices s p.1 chosen ∧
      (closeNotificationsW c s chosen).1 = t ∧
      p.2 + (closeNotificationsW c s chosen).2 + 2 ≤ coreBound c s e + x + 8 * rowLimit c + 4) ∨
    (∃ p ∈ coreCounted c s e, p.1 = t ∧ p.2 ≤ coreBound c s e) := by
  have reach := reach_of_run valid run
  have later := run_snoc run step
  have rows := RowCount.run_rows_bound valid later
  rcases step with ⟨_, _, intermediate, chosen, result, choices, after⟩ |
    ⟨lower, upper, input, lowerBound, upperBound, _, after⟩
  · left
    obtain ⟨p, x, counted, value⟩ := result_counted result
    subst value
    refine ⟨p, x, chosen, counted, choices, by rw [closeNotificationsW_value, after], ?_⟩
    have work := resultCounted_bound reach counted
    have close := closeNotificationsW_work c s chosen
    have same : chosen.streamIds = t.streamIds := by
      rw [after, closeNotifications_streamIds]
    rw [same] at close
    omega
  · right
    subst input after
    refine ⟨_, List.mem_append_left _ (List.mem_singleton_self _), rfl, ?_⟩
    simp only [coreBound, eventBound, sendingBound]
    omega

end Http3Engine.Work

end

#print axioms Http3Engine.Work.closeNotificationsW_value
#print axioms Http3Engine.Work.closeNotificationsW_work
#print axioms Http3Engine.Work.result_counted
#print axioms Http3Engine.Work.resultCounted_bound
#print axioms Http3Engine.Work.step_work
