import Http2EngineSpec.Memory

namespace Http2Spec.Interface.Resources

open Http2Spec.Interface.Memory Http2Spec.Interface.Progress

theorem weight_take_le {α : Type} (f : α → Nat) (xs : List α) (n : Nat) :
    ((xs.take n).map f).sum ≤ (xs.map f).sum := by
  induction xs generalizing n with
  | nil => simp
  | cons x xs ih =>
    cases n with
    | zero => simp
    | succ n => simpa using Nat.add_le_add_left (ih n) (f x)

theorem weight_drop_le {α : Type} (f : α → Nat) (xs : List α) (n : Nat) :
    ((xs.drop n).map f).sum ≤ (xs.map f).sum := by
  have split : ((xs.take n).map f).sum + ((xs.drop n).map f).sum = (xs.map f).sum := by
    rw [← List.sum_append, ← List.map_append, List.take_append_drop]
  omega

theorem weight_filter_le {α : Type} (f : α → Nat) (p : α → Bool) (xs : List α) :
    ((xs.filter p).map f).sum ≤ (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases hp : p x <;> simp [hp] <;> omega

/-- Queue assembly only discards old work and appends the new batch. -/
theorem enqueue_bytes (s : State) (i : Input) (c : Connection) (new : List Transmission) :
    ((enqueue s i c new).map transmissionBytes).sum ≤
      (s.wire.map transmissionBytes).sum + (new.map transmissionBytes).sum := by
  unfold enqueue
  rw [List.map_append, List.sum_append]
  apply Nat.add_le_add_right
  have keep (xs : List Transmission) (condition : Bool) :
      (((if condition then (if !s.prefaceDrained then xs.take 1 else []) else xs)).map
        transmissionBytes).sum ≤ (xs.map transmissionBytes).sum := by
    split
    · split
      · exact weight_take_le _ _ _
      · simp
    · exact Nat.le_refl _
  apply (keep _ _).trans
  split
  · simp
  · split
    · exact weight_drop_le _ _ _
    · exact Nat.le_refl _

theorem sweep_content (s : State) : contentBytes (sweep s) ≤ contentBytes s := by
  apply contentBytes_le s (sweep s) rfl rfl
  intro id
  simp only [sweep]
  split <;> simp

theorem sweep_receive (s : State) : receiveReservation (sweep s) ≤ receiveReservation s :=
  Nat.add_le_add_right (sweep_content s) _

theorem sweep_queued (s : State) : queuedBytes (sweep s) = queuedBytes s := rfl

theorem attempted_limits (o : Options) (s : State) (i : Input) :
    (attempted o s i).receiveLimit = s.receiveLimit ∧
    (attempted o s i).outputByteLimit = s.outputByteLimit := by
  have base (ch : Choice) (t : State) (j : Input) :
      (baseAdvance ch t j).receiveLimit = t.receiveLimit ∧
      (baseAdvance ch t j).outputByteLimit = t.outputByteLimit := ⟨rfl, rfl⟩
  cases i <;>
    simp only [attempted, apply_ite State.receiveLimit, apply_ite State.outputByteLimit,
      Fail, (base _ _ _).1, (base _ _ _).2, ite_self, and_self]

theorem proposed_limits (o : Options) (s : State) (i : Input) :
    (proposed o s i).receiveLimit = s.receiveLimit ∧
    (proposed o s i).outputByteLimit = s.outputByteLimit := by
  simp only [proposed]
  split
  · split <;> exact ⟨rfl, rfl⟩
  · exact attempted_limits o s i

theorem advance_limits (o : Options) (s : State) (i : Input) :
    (advance o s i).receiveLimit = s.receiveLimit ∧
    (advance o s i).outputByteLimit = s.outputByteLimit := by
  simp only [advance]
  split
  · exact proposed_limits o s i
  · exact ⟨rfl, rfl⟩

/-- Timers, transport facts and reader failures do not advertise new DATA
    credit. Their notices can only clear content belonging to failed streams. -/
theorem kernel_window (c : Connection) (i : Input) (r : Output × Connection)
    (h : kernel c i = some r) : r.2.recvWindow = c.recvWindow := by
  cases i <;> simp only [kernel, Option.some.injEq, reduceCtorEq] at h <;> subst h
  all_goals
    simp only [Advance, apply_ite Prod.snd, apply_ite Connection.recvWindow, Fail, TransportLost,
      ite_self]

theorem kernel_highs (c : Connection) (i : Input) (r : Output × Connection)
    (h : kernel c i = some r) : r.2.localHigh = c.localHigh ∧ r.2.remoteHigh = c.remoteHigh := by
  cases i <;> simp only [kernel, Option.some.injEq, reduceCtorEq] at h <;> subst h
  all_goals
    simp only [Advance, apply_ite Prod.snd, apply_ite Connection.localHigh,
      apply_ite Connection.remoteHigh, Fail, TransportLost, ite_self, and_self]

theorem internal_content (o : Options) (s : State) (i : Input) (r : Output × Connection)
    (h : kernel s.engine i = some r) (id : Nat) :
    (attempted o s i).content id =
      (if (Lookup r.2 id).failed then [] else s.content id) ∧
    (attempted o s i).engine.recvWindow = r.2.recvWindow := by
  cases i <;> simp only [kernel, Option.some.injEq, reduceCtorEq] at h <;> subst h
  all_goals
    simp only [attempted, Bool.and_false, Bool.false_or, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte]
    exact ⟨rfl, rfl⟩

theorem internal_receive_le (o : Options) (s : State) (i : Input) (r : Output × Connection)
    (h : kernel s.engine i = some r) :
    receiveReservation (attempted o s i) ≤ receiveReservation s := by
  have assembled := Memory.assembled o s i r h
  have highs := kernel_highs s.engine i r h
  have mono := contentBytes_le s (attempted o s i)
    (assembled.2.1.trans highs.1) (assembled.2.2.1.trans highs.2)
    (fun id => by rw [(internal_content o s i r h id).1]; split <;> simp)
  unfold receiveReservation
  rw [(internal_content o s i r h 0).2, kernel_window s.engine i r h]
  exact Nat.add_le_add_right mono _

theorem settled_receive_le (s : State) : receiveReservation (settled s) ≤ receiveReservation s := by
  apply Nat.add_le_add_right
  apply contentBytes_le s (settled s) rfl rfl
  intro id
  dsimp only [settled]
  split <;> simp

theorem overflowed_receive (s : State) : receiveReservation (overflowed s) = receiveReservation s :=
  rfl

/-- Every transition preserves the receive reservation. Local grants wait
    for storage; peer exhaustion follows the existing connection-error path;
    drains and terminal inputs only clear retained content. -/
theorem step_receive_bound (o : Options) (s : State) (i : Input)
    (b : receiveReservation s ≤ s.receiveLimit) :
    receiveReservation (advance o s i) ≤ (advance o s i).receiveLimit := by
  rw [(advance_limits o s i).1]
  by_cases accepted : admitted o s i = true
  swap
  · simp only [advance, accepted, Bool.false_eq_true, ↓reduceIte]
    exact b
  by_cases localCall : i.localSubmission = true
  · simp only [advance, accepted, ↓reduceIte]
    apply (sweep_receive _).trans
    have fit : fits s (proposed o s i) = true := by
      simpa only [admitted, localCall, Bool.not_true, Bool.false_or] using accepted
    have resources := fits_resources s _ fit
    simp only [resourceFits, Bool.and_eq_true, decide_eq_true_eq] at resources
    exact resources.2
  by_cases peer : i.peerDriven = true
  · simp only [advance, accepted, ↓reduceIte]
    apply (sweep_receive _).trans
    simp only [proposed, peer, Bool.true_and]
    by_cases fit : fits s (attempted o s i) = true
    · simp only [fit, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have resources := fits_resources s _ fit
      simp only [resourceFits, Bool.and_eq_true, decide_eq_true_eq] at resources
      exact resources.2
    · simp only [fit, Bool.not_false, ↓reduceIte]
      split
      · rw [overflowed_receive]; exact b
      · exact b
  cases i <;> simp only [Input.localSubmission, Input.peerDriven, not_true_eq_false,
    reduceCtorEq] at localCall peer
  case drainWire =>
    rw [(drainWire_step o s).2]
    apply (sweep_receive _).trans
    exact (settled_receive_le s).trans b
  case drainEvent =>
    rw [(drainEvent_step o s).2]
    apply (sweep_receive _).trans
    exact (settled_receive_le s).trans b
  case drainFields =>
    rw [(drainFields_step o s).2]
    apply (sweep_receive _).trans
    exact (settled_receive_le s).trans b
  all_goals
    simp only [advance, accepted, ↓reduceIte]
    apply (sweep_receive _).trans
    simp only [proposed, Input.peerDriven, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact (internal_receive_le o s _ _ rfl).trans b

theorem start_receive_bound (cfg : Config) (s : State) (started : cfg.start = some s) :
    receiveReservation s ≤ cfg.receiveBufferLimit ∧ s.receiveLimit = cfg.receiveBufferLimit := by
  unfold Config.start initial at started
  split at started
  · rename_i valid
    simp only [Bool.and_eq_true, decide_eq_true_eq] at valid
    injection started with hs
    subst hs
    refine ⟨?_, rfl⟩
    simpa [receiveReservation, contentBytes, Initial] using valid.1.1.2
  · cases started

/-- From every configuration start and after arbitrary typed inputs, unread
    content on established identifiers plus still-advertised connection credit
    stays within the configured receive-buffer reservation. -/
theorem reachable_receive_bound {σ : Type} (e : Engine σ) (h : Obligations e)
    (cfg : Config) (s : σ) (reachable : e.Reachable cfg s) :
    receiveReservation (e.view s) ≤ cfg.receiveBufferLimit ∧
    (e.view s).receiveLimit = cfg.receiveBufferLimit := by
  induction reachable with
  | start s started =>
    have view := h.start cfg
    rw [started] at view
    exact start_receive_bound cfg (e.view s) view.symm
  | step s input _ ih =>
    obtain ⟨options, -, advanced⟩ := h.step cfg s input ‹_›
    rw [← advanced]
    have before : receiveReservation (e.view s) ≤ (e.view s).receiveLimit := by
      rw [ih.2]; exact ih.1
    have bound := step_receive_bound options (e.view s) input before
    have limit := (advance_limits options (e.view s) input).1.trans ih.2
    exact ⟨by rw [← limit]; exact bound, limit⟩

/-- The byte reservation is checked for the complete result of a local
    command, including field, application and compressed-block queues. -/
theorem accepted_payload_bound (o : Options) (s : State) (i : Input)
    (localCall : i.localSubmission = true) (accepted : admitted o s i = true) :
    queuedBytes (advance o s i) ≤ s.outputByteLimit := by
  have fit : fits s (proposed o s i) = true := by
    simpa only [admitted, localCall, Bool.not_true, Bool.false_or] using accepted
  have resource := fits_resources s _ fit
  simp only [resourceFits, Bool.and_eq_true, decide_eq_true_eq] at resource
  simpa only [advance, accepted, ↓reduceIte, sweep_queued] using resource.1

/-- Peer exhaustion replaces unsent output by the fixed eight-octet GOAWAY
    payload and transport close. Already committed field work and notices are
    retained; their payload is neither duplicated nor expanded. -/
theorem overflowed_payload (s : State) : queuedBytes (overflowed s) ≤ queuedBytes s + 8 := by
  have kept : ((if s.prefaceDrained then [] else s.wire.take 1).map transmissionBytes).sum ≤
      (s.wire.map transmissionBytes).sum := by
    split
    · simp
    · exact weight_take_le _ _ _
  simp [overflowed, queuedBytes, Fail, noticeBytes, eventBytes, transmissionBytes,
    Http2.Frame.payload, Http2.beBytes, List.map_append, List.sum_append,
    List.map_map, Function.comp_def] at ⊢
  omega

/-- A local connection WINDOW_UPDATE cannot grant storage that remains
    occupied by unread content. The former transition accepted this call. -/
def reserved : State := {
  engine := {
    role := .server
    prefaceReceived := true
    recvWindow := 65534
    remoteHigh := 1
    streams := fun id => if id = 1 then { state := .opened } else {} }
  content := fun id => if id = 1 then [7] else []
  receiveLimit := 65535 }

theorem former_window_grant_overcommits :
    receiveReservation reserved = 65535 ∧
    receiveReservation (attempted {} reserved (.windowUpdate 0 1)) = 65536 ∧
    admitted {} reserved (.windowUpdate 0 1) = false ∧
    advance {} reserved (.windowUpdate 0 1) = reserved := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- The mandatory initial SETTINGS must fit its own outstanding-frame budget. -/
theorem zero_settings_budget_rejected :
    initial .client {} [] (outstandingSettingsLimit := 0) = none := rfl

/-- One valid extension payload fits the descriptor budget but exceeds its
    byte reservation. The former transition queued it; admission now waits. -/
theorem descriptor_budget_misses_payload :
    let s : State := { engine := { role := .client }, outputByteLimit := 36 }
    let i : Input := .extension 10 0 0 (List.replicate 37 0)
    descriptorsFit s (attempted {} s i) = true ∧
    queuedBytes (attempted {} s i) = 37 ∧ admitted {} s i = false ∧ advance {} s i = s := by
  exact ⟨rfl, rfl, rfl, rfl⟩

#print axioms former_window_grant_overcommits
#print axioms step_receive_bound
#print axioms reachable_receive_bound
#print axioms accepted_payload_bound
#print axioms overflowed_payload
#print axioms descriptor_budget_misses_payload

end Http2Spec.Interface.Resources
