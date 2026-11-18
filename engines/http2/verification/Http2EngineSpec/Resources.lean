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
  rw [Http2Spec.Interface.sweep_content]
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
    refine ⟨?_, rfl⟩
    apply Records.get_change
    intro _
    change (if _ then ([] : Bytes) else []) = []
    simp only [ite_self]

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
  rw [Progress.settled_content]
  split <;> simp

theorem overflowed_receive (s : State) (rejected : Option (Nat × Nat) := none) :
    receiveReservation (overflowed s rejected) = receiveReservation s :=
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
      exact admitted_fits o s i localCall accepted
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
      · exact b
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
    have empty : (∅ : Std.ExtTreeMap Nat Bytes).keys = [] :=
      Std.ExtTreeMap.keys_eq_nil_iff.mpr rfl
    simpa [receiveReservation, contentBytes, Initial, Records.keys, empty] using valid.1.1.2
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

/-- Successful setup reserves mandatory SETTINGS bytes and a descriptor.
    These are configuration facts, preserved independently of queued work. -/
theorem reachable_output_room {σ : Type} (e : Engine σ) (h : Obligations e)
    (cfg : Config) (s : σ) (reachable : e.Reachable cfg s) :
    (e.view s).outputByteLimit = cfg.queuedOutputByteLimit ∧
    36 ≤ (e.view s).outputByteLimit ∧ 1 ≤ (e.view s).outputLimit := by
  induction reachable with
  | start s started =>
    have view := h.start cfg
    rw [started] at view
    have startedView := view.symm
    unfold Config.start initial at startedView
    split at startedView
    · rename_i valid
      simp only [Bool.and_eq_true, decide_eq_true_eq] at valid
      injection startedView with same
      rw [← same]
      exact ⟨rfl, valid.1.2, by change 1 ≤ cfg.queuedOutputLimit; omega⟩
    · cases startedView
  | step s i reach ih =>
    obtain ⟨o, -, advanced⟩ := h.step cfg s i reach
    rw [← advanced]
    have bytes := (advance_limits o (e.view s) i).2
    have slots := Capacity.advance_limit o (e.view s) i
    rw [bytes, slots]
    exact ih

theorem drained_queued_zero (s : State) (drained : outputWork s = 0) : queuedBytes s = 0 := by
  have empty : s.wire = [] ∧ s.events = [] ∧ s.processFields = [] := by
    simp only [outputWork, Nat.add_eq_zero_iff, List.length_eq_zero_iff] at drained
    exact ⟨drained.1.1, drained.1.2, drained.2⟩
  simp [queuedBytes, empty.1, empty.2.1, empty.2.2]

/-- The old arbitrary-state PING statement omitted payload capacity. Its
    premises permit this zero-byte queue, where a PING cannot be retained. -/
theorem former_drained_ping_needs_byte_room :
    let s : State := { engine := { role := .client }, outputLimit := 1, outputByteLimit := 0 }
    let bytes : Bytes := [0, 0, 0, 0, 0, 0, 0, 0]
    outputWork s = 0 ∧ 1 ≤ s.outputLimit ∧ fits s s = true ∧ bytes.length = 8 ∧
    s.engine.failure = none ∧ s.engine.transportClosed = false ∧
    admitted {} s (.ping bytes) = false ∧ advance {} s (.ping bytes) = s := by
  exact ⟨rfl, by decide, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Valid configuration supplies the byte capacity missing in the old
    arbitrary-state statement. Every conforming reachable live engine accepts
    the PING after its output drains, for every receiver choice. -/
theorem reachable_drained_ping_accepted {σ : Type} (e : Engine σ) (h : Obligations e)
    (cfg : Config) (s : σ) (reachable : e.Reachable cfg s) (bytes : Bytes)
    (eight : bytes.length = 8) (drained : outputWork (e.view s) = 0)
    (live : (e.view s).engine.failure = none)
    (open_ : (e.view s).engine.transportClosed = false) :
    (e.step s (.ping bytes)).1 = true ∧
    (e.view (e.step s (.ping bytes)).2).wire = [.frame (.ping false bytes)] := by
  have room := reachable_output_room e h cfg s reachable
  obtain ⟨memory, -, -, -⟩ := Memory.reachable_bounded e h cfg s reachable
  have receive := reachable_receive_bound e h cfg s reachable
  have within : fits (e.view s) (e.view s) = true := by
    simp only [fits, descriptorsFit, resourceFits, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨⟨⟨by omega, memory.streams⟩, memory.fragments⟩, memory.octets⟩,
      by rw [drained_queued_zero _ drained]; exact Nat.zero_le _, ?_⟩
    rw [receive.2]
    exact receive.1
  obtain ⟨o, admittedAs, advanced⟩ := h.step cfg s (.ping bytes) reachable
  have ping := drained_ping_with_byte_room o (e.view s) bytes drained room.2.2
    (by omega) within eight live open_
  refine ⟨admittedAs.symm.trans ping.1, ?_⟩
  rw [← advanced]
  exact ping.2

/-- The byte reservation is checked for the complete result of a local
    command, including field, application and compressed-block queues. -/
theorem accepted_payload_bound (o : Options) (s : State) (i : Input)
    (localCall : i.localSubmission = true) (accepted : admitted o s i = true) :
    queuedBytes (advance o s i) ≤ s.outputByteLimit := by
  have fit : fits s (proposed o s i) = true := by
    exact admitted_fits o s i localCall accepted
  have resource := fits_resources s _ fit
  simp only [resourceFits, Bool.and_eq_true, decide_eq_true_eq] at resource
  simpa only [advance, accepted, ↓reduceIte, sweep_queued] using resource.1

/-- Peer exhaustion replaces unsent output by the fixed eight-octet GOAWAY
    payload and transport close. Already committed field work and notices are
    retained; their payload is neither duplicated nor expanded. -/
theorem overflowed_payload (s : State) (rejected : Option (Nat × Nat) := none) :
    queuedBytes (overflowed s rejected) ≤ queuedBytes s + 8 := by
  have kept : ((if s.prefaceDrained then [] else s.wire.take 1).map transmissionBytes).sum ≤
      (s.wire.map transmissionBytes).sum := by
    split
    · simp
    · exact weight_take_le _ _ _
  rcases rejected with _ | ⟨id, octets⟩ <;>
    simp [overflowed, queuedBytes, Fail, noticeBytes, eventBytes, transmissionBytes,
      Http2.Frame.payload, Http2.beBytes, List.map_append, List.sum_append,
      List.map_map, Function.comp_def] <;> omega

@[simp] theorem replaced_notice_bytes (selected : Option ErrorCode) (n : Notice) :
    noticeBytes (replaceNoticeError selected n) = noticeBytes n := by
  cases n with
  | mk e fs bs => cases e <;> rfl

theorem kernel_notice (c : Connection) (i : Input) (r : Output × Connection)
    (h : kernel c i = some r) (s : State) (e : Event) (member : e ∈ r.1.events) :
    notice s i e = ⟨e, none, []⟩ := by
  rcases kernel_cases c i r h with q | ⟨-, code, rfl⟩ | ⟨-, -, rfl⟩
  · rw [q.2.1] at member
    cases member
  · simp only [Fail, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_map] at member
    rcases member with rfl | ⟨id, -, rfl⟩ <;> rfl
  · simp only [TransportLost, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false, List.mem_map] at member
    rcases member with rfl | ⟨id, -, rfl⟩ <;> rfl

theorem uncertain_le_stored (c : Connection) :
    ((c.streams.keys (max c.localHigh c.remoteHigh)).filter
      fun id => Active (Lookup c id).state && (Lookup c id).recvPhase != .ended).length ≤
      stored c := by
  unfold stored
  rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
  apply List.countP_mono_left
  intro id _ uncertain
  simp only [bne_iff_ne, ne_eq]
  intro erased
  have inactive : Active (Lookup c id).state = false := by
    simp only [Lookup, erased]
    split_ifs <;> rfl
  simp [inactive] at uncertain

def failureCredit (c : Connection) : Nat := if c.failure.isSome then 0 else MaxFrame

def lossCredit (c : Connection) (streamLimit : Nat) : Nat :=
  if c.transportClosed then 0 else 8 * streamLimit

theorem kernel_event_bytes (c : Connection) (i : Input) (r : Output × Connection)
    (h : kernel c i = some r) (streamLimit : Nat) (streams : stored c ≤ streamLimit) :
    (r.1.events.map eventBytes).sum + lossCredit r.2 streamLimit ≤
      lossCredit c streamLimit := by
  rcases kernel_cases c i r h with q | ⟨-, code, rfl⟩ | ⟨-, open_, rfl⟩
  · simp only [q.2.1, List.map_nil, List.sum_nil, lossCredit, q.2.2.2.2.2.2.1]
    omega
  · simp [Fail, eventBytes, lossCredit, List.map_map, Function.comp_def]
  · have size := uncertain_le_stored c
    simp only [TransportLost, List.map_append, List.sum_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, eventBytes, lossCredit, ↓reduceIte, List.map_map]
    simp only [Function.comp_def, eventBytes, List.map_const', List.sum_replicate,
      smul_zero, Nat.add_zero, open_, Bool.false_eq_true, ↓reduceIte]
    omega

theorem kernel_wire_bytes (c : Connection) (i : Input) (r : Output × Connection)
    (h : kernel c i = some r) (selected : Option ErrorCode) (debug : Bytes)
    (short : debug.length ≤ MaxFrame - 8) :
    (((r.1.wire.map (transmission i)).map (replaceError selected debug)).map transmissionBytes).sum +
      failureCredit r.2 ≤ failureCredit c := by
  rcases kernel_cases c i r h with q | ⟨live, code, rfl⟩ | ⟨live, -, rfl⟩
  · simp only [q.1, List.map_nil, List.sum_nil, failureCredit, q.2.2.2.2.2.2.2]
    omega
  · simp [Fail, transmission, replaceError, transmissionBytes, Http2.Frame.payload,
      Http2.beBytes, failureCredit, live]
    have capacity : 8 ≤ MaxFrame := by decide
    omega
  · simp [TransportLost, failureCredit]

theorem kernel_no_fields (c : Connection) (i : Input) (r : Output × Connection)
    (h : kernel c i = some r) : r.1.processFields = false := by
  rcases kernel_cases c i r h with q | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩
  · exact q.2.2.1
  · rfl
  · rfl

theorem queue_cost_bound (s t : State) (i : Input) (c : Connection)
    (new : List Transmission) (notes : List Notice) (F F' L L' : Nat)
    (wire : t.wire = enqueue s i c new) (events : t.events = s.events ++ notes)
    (fields : t.processFields = s.processFields)
    (newWire : (new.map transmissionBytes).sum + F' ≤ F)
    (newNotes : (notes.map noticeBytes).sum + L' ≤ L) :
    queuedBytes t + F' + L' ≤ queuedBytes s + F + L := by
  have assembled := enqueue_bytes s i c new
  simp only [queuedBytes, wire, events, fields, List.map_append, List.sum_append]
  omega

theorem filtered_wire_credit (c : Connection) (i : Input) (r : Output × Connection)
    (h : kernel c i = some r) (selected : Option ErrorCode) (debug : Bytes)
    (short : debug.length ≤ MaxFrame - 8) (filtering : Bool) (p : Transmission → Bool) :
    ((if filtering then
        ((r.1.wire.map (transmission i)).map (replaceError selected debug)).filter p
      else (r.1.wire.map (transmission i)).map (replaceError selected debug)).map transmissionBytes).sum +
      failureCredit r.2 ≤ failureCredit c := by
  have bound := kernel_wire_bytes c i r h selected debug short
  split
  · exact (Nat.add_le_add_right (weight_filter_le _ _ _) _).trans bound
  · exact bound

theorem kernel_notes_bytes (c : Connection) (i : Input) (r : Output × Connection)
    (h : kernel c i = some r) (s : State) (selected : Option ErrorCode) :
    (((r.1.events.map (notice s i)).map (replaceNoticeError selected)).map noticeBytes).sum =
      (r.1.events.map eventBytes).sum := by
  congr 1
  simp only [List.map_map, Function.comp_def, replaced_notice_bytes]
  apply List.map_congr_left
  intro e member
  rw [kernel_notice c i r h s e member]
  simp [noticeBytes]

@[simp] theorem enqueue_empty (s : State) (i : Input) (c : Connection)
    (new : List Transmission) (empty : s.wire = []) : enqueue s i c new = new := by
  simp [enqueue, empty]

set_option linter.unusedSimpArgs false in
/-- A clock, terminal fact or reader failure can add only its one-time
    closing payload. The existing queues are kept or shortened. -/
theorem internal_payload (o : Options) (s : State) (i : Input) (r : Output × Connection)
    (h : kernel s.engine i = some r) (streams : stored s.engine ≤ s.streamLimit) :
    queuedBytes (attempted o s i) + failureCredit (attempted o s i).engine +
      lossCredit (attempted o s i).engine s.streamLimit ≤
    queuedBytes s + failureCredit s.engine + lossCredit s.engine s.streamLimit := by
  have assembled := Memory.assembled o s i r h
  have convert (bound : queuedBytes (attempted o s i) + failureCredit r.2 +
      lossCredit r.2 s.streamLimit ≤
      queuedBytes s + failureCredit s.engine + lossCredit s.engine s.streamLimit) :
      queuedBytes (attempted o s i) + failureCredit (attempted o s i).engine +
        lossCredit (attempted o s i).engine s.streamLimit ≤
      queuedBytes s + failureCredit s.engine + lossCredit s.engine s.streamLimit := by
    simpa only [failureCredit, lossCredit, assembled.2.2.2.1,
      assembled.2.2.2.2.1] using bound
  apply convert
  have short : (o.debugData.take (min MaxFrame s.engine.peerSettings.maxFrameSize - 8)).length ≤
      MaxFrame - 8 := by
    simp only [List.length_take]
    omega
  have wires (selected : Option ErrorCode) (filtering : Bool) (p : Transmission → Bool) :=
    filtered_wire_credit s.engine i r h selected
      (o.debugData.take (min MaxFrame s.engine.peerSettings.maxFrameSize - 8)) short filtering p
  have notes (state : State) (selected : Option ErrorCode) :
      (((r.1.events.map (notice state i)).map (replaceNoticeError selected)).map noticeBytes).sum +
        lossCredit r.2 s.streamLimit ≤ lossCredit s.engine s.streamLimit := by
    rw [kernel_notes_bytes s.engine i r h state selected]
    exact kernel_event_bytes s.engine i r h s.streamLimit streams
  have noFields := kernel_no_fields s.engine i r h
  obtain ⟨out, c'⟩ := r
  dsimp only at noFields
  cases i <;> simp only [kernel, Option.some.injEq, reduceCtorEq] at h
  case rttEstimate =>
    cases h
    simp only [attempted, baseAdvance, Bool.and_false, Bool.false_or, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte, List.nil_append, List.append_nil, enqueue_empty,
      List.map_nil, rejectedHead, headerRange, Option.bind_none, Option.toList_none]
    apply queue_cost_bound s (notes := [])
    · rfl
    · simp
    · simp [noFields]
    · exact wires none false (fun _ => false)
    · exact notes s none
  all_goals
    simp only [attempted, baseAdvance, h, Bool.and_false, Bool.false_or, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte, List.nil_append, List.append_nil, enqueue_empty,
      List.map_nil, noFields, rejectedHead, headerRange, Option.bind_eq_bind,
      Option.bind_none, Option.toList_none]
    apply queue_cost_bound s
    · rfl
    · rfl
    · simp [noFields]
    · first
      | exact wires _ false (fun _ => false)
      | exact wires _ _ _
    · exact notes _ _

/-- Reserved bytes cover the optional connection-error debug payload and
    the transport-loss notice's snapshot of affected streams. Each report
    consumes its reservation once. -/
def PayloadBounded (s : State) : Prop :=
  queuedBytes s + failureCredit s.engine + lossCredit s.engine s.streamLimit ≤
    s.outputByteLimit + MaxFrame + 8 * s.streamLimit

theorem payload_credit_le (s : State) : failureCredit s.engine + lossCredit s.engine s.streamLimit ≤
    MaxFrame + 8 * s.streamLimit := by
  unfold failureCredit lossCredit
  split <;> split <;> omega

theorem payload_of_fits (s t : State) (fit : fits s t = true)
    (bytes : t.outputByteLimit = s.outputByteLimit) (streams : t.streamLimit = s.streamLimit) :
    PayloadBounded t := by
  have resource := fits_resources s t fit
  simp only [resourceFits, Bool.and_eq_true, decide_eq_true_eq] at resource
  have credit := payload_credit_le t
  unfold PayloadBounded
  rw [streams] at credit
  rw [bytes, streams]
  omega

theorem payload_sweep (s : State) (bound : PayloadBounded s) : PayloadBounded (sweep s) := bound

theorem payload_overflowed (s : State) (bound : PayloadBounded s)
    (live : s.engine.failure = none) (open_ : s.engine.transportClosed = false)
    (rejected : Option (Nat × Nat) := none) : PayloadBounded (overflowed s rejected) := by
  have queued := overflowed_payload s rejected
  have minimum : 8 ≤ MaxFrame := by decide
  unfold PayloadBounded at bound ⊢
  simp only [failureCredit, lossCredit, live, open_, Option.isSome_none,
    Bool.false_eq_true, ↓reduceIte] at bound
  change queuedBytes (overflowed s rejected) ≤ s.outputByteLimit + MaxFrame + 8 * s.streamLimit
  omega

theorem payload_internal (o : Options) (s : State) (i : Input) (r : Output × Connection)
    (h : kernel s.engine i = some r) (streams : stored s.engine ≤ s.streamLimit)
    (bound : PayloadBounded s) : PayloadBounded (attempted o s i) := by
  have kept := internal_payload o s i r h streams
  unfold PayloadBounded at bound ⊢
  rw [(attempted_limits o s i).2, Memory.attempted_streamLimit o s i]
  omega

theorem payload_drained (s t : State) (bound : PayloadBounded s)
    (queued : queuedBytes t ≤ queuedBytes s) (engine : t.engine = s.engine)
    (bytes : t.outputByteLimit = s.outputByteLimit) (streams : t.streamLimit = s.streamLimit) :
    PayloadBounded t := by
  unfold PayloadBounded at bound ⊢
  rw [engine, bytes, streams]
  omega

/-- The payload bound holds under arbitrary peer frames, application calls,
    receiver choices, drains and terminal events. -/
theorem step_payload_bound (o : Options) (s : State) (i : Input)
    (streams : stored s.engine ≤ s.streamLimit) (bound : PayloadBounded s) :
    PayloadBounded (advance o s i) := by
  by_cases accepted : admitted o s i = true
  swap
  · simp only [advance, accepted, Bool.false_eq_true, ↓reduceIte]
    exact bound
  by_cases localCall : i.localSubmission = true
  · simp only [advance, accepted, ↓reduceIte]
    apply payload_sweep
    have fit : fits s (proposed o s i) = true := by
      exact admitted_fits o s i localCall accepted
    exact payload_of_fits s _ fit (proposed_limits o s i).2
      (Memory.proposed_streamLimit o s i)
  by_cases peer : i.peerDriven = true
  · simp only [advance, accepted, ↓reduceIte]
    apply payload_sweep
    simp only [proposed, peer, Bool.true_and]
    by_cases fit : fits s (attempted o s i) = true
    · simp only [fit, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact payload_of_fits s _ fit (attempted_limits o s i).2
        (Memory.attempted_streamLimit o s i)
    · simp only [fit, Bool.not_false, ↓reduceIte]
      split
      · rename_i live
        simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, Bool.not_eq_true'] at live
        exact payload_overflowed s bound live.1 live.2 _
      · exact bound
  cases i <;> simp only [Input.localSubmission, Input.peerDriven, not_true_eq_false,
    reduceCtorEq] at localCall peer
  case drainWire =>
    rw [(drainWire_step o s).2]
    apply payload_sweep
    -- The SETTINGS stamps are not part of the bound.
    have drained : PayloadBounded
        { settled s with wire := s.wire.drop 1, prefaceDrained := true } := by
      apply payload_drained s _ bound
      · have smaller := weight_drop_le transmissionBytes s.wire 1
        simpa only [queuedBytes, settled] using Nat.add_le_add_right
          (Nat.add_le_add_right smaller (s.events.map noticeBytes).sum)
          ((s.processFields.map fun fs => (fs.map fun f => f.payload.length).sum).sum)
      · rfl
      · rfl
      · rfl
    exact drained
  case drainEvent =>
    rw [(drainEvent_step o s).2]
    apply payload_sweep
    apply payload_drained s _ bound
    · have smaller := weight_drop_le noticeBytes s.events 1
      simpa only [queuedBytes, settled] using Nat.add_le_add_right
        (Nat.add_le_add_left smaller (s.wire.map transmissionBytes).sum)
        ((s.processFields.map fun fs => (fs.map fun f => f.payload.length).sum).sum)
    · rfl
    · rfl
    · rfl
  case drainFields =>
    rw [(drainFields_step o s).2]
    apply payload_sweep
    apply payload_drained s _ bound
    · have smaller := weight_drop_le (fun fs : List Frame => (fs.map fun f => f.payload.length).sum)
        s.processFields 1
      exact Nat.add_le_add_left smaller
        ((s.wire.map transmissionBytes).sum + (s.events.map noticeBytes).sum)
    · rfl
    · rfl
    · rfl
  all_goals
    simp only [advance, accepted, ↓reduceIte]
    apply payload_sweep
    simp only [proposed, Input.peerDriven, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact payload_internal o s _ _ rfl streams bound

set_option linter.unusedSimpArgs false in
theorem start_payload_bound (cfg : Config) (s : State) (started : cfg.start = some s) :
    PayloadBounded s := by
  unfold Config.start initial at started
  split at started
  · rename_i valid
    simp only [Bool.and_eq_true, decide_eq_true_eq] at valid
    injection started with same
    subst same
    cases role : cfg.role <;> cases streams : cfg.ours.maxConcurrentStreams <;>
      cases headers : cfg.ours.maxHeaderListSize <;>
      simp [PayloadBounded, queuedBytes, transmissionBytes, eventBytes, noticeBytes, Initial,
        failureCredit, lossCredit, Http2.Frame.payload, Http2.beBytes, Entries,
        protocolSetting, role, streams, headers, Function.comp_def] <;> omega
  · cases started

/-- Actual queued payload, in addition to the existing descriptor bound,
    is bounded at every conforming reachable engine state. The extra space
    is reserved for the connection-error and transport-loss reports. -/
theorem reachable_payload_bound {σ : Type} (e : Engine σ) (h : Obligations e)
    (cfg : Config) (s : σ) (reachable : e.Reachable cfg s) :
    queuedBytes (e.view s) ≤
      cfg.queuedOutputByteLimit + MaxFrame + 8 * cfg.storedStreamLimit := by
  have bound : PayloadBounded (e.view s) := by
    induction reachable with
    | start s started =>
      have view := h.start cfg
      rw [started] at view
      exact start_payload_bound cfg (e.view s) view.symm
    | step s input reach ih =>
      obtain ⟨o, -, advanced⟩ := h.step cfg s input reach
      obtain ⟨memory, -, -, -⟩ := Memory.reachable_bounded e h cfg s reach
      rw [← advanced]
      exact step_payload_bound o (e.view s) input memory.streams ih
  have bytes := (reachable_output_room e h cfg s reachable).1
  have streams := (Memory.reachable_bounded e h cfg s reachable).2.2.1
  unfold PayloadBounded at bound
  rw [bytes, streams] at bound
  omega

/-- A local connection WINDOW_UPDATE cannot grant storage that remains
    occupied by unread content. The former transition accepted this call. -/
def reserved : State := {
  engine := {
    role := .server
    prefaceReceived := true
    recvWindow := 65534
    remoteHigh := 1
    streams := .arbitrary fun id => if id = 1 then { state := .opened } else {} }
  content := .arbitrary fun id => if id = 1 then [7] else []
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
#print axioms reachable_output_room
#print axioms former_drained_ping_needs_byte_room
#print axioms reachable_drained_ping_accepted
#print axioms internal_payload
#print axioms step_payload_bound
#print axioms reachable_payload_bound

end Http2Spec.Interface.Resources
