import Http2EngineSpec.SettingsMemory

/-! RFC 9113 section 6.5.3: every unacknowledged SETTINGS frame of ours
    either has its acknowledgment timer running or is still waiting in the
    wire queue for the transport to take it.

    `settingsSentAt` gets a stamp when the transport takes the frame
    (`stampWritten`), so the memory bound alone only says there is at most
    one stamp per unacknowledged frame. This file proves the other half for
    every reachable state of an open connection: the unacknowledged frames
    without a stamp are no more than our SETTINGS frames still queued. With
    none of ours queued, every unacknowledged frame has its timer running. -/

namespace Http2Spec.Interface.SettingsPending

open SettingsMemory

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

/-- A SETTINGS frame of ours (not an ACK) in the wire queue. -/
def ownSettings : Transmission → Bool
  | .frame (.settings false _) => true
  | _ => false

/-- A SETTINGS frame of ours in a kernel output. -/
def ownSettingsWire : Wire → Bool
  | .frame _ (.settings _) => true
  | _ => false

/-- Unacknowledged frames whose timer has not started. -/
def gap (c : Connection) : Nat := c.unacked.length - c.settingsSentAt.length

/-- Our SETTINGS frames in a kernel output. -/
def sent (o : Output) : Nat := (o.wire.filter ownSettingsWire).length

/-- Our SETTINGS frames in a list of transmissions. -/
def own (xs : List Transmission) : Nat := (xs.filter ownSettings).length

/-- The state-level invariant: on an open connection, every unacknowledged
    SETTINGS frame without a stamp is still in the wire queue. A connection
    that failed or lost its transport writes nothing more, so its timers
    no longer matter (`settingsTimeout` is ignored there). -/
def Timed (s : State) : Prop :=
  s.engine.failure = none → s.engine.transportClosed = false →
    s.engine.unacked.length - s.engine.settingsSentAt.length ≤ own s.wire

/-- A kernel step on an open connection grows the unstamped frames by at
    most the SETTINGS frames it emits. A step that ends open started open. -/
def Keeps (c : Connection) (r : Output × Connection) : Prop :=
  r.2.failure = none → r.2.transportClosed = false →
    c.failure = none ∧ c.transportClosed = false ∧ gap r.2 ≤ gap c + sent r.1

theorem keeps_same {c next : Connection} (out : Output)
    (failure : next.failure = c.failure) (closed : next.transportClosed = c.transportClosed)
    (unacked : next.unacked = c.unacked) (stamps : next.settingsSentAt = c.settingsSentAt) :
    Keeps c (out, next) := by
  intro f t
  refine ⟨failure ▸ f, closed ▸ t, ?_⟩
  simp only [gap, unacked, stamps]
  omega

theorem keeps_quiet (c : Connection) (out : Output) : Keeps c (out, c) :=
  keeps_same out rfl rfl rfl rfl

theorem keeps_fail (c : Connection) (e : ErrorCode) : Keeps c (Fail c e) := by
  intro f
  simp [Fail] at f

theorem keeps_ite {c : Connection} {p : Prop} [Decidable p] {a b : Output × Connection}
    (ha : p → Keeps c a) (hb : ¬p → Keeps c b) : Keeps c (if p then a else b) := by
  split <;> first | apply ha; assumption | apply hb; assumption

@[simp] theorem put_failure (c : Connection) (id : Nat) (s : Stream) :
    (Put c id s).failure = c.failure := rfl
@[simp] theorem put_closed (c : Connection) (id : Nat) (s : Stream) :
    (Put c id s).transportClosed = c.transportClosed := rfl
@[simp] theorem put_unacked (c : Connection) (id : Nat) (s : Stream) :
    (Put c id s).unacked = c.unacked := rfl
@[simp] theorem put_stamps (c : Connection) (id : Nat) (s : Stream) :
    (Put c id s).settingsSentAt = c.settingsSentAt := rfl

@[simp] theorem establish_failure (c : Connection) (id : Nat) (s : Stream) :
    (Establish c id s).failure = c.failure := by unfold Establish; split <;> rfl
@[simp] theorem establish_closed (c : Connection) (id : Nat) (s : Stream) :
    (Establish c id s).transportClosed = c.transportClosed := by unfold Establish; split <;> rfl
@[simp] theorem establish_unacked (c : Connection) (id : Nat) (s : Stream) :
    (Establish c id s).unacked = c.unacked := by unfold Establish; split <;> rfl
@[simp] theorem establish_stamps (c : Connection) (id : Nat) (s : Stream) :
    (Establish c id s).settingsSentAt = c.settingsSentAt := by unfold Establish; split <;> rfl

theorem gap_eq {a b : Connection} (u : a.unacked = b.unacked)
    (t : a.settingsSentAt = b.settingsSentAt) : gap a = gap b := by
  simp only [gap, u, t]

theorem Keeps.put {c : Connection} {o : Output} {next : Connection} (h : Keeps c (o, next))
    (id : Nat) (s : Stream) : Keeps c (o, Put next id s) := h

theorem Keeps.establish {c : Connection} {o : Output} {next : Connection}
    (h : Keeps c (o, next)) (id : Nat) (s : Stream) : Keeps c (o, Establish next id s) := by
  intro f t
  simp only [establish_failure, establish_closed] at f t
  obtain ⟨cf, ct, g⟩ := h f t
  refine ⟨cf, ct, ?_⟩
  rw [gap_eq (establish_unacked next id s) (establish_stamps next id s)]
  exact g

/-- Two kernel steps in a row, with the second's output kept after the first's. -/
theorem Keeps.trans {c mid next : Connection} {o₁ o₂ o : Output}
    (h₁ : Keeps c (o₁, mid)) (h₂ : Keeps mid (o₂, next)) (more : sent o₁ + sent o₂ ≤ sent o) :
    Keeps c (o, next) := by
  intro f t
  obtain ⟨mf, mt, g₂⟩ := h₂ f t
  obtain ⟨cf, ct, g₁⟩ := h₁ mf mt
  exact ⟨cf, ct, by simp only at g₁ g₂ ⊢; omega⟩

/-- A step whose connection only gains a stream change keeps the gap. -/
theorem Keeps.wider {c : Connection} {o o' : Output} {next : Connection}
    (h : Keeps c (o, next)) (more : sent o ≤ sent o') : Keeps c (o', next) := by
  intro f t
  obtain ⟨cf, ct, g⟩ := h f t
  exact ⟨cf, ct, by simp only at g ⊢; omega⟩

theorem keeps_establish (c : Connection) (out : Output) (id : Nat) (s : Stream) :
    Keeps c (out, Establish c id s) := (keeps_quiet c out).establish id s

theorem keeps_reset (c : Connection) (id : Nat) (e : ErrorCode) (send : Bool) :
    Keeps c (Reset c id e send) := by
  unfold Reset
  exact (keeps_same _ rfl rfl rfl rfl).establish id _

theorem keeps_debit (c : Connection) (d : Direction) (m : Message) (out : Output) :
    Keeps c (out, DebitConnection c d m) := by
  cases m <;> simp only [DebitConnection]
  all_goals repeat' split
  all_goals exact keeps_same out rfl rfl rfl rfl

theorem keeps_discard {c : Connection} {out : Output} {next : Connection}
    (h : Keeps c (out, next)) (m : Message) : Keeps c (out, DiscardData next m) := by
  cases m <;> simp only [DiscardData]
  all_goals exact h

theorem keeps_debit_discard (c : Connection) (d : Direction) (m : Message) (out : Output) :
    Keeps c (out, DiscardData (DebitConnection c d m) m) :=
  keeps_discard (keeps_debit c d m out) m

theorem applySetting_keeps (c next : Connection) (entry : Http2Spec.Setting)
    (applied : ApplySetting c entry = .ok next) : Keeps c ({}, next) := by
  cases entry <;> simp only [ApplySetting] at applied
  all_goals repeat' split at applied
  all_goals first
    | cases applied
  all_goals exact keeps_same _ rfl rfl rfl rfl

theorem applySettings_keeps (c next : Connection) (entries : List Http2Spec.Setting)
    (applied : ApplySettings c entries = .ok next) : Keeps c ({}, next) := by
  induction entries generalizing c with
  | nil => cases applied; exact keeps_quiet _ {}
  | cons entry rest ih =>
    simp only [ApplySettings] at applied
    cases first : ApplySetting c entry with
    | error e => simp [first] at applied
    | ok mid =>
      simp only [first] at applied
      exact (applySetting_keeps c mid entry first).trans (ih mid applied) (by simp [sent, ownSettingsWire, Reset])

theorem keeps_receiveSettings (c : Connection) (entries : List Http2Spec.Setting) :
    Keeps c (ReceiveSettings c entries) := by
  unfold ReceiveSettings
  cases applied : ApplySettings c entries with
  | error e => exact keeps_fail c e
  | ok next => exact (applySettings_keeps c next entries applied).wider (by simp [sent, ownSettingsWire, Reset])

/-- An acknowledgment retires the oldest frame and its stamp, if it has
    one. A value held back for a full window goes out now with its frame. -/
theorem keeps_receiveAck (c : Connection) : Keeps c (ReceiveAck c) := by
  unfold ReceiveAck
  cases pending : c.unacked with
  | nil => exact keeps_quiet c {}
  | cons v rest =>
    cases waiting : c.waiting with
    | none =>
      intro f t
      refine ⟨f, t, ?_⟩
      simp only [gap, sent, LocalWindow, pending, List.length_drop, List.length_cons] at f t ⊢
      omega
    | some w =>
      intro f t
      refine ⟨f, t, ?_⟩
      simp only [gap, sent, LocalWindow, pending, List.length_drop, List.length_cons,
        List.length_append, List.length_singleton, List.filter_cons, List.filter_nil, List.length_nil,
        ite_true, ↓reduceIte,
        ownSettingsWire] at f t ⊢
      omega

theorem keeps_receiveGoaway (c : Connection) (last : Nat) (e : ErrorCode) :
    Keeps c (ReceiveGoaway c last e) := keeps_same _ rfl rfl rfl rfl

theorem keeps_shutdown (c : Connection) (last : Nat) : Keeps c (Shutdown c last) :=
  keeps_same _ rfl rfl rfl rfl

/-- Losing the transport closes it. -/
theorem keeps_transportLost (c : Connection) : Keeps c (TransportLost c) := by
  intro _ t
  simp [TransportLost] at t

macro "keeps_split" : tactic => `(tactic| repeat' (apply keeps_ite <;> intro _))

macro "keeps_leaf" : tactic => `(tactic| first
  | exact keeps_quiet _ _
  | exact keeps_fail _ _
  | exact keeps_same _ rfl rfl rfl rfl
  | exact keeps_reset _ _ _ _
  | exact keeps_establish _ _ _ _
  | exact keeps_debit_discard _ _ _ _
  | exact keeps_receiveGoaway _ _ _
  | exact keeps_receiveSettings _ _
  | exact keeps_receiveAck _
  | exact keeps_shutdown _ _
  | exact keeps_transportLost _
  | exact (keeps_debit _ _ _ _).establish _ _
  | exact (keeps_debit_discard _ _ _ _).put _ _
  | (apply keeps_same <;> split <;> rfl))

set_option maxHeartbeats 2000000 in
theorem keeps_acceptFrame (c : Connection) (d : Direction) (id : Nat) (m : Message) :
    Keeps c (AcceptFrame c d id m) := by
  unfold AcceptFrame
  dsimp only [Id.run, Pure.pure]
  apply keeps_ite <;> intro zero
  · cases m <;> dsimp only <;> keeps_split
    all_goals keeps_leaf
  · cases m <;> dsimp only <;> keeps_split
    all_goals keeps_leaf

theorem keeps_closed (ch : Choice) (c : Connection) (id : Nat) (m : Message) :
    Keeps c (Closed ch c id m) := by
  unfold Closed
  generalize choice : (if ClosedPermitted c id m ch.closed then ch.closed else ClosedDefault c id m) = p
  cases p
  · exact keeps_acceptFrame c .receive id m
  · exact (keeps_debit_discard c .receive m _).put id _
  · exact keeps_fail c _
  · exact keeps_fail c _

theorem keeps_handleFrame (ch : Choice) (c : Connection) (d : Direction) (id : Nat) (m : Message) :
    Keeps c (HandleFrame ch c d id m) := by
  unfold HandleFrame
  dsimp only
  apply keeps_ite <;> intro _
  · exact keeps_fail c _
  apply keeps_ite <;> intro _
  · exact keeps_debit_discard c d m _
  cases error : FrameError c d id m with
  | none =>
    apply keeps_ite <;> intro _
    · exact keeps_closed ch c id m
    · exact keeps_acceptFrame c d id m
  | some fault =>
    cases fault with
    | blocked => exact keeps_quiet c {}
    | connection e => exact keeps_fail c e
    | stream e =>
      cases m <;> dsimp only <;> keeps_split
      all_goals first
        | exact keeps_fail c _
        | exact (keeps_debit_discard c d _ {}).trans (keeps_reset _ id _ true) (by simp [sent, ownSettingsWire, Reset])

theorem keeps_protocolFault (ch : Choice) (c : Connection) (id : Nat) (last : Bool) :
    Keeps c (ProtocolFault ch c id last) := by
  unfold ProtocolFault
  dsimp only
  apply keeps_ite <;> intro _
  · exact keeps_closed ch c id (.headers last)
  apply keeps_ite <;> intro _
  · exact keeps_fail c .protocolError
  apply keeps_ite <;> intro _
  · exact (keeps_establish c {} id _).trans (keeps_reset _ id .protocolError true) (by simp [sent, ownSettingsWire, Reset])
  · exact keeps_reset c id .protocolError true

theorem keeps_malformedHeaders (ch : Choice) (c : Connection) (id : Nat) (last : Bool) :
    Keeps c (MalformedHeaders ch c id last) := by
  unfold MalformedHeaders
  apply keeps_ite <;> intro _
  · exact keeps_quiet c _
  cases error : FrameError c .receive id (.headers last) with
  | none => exact keeps_protocolFault ch c id last
  | some fault => exact keeps_handleFrame ch c .receive id (.headers last)

theorem keeps_malformedPromise (ch : Choice) (c : Connection) (id promised : Nat) :
    Keeps c (MalformedPromise ch c id promised) := by
  unfold MalformedPromise
  dsimp only
  generalize result : HandleFrame ch c .receive id (.pushPromise promised) = r
  obtain ⟨o, next⟩ := r
  have keeps := keeps_handleFrame ch c .receive id (.pushPromise promised)
  rw [result] at keeps
  dsimp only
  keeps_split
  all_goals first
    | exact keeps
    | (intro f; simp [Fail] at f; done)
    | exact keeps.trans (keeps_reset next promised _ true) (by simp [sent, ownSettingsWire, Reset])

theorem keeps_informational (ch : Choice) (c : Connection) (id : Nat) (last : Bool)
    (status : Nat) : Keeps c (Informational ch c id last status) := by
  unfold Informational
  dsimp only
  apply keeps_ite <;> intro _
  · exact keeps_quiet c _
  apply keeps_ite <;> intro _
  · exact keeps_malformedHeaders ch c id last
  · cases error : FrameError c .receive id (.headers false) with
    | some fault => exact keeps_handleFrame ch c .receive id (.headers false)
    | none =>
      apply keeps_ite <;> intro _
      · exact keeps_closed ch c id (.headers false)
      · exact (keeps_quiet c _).put id _

theorem keeps_sized (ch : Choice) (c : Connection) (id : Nat) (last : Bool) (n : Nat) :
    Keeps c (Sized ch c id last n) := by
  unfold Sized
  dsimp only
  apply keeps_ite <;> intro _
  · exact keeps_handleFrame ch c .receive id (.headers last)
  apply keeps_ite <;> intro _
  · exact keeps_malformedHeaders ch c id last
  · generalize result : HandleFrame ch c .receive id (.headers last) = r
    obtain ⟨o, next⟩ := r
    have keeps := keeps_handleFrame ch c .receive id (.headers last)
    rw [result] at keeps
    dsimp only
    apply keeps_ite <;> intro _
    · exact keeps.put id _
    · exact keeps

theorem keeps_update {c : Connection} {out : Output} {next : Connection} {guard : Bool}
    {id : Nat} {stream : Stream} (keeps : Keeps c (out, next)) :
    Keeps c (if guard then (out, next) else (out, Put next id stream)) := by
  split
  · exact keeps
  · exact keeps.put id stream

theorem keeps_put_if {c : Connection} {out : Output} {next : Connection} {guard : Bool}
    {id : Nat} {stream : Stream} (keeps : Keeps c (out, next)) :
    Keeps c (if guard then (out, Put next id stream) else (out, next)) := by
  split
  · exact keeps.put id stream
  · exact keeps

theorem keeps_semanticHeaders (ch : Choice) (c : Connection) (id : Nat) (last : Bool)
    (fields : Fields) : Keeps c (SemanticHeaders ch c id last fields) := by
  cases fields <;> simp only [SemanticHeaders]
  all_goals first
    | exact keeps_malformedHeaders ch c id last
    | skip
  case request head connect length =>
    apply keeps_ite <;> intro _
    · exact keeps_malformedHeaders ch c id last
    · apply keeps_update
      cases length with
      | none => exact keeps_handleFrame ch c .receive id (.headers last)
      | some n => exact keeps_sized ch c id last n
  case response status length =>
    apply keeps_ite <;> intro _
    · exact keeps_malformedHeaders ch c id last
    apply keeps_ite <;> intro _
    · exact keeps_informational ch c id last status
    apply keeps_update
    apply keeps_ite <;> intro _
    · exact keeps_handleFrame ch c .receive id (.headers last)
    · cases length with
      | none => exact keeps_handleFrame ch c .receive id (.headers last)
      | some n => exact keeps_sized ch c id last n
  case trailers pseudo =>
    apply keeps_ite <;> intro _
    · exact keeps_malformedHeaders ch c id last
    · exact keeps_handleFrame ch c .receive id (.headers last)

theorem keeps_sendHeaders (c : Connection) (id : Nat) (last : Bool) (fields : Fields) :
    Keeps c (SendHeaders c id last fields) := by
  have sendKeeps (length : Option Nat) (empty tunnel : Bool) :
      Keeps c (if (last && !empty && !tunnel && length.any (· != 0)) then ({}, c) else
        let (out, next) := HandleFrame {} c .send id (.headers last)
        if out.wire.isEmpty then (out, next) else
          (out, Put next id { Lookup next id with
            sendDeclared := if empty || tunnel then none else length.map capLength
            sendNoContent := empty, tunnel := tunnel })) := by
    apply keeps_ite <;> intro _
    · exact keeps_quiet c {}
    · have keeps := keeps_handleFrame {} c .send id (.headers last)
      cases result : HandleFrame {} c .send id (.headers last) with
      | mk out next =>
        rw [result] at keeps
        exact keeps_update keeps
  cases fields <;> simp only [SendHeaders]
  all_goals first | exact keeps_quiet c {} | skip
  case request head connect length =>
    apply keeps_ite <;> intro _
    · exact keeps_quiet c {}
    · apply keeps_update
      exact sendKeeps length false false
  case response status length =>
    apply keeps_ite <;> intro _
    · exact keeps_quiet c {}
    apply keeps_ite <;> intro _
    · apply keeps_ite <;> intro _
      · exact keeps_quiet c {}
      · exact keeps_handleFrame {} c .send id (.interim status)
    apply keeps_ite <;> intro _
    · exact keeps_quiet c {}
    · exact sendKeeps length
        (!( (Lookup c id).connectRequested && status < 300) &&
          ((Lookup c id).headRequested || status == 204 || status == 304))
        ((Lookup c id).connectRequested && status < 300)
  case trailers pseudo =>
    apply keeps_ite <;> intro _
    · exact keeps_quiet c {}
    · exact keeps_handleFrame {} c .send id (.headers last)

theorem keeps_complete (ch : Choice) (c : Connection) (id : Nat) (block : Block)
    (fields : Fields) : Keeps c (Complete ch c id block fields) := by
  cases block <;> cases fields <;> simp only [Complete]
  all_goals first
    | exact keeps_quiet c {}
    | exact keeps_handleFrame ch c .receive id _
    | exact keeps_sized ch c id _ _
    | exact keeps_informational ch c id _ _
    | exact keeps_malformedHeaders ch c id _
    | exact keeps_malformedPromise ch c id _
    | exact keeps_semanticHeaders ch c id _ _
    | skip
  apply keeps_ite <;> intro _
  · exact keeps_malformedPromise ch c id _
  · apply keeps_put_if
    exact keeps_handleFrame ch c .receive id _

theorem keeps_complete_from {c : Connection} (ch : Choice) (next : Connection) (id : Nat)
    (block : Block) (fields : Fields)
    (same : next.failure = c.failure ∧ next.transportClosed = c.transportClosed ∧
      next.unacked = c.unacked ∧ next.settingsSentAt = c.settingsSentAt) :
    Keeps c (Complete ch next id block fields) :=
  (keeps_same {} same.1 same.2.1 same.2.2.1 same.2.2.2).trans
    (keeps_complete ch next id block fields) (by simp [sent, ownSettingsWire, Reset])

theorem keeps_assemble (ch : Choice) (c : Connection) (d : Direction) (id : Nat) (m : Message) :
    Keeps c (Assemble ch c d id m) := by
  unfold Assemble
  apply keeps_ite <;> intro _
  · exact keeps_handleFrame {} c d id m
  · cases block : c.block <;> cases m <;> dsimp only
    all_goals repeat' first
      | exact keeps_fail c _
      | exact keeps_quiet c {}
      | exact keeps_reset c id .protocolError true
      | exact keeps_informational _ c _ _ _
      | exact keeps_handleFrame _ c _ _ _
      | (apply keeps_complete_from; exact ⟨rfl, rfl, rfl, rfl⟩)
      | exact keeps_same _ rfl rfl rfl rfl
      | (apply keeps_ite <;> intro _)
      | split

theorem keeps_sizeError (ch : Choice) (c : Connection) (id : Nat) (fault : SizeFault) :
    Keeps c (SizeError ch c id fault) := by
  unfold SizeError
  dsimp only
  all_goals repeat' first
    | exact keeps_fail c _
    | exact (keeps_debit_discard c .receive _ {}).trans (keeps_reset _ id _ true) (by simp [sent, ownSettingsWire, Reset])
    | exact (keeps_debit_discard c .receive _ _).put id _
    | (apply keeps_ite <;> intro _)

set_option maxHeartbeats 2000000 in
theorem keeps_advance (ch : Choice) (c : Connection) (input : Http2Spec.Input) :
    Keeps c (Advance ch c input) := by
  classical
  unfold Advance
  apply keeps_ite <;> intro _
  · exact keeps_quiet c {}
  · cases input <;> dsimp only
    all_goals repeat' first
      | exact keeps_assemble ch c _ _ _
      | exact keeps_assemble ch _ _ _ _ |>.wider (le_refl _)
      | apply (keeps_same {} rfl rfl rfl rfl).trans (keeps_assemble ch _ _ _ _)
      | exact keeps_fail c _
      | exact keeps_sizeError ch c _ _
      | exact keeps_quiet c {}
      | exact keeps_shutdown c _
      | exact keeps_transportLost c
      | exact keeps_sendHeaders c _ _ _
      | exact keeps_reset c _ _ true
      | exact keeps_same _ rfl rfl rfl rfl
      | exact (keeps_quiet c _).put _ _
      | (intro f t; simp [TransportLost] at t; done)
      | (intro f t; refine ⟨f, t, ?_⟩
         simp only [gap, sent, List.length_append, List.length_singleton, List.filter_cons,
           List.filter_nil, List.length_nil, ownSettingsWire, ↓reduceIte] at f t ⊢
         omega; done)
      | (apply keeps_ite <;> intro _)
      | split

theorem keeps_receive_post {c : Connection} (before : Connection) {out : Output}
    {next : Connection} (keeps : Keeps c (out, next)) :
    Keeps c (if next.failure.isSome || reservedCount next ≤ before.reservedLimit then (out, next) else
      match (next.streams.keys next.remoteHigh).filter
        (fun id => (next.streams id).state == .reservedRemote &&
          (before.streams id).state != .reservedRemote) with
      | [] => (out, next)
      | id :: _ =>
        let (r, final) := Reset next id .enhanceYourCalm true
        ({ wire := out.wire ++ r.wire,
           events := out.events.filter (fun e => match e with
             | .promised child _ => child != id | _ => true) ++ r.events,
           processFields := out.processFields }, final)) := by
  apply keeps_ite <;> intro _
  · exact keeps
  · split
    · exact keeps
    · exact keeps.trans (keeps_reset next _ .enhanceYourCalm true)
        (by simp [sent, ownSettingsWire, Reset])

theorem keeps_receive (ch : Choice) (s : State) (f : Frame) (decoded : Option (List Field)) :
    Keeps s.engine (receive ch s f decoded) := by
  unfold receive
  dsimp only
  apply keeps_receive_post s.engine
  apply keeps_ite <;> intro _
  · exact keeps_fail _ _
  · exact keeps_advance ch _ _

theorem keeps_receiveChecked (ch : Choice) (s : State) (f : Frame)
    (decoded : Option (List Field)) : Keeps s.engine (receiveChecked ch s f decoded) := by
  unfold receiveChecked
  dsimp only
  apply keeps_ite <;> intro _
  · exact keeps_receive ch s f decoded
  · repeat' split
    all_goals exact keeps_advance ch _ _

/-- Our own SETTINGS: one more unacknowledged frame and one more frame
    queued for the transport. -/
theorem keeps_sendSettings (c : Connection) (entries : List Setting) :
    Keeps c (sendSettings c entries) := by
  unfold sendSettings
  dsimp only
  split
  · exact keeps_quiet c {}
  · apply keeps_ite <;> intro _
    · exact keeps_quiet c {}
    · intro f t
      refine ⟨f, t, ?_⟩
      simp only [gap, sent, List.length_append, List.length_singleton, List.filter_cons,
        List.filter_nil, List.length_nil, ownSettingsWire, ↓reduceIte]
      omega

/-- The stamp a write adds only shrinks the unstamped frames. -/
theorem keeps_stamp (s : State) (c : Connection) : Keeps c ({}, stampWritten s c) := by
  intro f t
  refine ⟨f, t, ?_⟩
  simp only [stampWritten_def, gap, writtenStamps]
  repeat' split
  all_goals (try simp only [List.length_append, List.length_singleton]); omega

theorem keeps_kernelResult (ch : Choice) (s : State) (input : Input) :
    Keeps s.engine (kernelResult ch s input) := by
  cases input <;> dsimp only [kernelResult]
  all_goals repeat' first
    | exact keeps_quiet _ _
    | exact keeps_same _ rfl rfl rfl rfl
    | exact keeps_stamp s _
    | exact keeps_sendSettings _ _
    | exact keeps_receiveChecked ch s _ _
    | exact keeps_advance _ _ _
    | (apply keeps_put_if; exact keeps_advance _ _ _)
    | (apply keeps_ite <;> intro _)

/-! The wire queue. -/

theorem own_nil : own [] = 0 := rfl

theorem own_cons (t : Transmission) (xs : List Transmission) :
    own (t :: xs) = (if ownSettings t then 1 else 0) + own xs := by
  unfold own
  by_cases o : ownSettings t = true
  · rw [List.filter_cons_of_pos o]; simp [o]; omega
  · rw [List.filter_cons_of_neg o]; simp [o]

theorem own_append (a b : List Transmission) : own (a ++ b) = own a + own b := by
  simp [own, List.filter_append]

theorem own_lowered (input : Input) (xs : List Wire) :
    (xs.filter ownSettingsWire).length ≤ own (xs.map (transmission input)) := by
  have key : ∀ w, ownSettingsWire w = true → ownSettings (transmission input w) = true := by
    intro w hw
    rcases w with ⟨id, m⟩ | ⟨last, e⟩ | _
    · cases m <;> simp only [ownSettingsWire, Bool.false_eq_true] at hw
      rfl
    all_goals simp [ownSettingsWire] at hw
  induction xs with
  | nil => simp [own_nil]
  | cons w rest ih =>
    rw [List.map_cons, own_cons]
    by_cases hw : ownSettingsWire w = true
    · rw [List.filter_cons_of_pos hw, key w hw]; simp only [↓reduceIte, List.length_cons]; omega
    · rw [List.filter_cons_of_neg hw]; split <;> omega

theorem own_replaced (selected : Option ErrorCode) (debug : Bytes) (xs : List Transmission) :
    own (xs.map (replaceError selected debug)) = own xs := by
  induction xs with
  | nil => rfl
  | cons t rest ih =>
    have same : ownSettings (replaceError selected debug t) = ownSettings t := by
      rcases t with f | _ | _ | _
      · cases f <;> rfl
      all_goals rfl
    rw [List.map_cons, own_cons, own_cons, same, ih]

theorem own_kept (p : Transmission → Bool) (keeps : ∀ t, ownSettings t = true → p t = true)
    (xs : List Transmission) : own (xs.filter p) = own xs := by
  induction xs with
  | nil => rfl
  | cons t rest ih =>
    by_cases q : p t = true
    · rw [List.filter_cons_of_pos q, own_cons, own_cons, ih]
    · have o : ownSettings t = false := by
        cases o : ownSettings t
        · rfl
        · exact absurd (keeps t o) q
      rw [List.filter_cons_of_neg q, own_cons t rest, o, ih]
      simp

theorem own_drop_one (xs : List Transmission) :
    own (xs.drop 1) + (match xs.head? with | some t => if ownSettings t then 1 else 0 | none => 0) =
      own xs := by
  cases xs with
  | nil => rfl
  | cons t rest => simp only [List.drop_succ_cons, List.drop_zero, List.head?_cons, own_cons]; omega

theorem enqueue_plain (s : State) (input : Input) (c' : Connection) (new : List Transmission)
    (failure : c'.failure = none) (notDrain : input ≠ .drainWire)
    (notLost : input ≠ .transportLost) (notTerminate : input ≠ .terminate) :
    enqueue s input c' new = s.wire ++ new := by
  simp [enqueue, failure, notDrain, notLost, notTerminate]

/-- Losing the transport, or terminating, leaves the connection failed or closed. -/
theorem lost_closed (ch : Choice) (s : State) (input : Input)
    (lost : input = .transportLost ∨ input = .terminate)
    (failure : (kernelResult ch s input).2.failure = none) :
    (kernelResult ch s input).2.transportClosed = true := by
  rcases lost with rfl | rfl <;> simp only [kernelResult, Advance] at failure ⊢
  all_goals
    by_cases f : s.engine.failure.isSome = true
    · simp only [f, ↓reduceIte] at failure; simp_all
    · by_cases t : s.engine.transportClosed = true
      · simp [f, t]
      · simp [f, t, TransportLost] at failure ⊢

theorem baseAdvance_wire (ch : Choice) (s : State) (input : Input) :
    ∃ extension : List Transmission, (baseAdvance ch s input).wire =
      enqueue s input (kernelResult ch s input).2
        ((kernelResult ch s input).1.wire.map (transmission input) ++ extension) :=
  ⟨_, rfl⟩

/-- A step other than a write, ending open: the unstamped frames grow by no
    more than the SETTINGS frames it queues. -/
theorem baseAdvance_gap (ch : Choice) (s : State) (input : Input) (notDrain : input ≠ .drainWire)
    (failure : (baseAdvance ch s input).engine.failure = none)
    (closed : (baseAdvance ch s input).engine.transportClosed = false) :
    s.engine.failure = none ∧ s.engine.transportClosed = false ∧
      gap (baseAdvance ch s input).engine + own s.wire ≤
        gap s.engine + own (baseAdvance ch s input).wire := by
  rw [kernelResult_engine] at failure closed ⊢
  have notLost : input ≠ .transportLost ∧ input ≠ .terminate := by
    constructor <;> intro same <;> have := lost_closed ch s input (by simp [same]) failure <;>
      simp_all
  obtain ⟨sf, st, g⟩ := keeps_kernelResult ch s input failure closed
  obtain ⟨extension, wire⟩ := baseAdvance_wire ch s input
  rw [wire, enqueue_plain s input _ _ failure notDrain notLost.1 notLost.2, own_append, own_append]
  have lowered := own_lowered input (kernelResult ch s input).1.wire
  refine ⟨sf, st, ?_⟩
  simp only [sent] at g
  omega

/-- A write stamps the frame it took exactly when that frame is one of our
    SETTINGS frames still waiting for its stamp. -/
theorem writtenStamps_length_eq (s : State) (c : Connection) :
    (writtenStamps s c).length = c.settingsSentAt.length +
      (if (match s.wire.head? with | some t => ownSettings t | none => false) &&
          decide (c.settingsSentAt.length < c.unacked.length) then 1 else 0) := by
  unfold writtenStamps
  cases head : s.wire.head? with
  | none => simp
  | some t =>
    rcases t with f | _ | _ | _
    · cases f
      case settings ack entries =>
        cases ack
        · by_cases room : c.settingsSentAt.length < c.unacked.length <;> simp [room, ownSettings]
        · simp [ownSettings]
      all_goals simp [ownSettings]
    all_goals simp [ownSettings]

theorem pending_drainWire (ch : Choice) (s : State) (h : Timed s) :
    Timed (baseAdvance ch s .drainWire) := by
  intro f t
  change gap (stampWritten s s.engine) ≤ own (enqueue s .drainWire (stampWritten s s.engine) [])
  have f' : s.engine.failure = none := f
  have t' : s.engine.transportClosed = false := t
  have before := h f' t'
  have drop := own_drop_one s.wire
  simp only [enqueue, beq_self_eq_true, ↓reduceIte, List.append_nil, stampWritten_def]
  simp only [reduceCtorEq, beq_iff_eq, Bool.or_false, f', Option.isSome_none,
    Bool.false_and, ↓reduceIte]
  change gap { s.engine with settingsSentAt := writtenStamps s s.engine } ≤ own (s.wire.drop 1)
  have stamps := writtenStamps_length_eq s s.engine
  simp only [gap] at before ⊢
  cases head : s.wire.head? with
  | none => simp only [head] at drop stamps ⊢; omega
  | some w =>
    simp only [head] at drop stamps ⊢
    by_cases o : ownSettings w = true
    · simp only [o, ↓reduceIte, Bool.true_and] at drop stamps
      by_cases room : s.engine.settingsSentAt.length < s.engine.unacked.length
      · simp only [room, decide_true, ↓reduceIte] at stamps; omega
      · simp only [room, decide_false, Bool.false_eq_true, ↓reduceIte] at stamps; omega
    · simp only [o, Bool.false_eq_true, ↓reduceIte, Bool.false_and] at drop stamps
      omega

theorem timed_baseAdvance (ch : Choice) (s : State) (input : Input) (h : Timed s) :
    Timed (baseAdvance ch s input) := by
  by_cases drain : input = .drainWire
  · subst drain; exact pending_drainWire ch s h
  · intro f t
    obtain ⟨sf, st, g⟩ := baseAdvance_gap ch s input drain f t
    have before := h sf st
    change gap _ ≤ own _
    change gap s.engine ≤ own s.wire at before
    omega

/-- What `attempted` needs of the batch it runs before queueing it. -/
def Batch (s : State) (input : Input) (b : State) : Prop :=
  (b.engine.failure = none → b.engine.transportClosed = false →
    s.engine.failure = none ∧ s.engine.transportClosed = false ∧
      gap b.engine ≤ gap s.engine + own b.wire) ∧
  ((input = .transportLost ∨ input = .terminate) → b.engine.failure = none →
    b.engine.transportClosed = true)

theorem batch_base (ch : Choice) (s : State) (input : Input) (notDrain : input ≠ .drainWire) :
    Batch s input (baseAdvance ch { s with wire := [], events := [], processFields := [] } input) := by
  refine ⟨?_, ?_⟩
  · intro f t
    obtain ⟨sf, st, g⟩ := baseAdvance_gap ch _ input notDrain f t
    simp only [own_nil] at g
    exact ⟨sf, st, by omega⟩
  · intro lost f
    rw [kernelResult_engine] at f ⊢
    exact lost_closed ch _ input lost f

theorem batch_fail (s : State) (input : Input) (e : ErrorCode) (w : List Transmission)
    (rest : State) :
    Batch s input { rest with engine := (Fail s.engine e).2, wire := w } := by
  refine ⟨?_, ?_⟩ <;> intro _ f <;> simp [Fail] at f

theorem timed_ite {p : Prop} [Decidable p] {a b : State}
    (ha : p → Timed a) (hb : ¬p → Timed b) : Timed (if p then a else b) := by
  split <;> first | apply ha; assumption | apply hb; assumption

theorem batch_ite {s : State} {input : Input} {p : Prop} [Decidable p] {a b : State}
    (ha : p → Batch s input a) (hb : ¬p → Batch s input b) :
    Batch s input (if p then a else b) := by
  split <;> first | apply ha; assumption | apply hb; assumption

theorem timed_final (s b : State) (input : Input) (g : ErrorCode → ErrorCode)
    (W : List Transmission) (events : List Notice) (fields : List Nat)
    (fragments : Fragments) (h : Timed s) (batch : Batch s input b)
    (more : own b.wire ≤ own W) (notDrain : input ≠ .drainWire) :
    Timed { b with
      engine := { b.engine with failure := b.engine.failure.map g }
      wire := enqueue s input { b.engine with failure := b.engine.failure.map g } W
      events := events
      processFields := fields
      fragments := fragments } := by
  intro f t
  have bf : b.engine.failure = none := by
    simpa only [Option.map_eq_none_iff] using f
  have bt : b.engine.transportClosed = false := t
  obtain ⟨sf, st, g'⟩ := batch.1 bf bt
  have notLost : input ≠ .transportLost ∧ input ≠ .terminate := by
    constructor <;> intro same <;> have := batch.2 (by simp [same]) bf <;> simp_all
  have before := h sf st
  change gap s.engine ≤ own s.wire at before
  change gap b.engine ≤ own (enqueue s input _ W)
  rw [enqueue_plain s input _ W f notDrain notLost.1 notLost.2, own_append]
  omega

theorem own_batch (selected : Option ErrorCode) (debug : Bytes) (response : List Transmission)
    (base : List Transmission) (dropGoaway : Bool) :
    own base ≤ own (if dropGoaway then (response ++ base.map (replaceError selected debug)).filter
        (fun f => match f with | .frame (.goaway _ _ _) => false | _ => true)
      else response ++ base.map (replaceError selected debug)) := by
  have keeps : ∀ t, ownSettings t = true →
      (fun f => match f with | .frame (.goaway _ _ _) => false | _ => true) t = true := by
    intro t o
    rcases t with fr | _ | _ | _
    · cases fr <;> simp_all [ownSettings]
    all_goals rfl
  split
  · rw [own_kept _ keeps, own_append, own_replaced]; omega
  · rw [own_append, own_replaced]; omega

theorem timed_attempted (options : Options) (s : State) (input : Input) (h : Timed s) :
    Timed (attempted options s input) := by
  classical
  unfold attempted
  split
  all_goals try exact timed_baseAdvance options.receiver s _ h
  have notDrain : input ≠ .drainWire := by
    intro same
    subst same
    contradiction
  try dsimp only
  apply timed_ite <;> intro _
  · exact h
  · let safeBatch : State :=
      if (SettingsMemory.paddingErrorFor options input || SettingsMemory.overloadedFor s input) &&
          s.engine.failure.isNone && !s.engine.transportClosed then
        { s with
          engine := (Fail s.engine (if SettingsMemory.paddingErrorFor options input then
            .protocolError else .enhanceYourCalm)).2
          wire := (Fail s.engine (if SettingsMemory.paddingErrorFor options input then
            .protocolError else .enhanceYourCalm)).1.wire.map (transmission input)
          events := (Fail s.engine (if SettingsMemory.paddingErrorFor options input then
            .protocolError else .enhanceYourCalm)).1.events.map (fun event => Notice.mk event none [])
          processFields := [] }
      else baseAdvance options.receiver { s with wire := [], events := [], processFields := [] } input
    have batch : Batch s input safeBatch := by
      dsimp only [safeBatch]
      apply batch_ite <;> intro _
      · exact batch_fail s input _ _ { s with events := _, processFields := [] }
      · exact batch_base options.receiver s input notDrain
    refine timed_final s safeBatch input _ _ _ _ _ h batch ?_ notDrain
    exact own_batch _ _ _ _ _

theorem timed_proposed (options : Options) (s : State) (input : Input) (h : Timed s) :
    Timed (proposed options s input) := by
  unfold proposed
  repeat' apply timed_ite <;> intro _
  all_goals first
    | exact h
    | exact timed_attempted options s input h
    | (intro f; simp [overflowed, Fail] at f)

theorem timed_advance (options : Options) (s : State) (input : Input) (h : Timed s) :
    Timed (advance options s input) := by
  unfold advance
  split
  · exact timed_proposed options s input h
  · exact h

/-- The constructor queues our first SETTINGS frame, unstamped. -/
theorem timed_start (cfg : Config) (s : State) (started : cfg.start = some s) : Timed s := by
  unfold Config.start initial at started
  split at started
  · cases started
    intro _ _
    simp [gap, Initial, own, ownSettings, List.filter_cons]
  · cases started

/-- RFC 9113 section 6.5.3, at every reachable state of an open connection:
    each unacknowledged SETTINGS frame of ours without a running timer is
    still queued, unwritten. -/
theorem reachable_timed {σ : Type} (e : Engine σ) (ob : Obligations e) (cfg : Config) (s : σ)
    (reachable : e.Reachable cfg s) : Timed (e.view s) := by
  induction reachable with
  | start s started =>
    have agreement := ob.start cfg
    rw [started] at agreement
    exact timed_start cfg (e.view s) agreement.symm
  | step s input reachable ih =>
    obtain ⟨options, _, advanced⟩ := ob.step cfg s input reachable
    rw [← advanced]
    exact timed_advance options (e.view s) input ih

/-- With none of our SETTINGS frames queued, every unacknowledged one has
    its timer running: one stamp per frame. -/
theorem reachable_stamped {σ : Type} (e : Engine σ) (ob : Obligations e) (cfg : Config) (s : σ)
    (reachable : e.Reachable cfg s) (failure : (e.view s).engine.failure = none)
    (closed : (e.view s).engine.transportClosed = false)
    (written : (e.view s).wire.filter ownSettings = []) :
    (e.view s).engine.settingsSentAt.length = (e.view s).engine.unacked.length := by
  have timed := reachable_timed e ob cfg s reachable failure closed
  have bound := (SettingsMemory.reachable_settings_state_within e ob cfg s reachable).1.metadata
  simp only [own, written, List.length_nil] at timed
  have := bound.timestamps
  omega

#print axioms keeps_advance
#print axioms keeps_kernelResult
#print axioms timed_advance
#print axioms reachable_timed
#print axioms reachable_stamped

end Http2Spec.Interface.SettingsPending
