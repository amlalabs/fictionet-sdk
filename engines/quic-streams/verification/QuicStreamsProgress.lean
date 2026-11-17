module
public import QuicStreamsMemory
@[expose] public section

/-!
# QUIC streams: no deadlock (spec done check 4)

The engine holds no queue of its own: each transition hands its output batch
to the caller (`MachineStep`'s effect list), so there is nothing to drain
before the next input. What has to hold is that no reachable state refuses an
input that can arrive, and that time can always pass:

* every frame from the peer is accepted, with every valid receiver choice;
* every acknowledgement and loss report from recovery is accepted;
* every tick is accepted, and so is the connection's close report;
* while the connection is open, an application open request is always
  answered, with a new stream or with a blocked report (RFC 9000 section 4.6);
* a stream whose two parts are terminal can always be retired, and an
  application waiting on exhausted credit can always be told (2.4, 3.4).
-/

namespace QuicStreamSpec

open scoped Classical

noncomputable section

/-- A receiver choice that takes none of the options RFC 9000 leaves open. -/
def plainChoice : Choice :=
  { rejectChangedData := false, ignoreUnopened := false, keepAfterReset := false,
    suppressReset := false, deferReset := false, resetCode := none,
    reportFinalSize := true, closeCode := .protocolViolation }

theorem plainChoice_valid : plainChoice.Valid := by
  intro code h
  cases h

/-- RFC 9000 section 2.1: the stream type an endpoint opens in a direction. -/
def ownKind (m : Machine) (dir : Dir) : Nat :=
  (if m.server then 1 else 0) + (if dir = .uni then 2 else 0)

theorem ownKind_lt (m : Machine) (dir : Dir) : ownKind m dir < 4 := by
  unfold ownKind
  split <;> split <;> omega

/-- While the connection is open, an open request is answered in every state
that keeps the stream-count facts: with the next stream of the type while the
peer's limit allows one, otherwise with STREAMS_BLOCKED and a blocked report
(RFC 9000 sections 2.1 and 4.6). -/
theorem open_answered {m : Machine} (b : Bounded m) (live : m.closed = false) (dir : Dir) :
    ∃ e m', MachineStep m (.open dir) e m' := by
  by_cases room : m.nextNames (ownKind m dir) < m.nameLimit (ownKind m dir)
  · have limits := b.names.limits (ownKind m dir) (ownKind_lt m dir)
    exact ⟨_, _, .open (k := ownKind m dir) live rfl ⟨room, by omega⟩ rfl⟩
  · exact ⟨_, _, .blocked (k := ownKind m dir) live rfl (by omega)⟩

/-- Spec done check 4: no reachable state refuses an input that can arrive,
and time can always pass. -/
theorem reachable_progress {m : Machine} (r : Reachable m) :
    (∀ (f : Frame) (c : Choice), c.Valid → ∃ e m', MachineStep m (.receive f) e m') ∧
    (∀ sentAt f, ∃ e m', MachineStep m (.acknowledge sentAt f) e m') ∧
    (∀ sentAt f, ∃ e m', MachineStep m (.lost sentAt f) e m') ∧
    (∀ elapsed count, ∃ e m', MachineStep m (.tick elapsed count) e m') ∧
    (∃ e m', MachineStep m .closed e m') ∧
    (m.closed = false → ∀ dir, ∃ e m', MachineStep m (.open dir) e m') :=
  ⟨fun f c valid => ⟨(input c m f).2, (input c m f).1, .receive valid⟩,
    fun _ f => ⟨_, _, .acknowledge (f := f)⟩,
    fun _ f => ⟨_, _, .lost (f := f)⟩,
    fun _ _ => ⟨_, _, .tick⟩,
    ⟨_, _, .closed⟩,
    fun live dir => open_answered (reachable_bounded r) live dir⟩

/-- Every reachable state has a successor that is itself reachable, so no run
ends: time advances from any state. -/
theorem reachable_tick {m : Machine} (r : Reachable m) (elapsed count : Nat) :
    ∃ m', MachineStep m (.tick elapsed count) [] m' ∧ Reachable m' ∧
      m'.nowMs = m.nowMs + elapsed :=
  ⟨_, .tick, .step r .tick, rfl⟩

/-- A frame from the peer is never left pending: the step that takes it exists
for the plain choice, and its result is reachable. -/
theorem reachable_receive {m : Machine} (r : Reachable m) (f : Frame) :
    ∃ e m', MachineStep m (.receive f) e m' ∧ Reachable m' :=
  ⟨_, _, .receive plainChoice_valid, .step r (.receive (f := f) plainChoice_valid)⟩

/-- RFC 9000 sections 2.4 and 3.4: whenever the closed notification is owed
(`RetirementNeeded`), the step that delivers it is enabled. -/
theorem retirement_enabled {m : Machine} {id : Nat} (need : RetirementNeeded id m) :
    ∃ m', MachineStep m (.retire id) [.deliver (.closed id)] m' := by
  obtain ⟨live, s, member, send, receive, first⟩ := need
  exact ⟨_, .retire live member send receive first⟩

/-- RFC 9000 section 2.4: whenever the write-blocked notification is owed
(`WriteBlockedNotificationNeeded`), the step that delivers it is enabled. -/
theorem write_blocked_enabled {m : Machine} (r : Reachable m) {id : Nat}
    (need : WriteBlockedNotificationNeeded id m) :
    ∃ m', MachineStep m (.notifyWriteBlocked id) [.deliver (.writeBlocked id)] m' := by
  obtain ⟨live, s, member, waiting, blocked, first⟩ := need
  have key := ((reachable_bounded r).names.keyed id s member).1
  subst key
  exact ⟨_, .notifyWriteBlocked live member waiting blocked first⟩

#print axioms reachable_progress
#print axioms reachable_tick
#print axioms reachable_receive
#print axioms retirement_enabled
#print axioms write_blocked_enabled

end

end QuicStreamSpec
