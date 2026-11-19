import Http2EngineSpec.Resources

namespace Http2Spec.Interface.Histories

def ClosedSnapshot (c : Connection) : List Nat :=
  (c.streams.keys (max c.localHigh c.remoteHigh)).filter
    fun id => (c.streams id).state != .idle && RfcState (c.streams id).state == .closed

theorem closed_snapshot_bound (c : Connection) : (ClosedSnapshot c).length ≤ stored c := by
  unfold ClosedSnapshot stored
  rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
  apply List.countP_mono_left
  intro id _ closed
  simp only [bne_iff_ne, ne_eq]
  intro erased
  simp [erased] at closed

/-- Pending PING metadata is bounded independently of whether ACKs arrive.
    Each snapshot names only stored records at the time the PING was sent. -/
structure PingsBounded (c : Connection) (streamLimit : Nat) : Prop where
  pings : c.pings.length ≤ PingLimit
  snapshots : c.pingClosed.length ≤ PingLimit
  streams : ∀ p ∈ c.pingClosed, p.2.length ≤ streamLimit

theorem PingsBounded.same {c next : Connection} {limit : Nat} (h : PingsBounded c limit)
    (pings : next.pings = c.pings) (snapshots : next.pingClosed = c.pingClosed) :
    PingsBounded next limit := by
  exact ⟨by rw [pings]; exact h.pings, by rw [snapshots]; exact h.snapshots,
    by rw [snapshots]; exact h.streams⟩

theorem ping_sent_bounded (c : Connection) (x limit : Nat)
    (bound : PingsBounded c limit) (streams : stored c ≤ limit) :
    PingsBounded (HandleFrame {} c .send 0 (.ping x)).2 limit := by
  have tracked : (HandleFrame {} c .send 0 (.ping x)).2.pingClosed =
      (c.pingClosed ++ [(x, ClosedSnapshot c)]).drop
        ((c.pingClosed ++ [(x, ClosedSnapshot c)]).length - PingLimit) := by
    simp [HandleFrame, control_not_ignored, FrameError, AcceptFrame, MaxWindow, ClosedSnapshot]
  refine ⟨?_, ?_, ?_⟩
  · rw [(ping_sent_outstanding (ch := {}) c x).1]
    exact recent_bounded _
  · rw [tracked]
    simp only [List.length_drop]
    omega
  · intro p member
    rw [tracked] at member
    have before := List.mem_of_mem_drop member
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at before
    rcases before with old | rfl
    · exact bound.streams p old
    · exact (closed_snapshot_bound c).trans streams

theorem ping_ack_bounded (c : Connection) (x limit : Nat) (bound : PingsBounded c limit) :
    PingsBounded (HandleFrame {} c .receive 0 (.pingAck x)).2 limit := by
  by_cases present : x ∈ c.pings
  · rw [(ping_ack_matches (ch := {}) c x).1 present]
    refine ⟨List.length_erase_le.trans bound.pings,
      List.length_eraseP_le.trans bound.snapshots, ?_⟩
    intro p member
    exact bound.streams p (List.mem_of_mem_eraseP member)
  · rw [(ping_ack_matches (ch := {}) c x).2 present]
    exact bound

/-- SETTINGS state includes the ordered wire entries and their timestamps,
    not only the fixed-size value snapshots. A frame is stamped when the
    transport takes it, so this memory bound allows fewer stamps than
    frames; `SettingsPending.reachable_timed` proves the unstamped ones are
    still queued. -/
structure SettingsBounded (c : Connection) : Prop where
  settings : c.unacked.length ≤ c.settingsLimit
  timestamps : c.settingsSentAt.length ≤ c.unacked.length
  entries : c.unackedEntries.length = c.unacked.length
  entrySizes : ∀ xs ∈ c.unackedEntries, 6 * xs.length ≤ MaxFrame
  waiting : c.waiting = none

theorem SettingsBounded.same {c next : Connection} (h : SettingsBounded c)
    (settings : next.unacked = c.unacked) (times : next.settingsSentAt = c.settingsSentAt)
    (entries : next.unackedEntries = c.unackedEntries) (limit : next.settingsLimit = c.settingsLimit)
    (waiting : next.waiting = c.waiting) : SettingsBounded next := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [settings, limit]; exact h.settings
  · rw [times, settings]; exact h.timestamps
  · rw [entries, settings]; exact h.entries
  · rw [entries]; exact h.entrySizes
  · rw [waiting]; exact h.waiting

/-- RFC 9113 section 6.5.3: starting a written frame's timer keeps at most
    one stamp per unacknowledged frame. -/
theorem SettingsBounded.stamp {c : Connection} (h : SettingsBounded c) (s : State) :
    SettingsBounded (stampWritten s c) :=
  ⟨h.settings, writtenStamps_length s c h.timestamps, h.entries, h.entrySizes, h.waiting⟩

theorem send_settings_bounded (c : Connection) (ps : List Setting)
    (bound : SettingsBounded c) (peerFrame : c.peerSettings.maxFrameSize ≤ MaxFrame) :
    SettingsBounded (sendSettings c ps).2 := by
  unfold sendSettings
  dsimp only
  split
  · exact bound
  · rename_i v advertisedAs
    split
    · exact bound
    · rename_i allowed
      simp at allowed
      have room : c.unacked.length < c.settingsLimit := allowed.2.2.1
      have size : ps.length * 6 ≤ c.peerSettings.maxFrameSize := allowed.2.2.2.2.1
      refine ⟨by simp; omega, ?_, ?_, ?_, bound.waiting⟩
      · have := bound.timestamps
        simp only [List.length_append, List.length_singleton]
        omega
      · simpa using bound.entries
      · intro xs member
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at member
        rcases member with old | rfl
        · exact bound.entrySizes xs old
        · simpa [Nat.mul_comm] using size.trans peerFrame

theorem ack_settings_bounded (c : Connection) (bound : SettingsBounded c) :
    SettingsBounded (ReceiveAck c).2 := by
  cases pending : c.unacked with
  | nil => simpa [ReceiveAck, pending] using bound
  | cons v rest =>
    simp only [ReceiveAck, pending, bound.waiting]
    refine ⟨?_, ?_, ?_, ?_, by simp [LocalWindow]⟩
    · have before := bound.settings
      rw [pending] at before
      simp only [List.length_cons] at before
      change rest.length ≤ c.settingsLimit
      omega
    · change (c.settingsSentAt.drop 1).length ≤ rest.length
      have stamps := bound.timestamps
      rw [pending] at stamps
      simp only [List.length_drop, List.length_cons] at stamps ⊢
      omega
    · change (c.unackedEntries.drop 1).length = rest.length
      rw [List.length_drop, bound.entries, pending]
      simp
    · intro xs member
      exact bound.entrySizes xs (List.mem_of_mem_drop member)

theorem start_settings_bounded (cfg : Config) (s : State) (started : cfg.start = some s) :
    SettingsBounded s.engine := by
  unfold Config.start initial at started
  split at started
  · rename_i valid
    simp only [Bool.and_eq_true, decide_eq_true_eq] at valid
    injection started with same
    subst same
    refine ⟨?_, Nat.zero_le _, rfl, ?_, rfl⟩
    · change 1 ≤ cfg.outstandingSettingsLimit
      omega
    · intro xs member
      change xs ∈ [Entries cfg.role cfg.ours] at member
      simp only [List.mem_singleton] at member
      subst xs
      cases role : cfg.role <;> cases concurrent : cfg.ours.maxConcurrentStreams <;>
        cases headers : cfg.ours.maxHeaderListSize <;>
        simp [Entries, concurrent, headers] <;> decide
  · cases started

theorem start_pings_bounded (cfg : Config) (s : State) (started : cfg.start = some s) :
    PingsBounded s.engine cfg.storedStreamLimit := by
  unfold Config.start initial at started
  split at started
  · injection started with same
    subst same
    refine ⟨?_, ?_, by intro p member; cases member⟩
    · change 0 ≤ PingLimit; decide
    · change 0 ≤ PingLimit; decide
  · cases started

#print axioms ping_sent_bounded
#print axioms ping_ack_bounded
#print axioms send_settings_bounded
#print axioms ack_settings_bounded
#print axioms start_settings_bounded
#print axioms start_pings_bounded

end Http2Spec.Interface.Histories
