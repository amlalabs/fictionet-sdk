import QuicConnDuties
import QuicConnTrackedWitness

/-!
# Duties: witnesses (RFC 9000 sections 12.2 and 13.2.1)

* `stalledRun`: the server of `QuicConnTrackedWitness` receives the client's
  Initial and then lets the clock move. The acknowledgment is due at once
  (an Initial packet is acknowledged immediately) and `sendA0` could send it,
  so the trace breaks `Urgent` (`stalled_not_urgent`): an engine that does
  nothing cannot meet the contract.
* `ackTrace`: the same server answers three client Initial packets with
  ACK-only packets, then the clock moves. It meets `Urgent` and `AckPunctual`,
  and `ack_by_deadline` applies to the first acknowledgment; the step that
  meets it is step 1 (`ack_step_named`).
* `small_initial_stuck`: a reachable client that built an Initial datagram of
  100 bytes. The flush duty is due and no step meets it, ever, since
  `Step.flush` needs a client's Initial datagram to reach 1200 bytes (RFC 9000
  section 14.1) and nothing stops `Step.send` from building a shorter one. This
  is a hole in `Step` that `flush_enabled` found; it is reported, not patched.
-/

namespace QuicConnSpec.DutiesWitness

open QuicSpec
open QuicConnSpec
open QuicConnSpec.TrackedWitness

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

theorem server_start : ∃ role aead config localId original peer token address validatedToken,
    (InitialChoice role localId original peer ∧ LocalValid config ∧
      (role = .client → config.originalVersion ∈ config.versions ∧
        config.compatibleVersions.Sublist config.versions)) ∧
    s0 = initial role aead config localId original peer token address validatedToken :=
  ⟨.server, .aes128Gcm, cfg, own, cid, [], [], addr, true,
    ⟨by simp [InitialChoice, cid, own], cfg_valid, fun h => by cases h⟩, rfl⟩

/-- The output of `Step.clock` at `s` for the time `now`. -/
def clockOut (s : Machine) (now : Nat) : List Effect :=
  if (s.recoveryDeadline.isSome && decide (s.recoveryDeadline.getD 0 ≤ max s.now now))
  then [.recoveryTime] else []

/-- The state after `Step.clock`. -/
def ticked (s : Machine) (now : Nat) : Machine :=
  { expirePaths s (max s.now now) with now := max s.now now }

theorem s1_now : s1.now = 0 := by ssimp

theorem s1_owed : s1.ackOwed .initial 0 = some 0 := by ssimp

theorem s1_live : Live s1.phase := by ssimp

theorem clock1 : Step s1 (.clock 1) (clockOut s1 1) (ticked s1 1) :=
  .clock (by ssimp) (by ssimp) (by simp only [IdleDue, EffectiveIdle]; ssimp)

/-! ## `stalledRun` -/

/-- The server receives the client's Initial, then the clock moves to 1. -/
noncomputable def stalledRun : Trace where
  steps := 2
  state n := if n = 0 then s0 else if n = 1 then s1 else ticked s1 1
  event n := if n = 0 then .packet p0 else .clock 1
  output n := if n = 0 then Classical.choose recv0 else clockOut s1 1
  start := by simpa using server_start
  valid n lt := by
    match n, lt with
    | 0, _ => simpa using Classical.choose_spec recv0
    | 1, _ => simpa using clock1

/-- RFC 9000 section 13.2.1: the owed acknowledgment of Initial 0 is due at
step 1, `sendA0` meets it, and step 1 moves the clock. So doing nothing
breaks the contract. -/
theorem stalled_not_urgent : ¬ Urgent stalledRun := by
  intro urgent
  have adv : Advances stalledRun 1 :=
    ⟨by decide, 1, by simp [stalledRun], by simp [stalledRun, s1_now]⟩
  have due : Due (stalledRun.state 1) (.ack .initial 0) := by
    show Due s1 (.ack .initial 0)
    exact ⟨s1_live, 0, s1_owed, by rw [s1_now]⟩
  apply urgent 1 adv (.ack .initial 0) trivial due
  show Enabled s1 (.ack .initial 0)
  exact ⟨_, _, _, sendA0, 0, 100, shdr 0, ackTo 0, rfl, by simp [sendOut],
    .ack 0 0 0 [] none, by simp [ackTo],
    by simp [Frame.ackCovers, Frame.ackRanges, AckIntervals, AckTail]⟩

/-! ## `ackTrace` -/

noncomputable def ackState : Nat → Machine
  | 0 => s0 | 1 => s1 | 2 => s2 | 3 => s3 | 4 => s4 | 5 => s5 | 6 => s6 | 7 => s7
  | 8 => s8 | 9 => s9 | _ => ticked s9 1

def ackEvent : Nat → Event
  | 0 => .packet p0 | 1 => .send .initial 0 100 (shdr 0) (ackTo 0) | 2 => .flush 100
  | 3 => .packet p1 | 4 => .send .initial 1 100 (shdr 1) (ackTo 1) | 5 => .flush 100
  | 6 => .packet p2 | 7 => .send .initial 2 100 (shdr 2) (ackTo 2) | 8 => .flush 100
  | _ => .clock 1

noncomputable def ackOutput : Nat → List Effect
  | 0 => Classical.choose recv0 | 1 => sendOut s1 .initial 0 100 (shdr 0) (ackTo 0)
  | 2 => [.datagram 100 addr]
  | 3 => Classical.choose recv1 | 4 => sendOut s4 .initial 1 100 (shdr 1) (ackTo 1)
  | 5 => [.datagram 100 addr]
  | 6 => Classical.choose recv2 | 7 => sendOut s7 .initial 2 100 (shdr 2) (ackTo 2)
  | 8 => [.datagram 100 addr]
  | _ => clockOut s9 1

theorem clock9 : Step s9 (.clock 1) (clockOut s9 1) (ticked s9 1) :=
  .clock (by ssimp) (by ssimp) (by simp only [IdleDue, EffectiveIdle]; ssimp)

/-- The server answers three client Initial packets with ACK-only packets,
then the clock moves to 1. -/
noncomputable def ackTrace : Trace where
  steps := 10
  state := ackState
  event := ackEvent
  output := ackOutput
  start := server_start
  valid n lt := by
    match n, lt with
    | 0, _ => exact Classical.choose_spec recv0
    | 1, _ => exact sendA0
    | 2, _ => exact sflush0
    | 3, _ => exact Classical.choose_spec recv1
    | 4, _ => exact sendA1
    | 5, _ => exact sflush1
    | 6, _ => exact Classical.choose_spec recv2
    | 7, _ => exact sendA2
    | 8, _ => exact sflush2
    | 9, _ => exact clock9

theorem s9_owed_none (sp : Space) (n : Nat) : s9.ackOwed sp n = none := by
  cases h : s9.ackOwed sp n with
  | none => rfl
  | some d =>
    have within := (reachable_bounded s9_reachable).receive.owed sp n (by rw [h]; simp)
    exfalso
    cases sp
    · have three : Expected s9 .initial = 3 := by ssimp
      rw [three] at within
      have met := s9_owed_met
      match n, within.2 with
      | 0, _ => rw [met.1] at h; cases h
      | 1, _ => rw [met.2.1] at h; cases h
      | 2, _ => rw [met.2.2] at h; cases h
    all_goals exact absurd within.2 (by ssimp)

theorem s9_sent_none (sp : Space) (n : Nat) : s9.sent sp n = none := by
  cases sp <;> ssimp

/-- At the one step that moves the clock, no duty whose instant the RFC fixes
is due: the datagrams are flushed, every acknowledgment is sent, nothing is
in the sent table, and no probe, HANDSHAKE_DONE, PATH_RESPONSE, close or
CRYPTO delivery is pending. -/
theorem s9_settled : SettledOn Duty.Timed s9 := by
  intro d _ due
  cases d with
  | flush => exact absurd (by ssimp) due
  | ack sp n =>
      obtain ⟨_, deadline, owed, _⟩ := due
      rw [s9_owed_none] at owed; cases owed
  | probe sp => obtain ⟨_, owed⟩ := due; ssimp at owed
  | verdict sp n =>
      obtain ⟨_, record, sent, _⟩ := due
      rw [s9_sent_none] at sent; cases sent
  | done => obtain ⟨_, pending⟩ := due; ssimp at pending
  | response a data => obtain ⟨_, mem⟩ := due; ssimp at mem
  | close sp => obtain ⟨closing, _⟩ := due; ssimp at closing
  | deliver sp =>
      obtain ⟨_, level, data, target, nonempty, credit, _⟩ := due
      subst level
      have zero : s9.readCredit s9.tlsReadLevel = 0 := by ssimp
      rw [zero] at credit
      exact fun _ => nonempty (List.eq_nil_of_length_eq_zero (Nat.le_zero.mp credit))
  | crypto => exact absurd ‹Duty.Timed (.crypto _ _)› id
  | retire => exact absurd ‹Duty.Timed (.retire _)› id
  | announce => exact absurd ‹Duty.Timed (.announce _)› id
  | token => exact absurd ‹Duty.Timed (.token _)› id
  | stream => exact absurd ‹Duty.Timed (.stream _)› id

theorem ack_event_clock {k now : Nat} (lt : k < 10) (ev : ackEvent k = .clock now) : k = 9 := by
  match k, lt with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ => simp [ackEvent] at ev
  | 9, _ => rfl

theorem ack_urgent : Urgent ackTrace := by
  intro k ⟨lt, now, ev, _⟩
  obtain rfl := ack_event_clock lt ev
  exact s9_settled

theorem ack_punctual : AckPunctual ackTrace := by
  intro k now lt ev space number d owed _
  obtain rfl := ack_event_clock lt ev
  change s9.ackOwed space number = some d at owed
  rw [s9_owed_none] at owed; cases owed

/-- RFC 9000 section 13.2.1 on a real trace: the acknowledgment owed for the
client's Initial 0 at step 1, due at once, is on the wire before the clock
passes 0. -/
theorem ack_applied : ∃ k, 1 ≤ k ∧ k < 10 ∧ (ackTrace.state k).now ≤ 0 ∧
    (Meets (ackTrace.state k) (.ack .initial 0) (ackTrace.event k) (ackTrace.output k) ∨
      (ackTrace.state (k + 1)).discarded .initial = true ∨
      ¬ Live (ackTrace.state (k + 1)).phase ∨ Stuck ackTrace k (.ack .initial 0)) :=
  ack_by_deadline ackTrace ack_urgent ack_punctual (n := 1) (by decide) s1_owed (by
    change s1.now ≤ 0; rw [s1_now]) 10 (by decide) (Nat.le_refl _) (by
    change 0 < (ticked s9 1).now; simp [ticked])

/-- The step that meets it: step 1 sends `ACK 0`. -/
theorem ack_step_named :
    Meets (ackTrace.state 1) (.ack .initial 0) (ackTrace.event 1) (ackTrace.output 1) :=
  ⟨0, 100, shdr 0, ackTo 0, rfl, by simp [ackTrace, ackOutput, sendOut], .ack 0 0 0 [] none, by simp [ackTo],
    by simp [Frame.ackCovers, Frame.ackRanges, AckIntervals, AckTail]⟩

/-! ## A client Initial datagram that can never be flushed -/

/-- The client of `QuicConnTrackedWitness` sends its ClientHello in a
100-byte Initial packet. -/
def small : Machine := recordSend c1 .initial 0 100 (hdr 0) chFrames

theorem send_small : Step c1 (.send .initial 0 100 (hdr 0) chFrames)
    (sendOut c1 .initial 0 100 (hdr 0) chFrames) small := by
  refine .send (after := 1) ?_ ?_ (.next (by wsimp) (by decide) (fun _ => rfl)) ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (fun _ _ => atMost_empty _ (by wsimp))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals wsimp

theorem small_reachable : Reachable small := .step (.step c0_reachable write0) send_small

theorem small_datagram : small.datagram =
    [{ space := .initial, bytes := 100, eliciting := true, pathResponse := false, challenges := [],
       destinationId := cid, address := addr }] := by
  simp only [small]; wsimp

/-- RFC 9000 section 14.1 against `Step.send`: the flush duty is due at a
reachable state and no step meets it. -/
theorem small_initial_stuck : Due small .flush ∧ ¬ Enabled small .flush := by
  refine ⟨show small.datagram ≠ [] by rw [small_datagram]; simp, ?_⟩
  rintro ⟨e, out, t, h, bytes, rfl⟩
  cases h with
  | flush _ _ _ size _ clientInitial =>
      have big := clientInitial (by simp only [small]; wsimp) (by rw [small_datagram]; simp)
      rw [size, small_datagram] at big
      simp at big

#print axioms stalled_not_urgent
#print axioms ack_urgent
#print axioms ack_punctual
#print axioms ack_applied
#print axioms ack_step_named
#print axioms small_reachable
#print axioms small_initial_stuck

end QuicConnSpec.DutiesWitness
