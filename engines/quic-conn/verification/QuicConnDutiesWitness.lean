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
* `small_initial_stuck`: the failure case of the old send rule. A client with
  only Initial keys built an Initial datagram of 100 bytes, which `Step.flush`
  refuses (RFC 9000 section 14.1) and no packet can complete. Every premise of
  that send but `padded` holds (`send_small_if_padded`); `padded` refuses it
  now (`send_small_refused`).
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
        config.compatibleVersions.Sublist config.versions ∧ InitialTokenFits localId token)) ∧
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
  | process sp n => obtain ⟨_, mem⟩ := due; ssimp at mem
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

/-! ## The old send rule built a client Initial datagram it could never flush

Before `Step.send` had `padded`, the client of `QuicConnTrackedWitness` (it
holds only Initial keys) could send its ClientHello in a 100-byte Initial
packet. `small` is that state. `Step.flush` refuses it (RFC 9000 section
14.1), and no packet can join it: `onePerLevel` stops a second Initial packet
and the client has no other keys. Every premise of that send except `padded`
holds (`send_small_if_padded`), so the old rule took it; `padded` now refuses
it (`send_small_refused`). -/

/-- The client of `QuicConnTrackedWitness` sends its ClientHello in a
100-byte Initial packet. -/
def small : Machine := recordSend c1 .initial 0 100 (hdr 0) chFrames

theorem small_datagram : small.datagram =
    [{ space := .initial, bytes := 100, eliciting := true, pathResponse := false, challenges := [],
       destinationId := cid, address := addr }] := by
  simp only [small]; wsimp

/-- The one packet in `small`'s datagram is an Initial packet. -/
theorem small_initial : ∃ q ∈ small.datagram, q.space = .initial := by
  rw [small_datagram]; simp

/-- `small` cannot be flushed as built. -/
theorem small_not_flushable : ¬ FlushOk small := by
  rintro ⟨_, _, _, clientInitial, _⟩
  have big := clientInitial (by simp only [small]; wsimp) (by rw [small_datagram]; simp)
  rw [small_datagram] at big
  simp at big

/-- No packet can complete `small`: the only keys are Initial ones and the
datagram already holds an Initial packet. -/
theorem small_not_coalescable : ¬ Coalescable small := by
  rintro ⟨space, number, after, bytes, header, frames, _, keys, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, onePerLevel, _⟩
  cases space with
  | initial => obtain ⟨q, mem, sp⟩ := small_initial; exact onePerLevel q mem sp
  | handshake => simp only [small] at keys; wsimp at keys
  | application => simp only [small] at keys; wsimp at keys

/-- Every other premise of the 100-byte send holds: `padded` is the only one
that refuses it. -/
theorem send_small_if_padded (padded : FlushOk small ∨ Coalescable small) :
    Step c1 (.send .initial 0 100 (hdr 0) chFrames) (sendOut c1 .initial 0 100 (hdr 0) chFrames)
      small := by
  refine .send (after := 1) ?_ ?_ (.next (by wsimp) (by decide) (fun _ => rfl)) ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (fun _ _ => atMost_empty _ (by wsimp))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ padded
  all_goals wsimp

/-- RFC 9000 section 14.1: the current rule refuses the 100-byte send. -/
theorem send_small_refused : ¬ ∃ out t, Step c1 (.send .initial 0 100 (hdr 0) chFrames) out t := by
  rintro ⟨out, t, h⟩
  cases h with
  | send =>
      rename_i padded
      rcases padded with ok | more
      · exact small_not_flushable ok
      · exact small_not_coalescable more
  | exhaust _ exhausted => wsimp at exhausted
  | keysExhausted _ spent =>
      obtain ⟨sp, keys, spentKeys, _⟩ := spent
      cases sp <;> wsimp at keys spentKeys

/-- The old rule's failure: at `small` the flush duty is due, no flush and no
coalescing send meets it, and only `Step.dropDatagram` would empty it. -/
theorem small_initial_stuck : Due small .flush ∧ (¬ ∃ bytes out t, Step small (.flush bytes) out t) ∧
    ¬ ∃ space number bytes header frames out t,
      Step small (.send space number bytes header frames) out t ∧ FlushOk t := by
  refine ⟨show small.datagram ≠ [] by rw [small_datagram]; simp, ?_, ?_⟩
  · rintro ⟨bytes, out, t, h⟩
    cases h with
    | flush _ _ _ size _ clientInitial =>
        have big := clientInitial (by simp only [small]; wsimp) (by rw [small_datagram]; simp)
        rw [size, small_datagram] at big
        simp at big
  · rintro ⟨space, number, bytes, header, frames, out, t, h, ok⟩
    cases h with
    | send _ keys _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ onePerLevel =>
        cases space with
        | initial => obtain ⟨q, mem, sp⟩ := small_initial; exact onePerLevel q mem sp
        | handshake => simp only [small] at keys; wsimp at keys
        | application => simp only [small] at keys; wsimp at keys
    | exhaust _ _ => exact ok.1 rfl
    | keysExhausted _ _ => exact ok.1 rfl

#print axioms stalled_not_urgent
#print axioms ack_urgent
#print axioms ack_punctual
#print axioms ack_applied
#print axioms ack_step_named
#print axioms send_small_if_padded
#print axioms send_small_refused
#print axioms small_not_coalescable
#print axioms small_initial_stuck

end QuicConnSpec.DutiesWitness
