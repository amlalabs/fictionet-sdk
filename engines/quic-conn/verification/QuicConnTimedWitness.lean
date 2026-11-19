import QuicConnTimed
import QuicConnTrackedWitness
import QuicConnDutiesWitness

/-!
# The scheduler's contract on real traces (RFC 9002 sections 6.2.1 and 7.7)

Both traces are the client of `QuicConnTrackedWitness`: it writes the
ClientHello, sends it in a padded Initial at 0 (a tracked packet, so the burst
counter is 1200 and the first PTO is at 1001), and flushes it.

* `punctualRun`: the clock then stops at 1, where the burst allowance returns
  (`WakeAt.burst`), and at 1001, the PTO time (`WakeAt.pto`). It meets
  `Punctual` (`punctual_run`): at 1 no wake time lies before 1001.
* `lateRun`: the clock jumps from 0 to 3000 and passes the PTO time 1001
  without stopping at it. It breaks `Punctual` (`late_not_punctual`).
* `punctualRun` also meets `Urgent` (`urgent_run`): the flush duty is due and
  met at step 2 (`punctual_flush_met`), and no timed duty is due at either
  clock step (`settled_c3`, `settled_d1`).
* `sleepyRun`: `punctualRun`, then a clock step from 1001 to 1002 with no
  probe. It breaks `Urgent` (`sleepy_not_urgent`): the Initial PTO is due at
  1001 and `.probe .initial` meets it.
-/

namespace QuicConnSpec.TimedWitness

open QuicSpec
open QuicConnSpec
open QuicConnSpec.TrackedWitness

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

theorem client_start : ∃ role aead config localId original peer token address validatedToken,
    (InitialChoice role localId original peer ∧ LocalValid config ∧
      (role = .client → config.originalVersion ∈ config.versions ∧
        config.compatibleVersions.Sublist config.versions ∧ InitialTokenFits localId token)) ∧
    c0 = initial role aead config localId original peer token address validatedToken :=
  ⟨.client, .aes128Gcm, cfg, own, cid, cid, [], addr, false,
    ⟨by simp [InitialChoice, cid, own], cfg_valid, fun _ => by decide⟩, rfl⟩

/-- The client one millisecond after its first send. -/
def d1 : Machine := clocked c3 1
/-- The client at its first PTO time. -/
def d2 : Machine := clocked d1 1001

theorem clock_one : Step c3 (.clock 1) [] d1 :=
  .clock (by wsimp) (by wsimp) (by wsimp)

theorem clock_pto : Step d1 (.clock 1001) [] d2 :=
  .clock (by unfold d1; wsimp) (by unfold d1; wsimp) (by unfold d1; wsimp)

theorem clock_late : Step c3 (.clock 3000) [] (clocked c3 3000) :=
  .clock (by wsimp) (by wsimp) (by wsimp)

noncomputable def punctualState : Nat → Machine
  | 0 => c0 | 1 => c1 | 2 => c2 | 3 => c3 | 4 => d1 | _ => d2

def punctualEvent : Nat → Event
  | 0 => .write .initial hello | 1 => .send .initial 0 1200 (hdr 0) chFrames
  | 2 => .flush 1200 | 3 => .clock 1 | _ => .clock 1001

noncomputable def clientOutput : Nat → List Effect
  | 1 => sendOut c1 .initial 0 1200 (hdr 0) chFrames
  | 2 => [.datagram 1200 addr]
  | _ => []

/-- The ClientHello is sent and flushed at 0; the clock stops at 1 and at 1001. -/
noncomputable def punctualRun : Trace where
  steps := 5
  state := punctualState
  event := punctualEvent
  output := clientOutput
  start := client_start
  valid n lt := by
    match n, lt with
    | 0, _ => exact write0
    | 1, _ => exact send0
    | 2, _ => exact flush0
    | 3, _ => exact clock_one
    | 4, _ => exact clock_pto

theorem d1_elig : PtoEligible d1 .initial :=
  ⟨by unfold d1; wsimp, ⟨0, rec0, by unfold d1; wsimp, rfl, rfl, by wsimp⟩, fun h => by cases h⟩

/-- At 1 the only wake time after now is the PTO at 1001. -/
theorem d1_wakes {d : Nat} (w : WakeAt d1 d) (later : d1.now < d) : 1001 ≤ d := by
  cases w with
  | ack owed => unfold d1 at owed; wsimp at owed
  | pto armed =>
      rename_i sp
      obtain ⟨_, _, _, ⟨⟨_, ⟨n, r, e, _⟩, _⟩, last, hl, rfl⟩ | ⟨_, none_, _⟩⟩ := armed
      · cases sp
        · unfold d1 at hl; wsimp at hl
          subst hl
          have p := period_values.1
          unfold d1; wsimp
          omega
        all_goals (unfold d1 at e; wsimp at e)
      · exact absurd d1_elig (none_ .initial)
  | lossTime _ _ _ _ _ _ acked => unfold d1 at acked; wsimp at acked
  | idle _ effective => unfold d1 at effective; wsimp at effective
  | closed retiring => unfold d1 at retiring; wsimp at retiring
  | burst spent => unfold d1 at spent; wsimp at spent
  | closeResponse at_ => unfold d1 at at_; wsimp at at_
  | challenge at_ => unfold d1 at at_; wsimp at at_
  | validation deadline => unfold d1 at deadline; wsimp at deadline
  | oldKeys at_ => unfold d1 at at_; wsimp at at_
  | oldKeysKept at_ => unfold d1 at at_; wsimp at at_
  | keyUpdate at_ => unfold d1 at at_; wsimp at at_

theorem punctual_event_clock {k now : Nat} (lt : k < 5) (ev : punctualEvent k = .clock now) :
    (k = 3 ∧ now = 1) ∨ (k = 4 ∧ now = 1001) := by
  match k, lt with
  | 0, _ | 1, _ | 2, _ => simp [punctualEvent] at ev
  | 3, _ => simp only [punctualEvent, Event.clock.injEq] at ev; exact .inl ⟨rfl, ev.symm⟩
  | 4, _ => simp only [punctualEvent, Event.clock.injEq] at ev; exact .inr ⟨rfl, ev.symm⟩

/-- `Punctual` on a real trace: the clock stops at the burst wake and at the PTO
time. -/
theorem punctual_run : Punctual punctualRun := by
  intro k now lt ev d w early
  rcases punctual_event_clock lt ev with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · change c3.now < d at early
    have : c3.now = 0 := by wsimp
    omega
  · exact d1_wakes w early

noncomputable def lateState : Nat → Machine
  | 0 => c0 | 1 => c1 | 2 => c2 | 3 => c3 | _ => clocked c3 3000

def lateEvent : Nat → Event
  | 0 => .write .initial hello | 1 => .send .initial 0 1200 (hdr 0) chFrames
  | 2 => .flush 1200 | _ => .clock 3000

/-- The same client lets the clock jump from 0 to 3000. -/
noncomputable def lateRun : Trace where
  steps := 4
  state := lateState
  event := lateEvent
  output := clientOutput
  start := client_start
  valid n lt := by
    match n, lt with
    | 0, _ => exact write0
    | 1, _ => exact send0
    | 2, _ => exact flush0
    | 3, _ => exact clock_late

/-- The clock passes the PTO time 1001 without stopping at it. -/
theorem late_not_punctual : ¬ Punctual lateRun := by
  intro p
  have early : c3.now < 1001 := by wsimp
  have := p 3 3000 (by decide) rfl 1001 (.pto c3_pto) early
  omega

/-! ## `Urgent` met on `punctualRun`, broken on `sleepyRun` -/

/-- At `c3` the only PTO time is 1001. -/
theorem c3_pto_late {sp : Space} {d : Nat} (at_ : PtoAt c3 sp d) : 1001 ≤ d := by
  obtain ⟨_, _, _, ⟨⟨_, ⟨n, r, e, _⟩, _⟩, last, hl, rfl⟩ | ⟨_, none_, _⟩⟩ := at_
  · cases sp
    · wsimp at hl
      subst hl
      have p := period_values.1
      wsimp
      omega
    all_goals (wsimp at e)
  · exact absurd c3_elig (none_ .initial)

/-- At `d1` the only PTO time is 1001. -/
theorem d1_pto_late {sp : Space} {d : Nat} (at_ : PtoAt d1 sp d) : 1001 ≤ d := by
  obtain ⟨_, _, _, ⟨⟨_, ⟨n, r, e, _⟩, _⟩, last, hl, rfl⟩ | ⟨_, none_, _⟩⟩ := at_
  · cases sp
    · unfold d1 at hl; wsimp at hl
      subst hl
      have p := period_values.1
      unfold d1; wsimp
      omega
    all_goals (unfold d1 at e; wsimp at e)
  · exact absurd d1_elig (none_ .initial)

/-- After the flush, no duty whose instant the RFC fixes is due at `c3`: the
datagram is out, nothing is owed, acknowledged or queued, and the PTO is at
1001. -/
theorem settled_c3 : SettledOn Duty.Timed c3 := by
  intro d timed due
  exfalso
  cases d with
  | flush => exact due (by wsimp)
  | ack sp n => obtain ⟨_, dl, owed, _⟩ := due; cases sp <;> wsimp at owed
  | probe sp => obtain ⟨_, owed⟩ := due; wsimp at owed
  | verdict sp n => obtain ⟨_, r, _, acked, _⟩ := due; cases sp <;> wsimp at acked
  | done => obtain ⟨_, p⟩ := due; wsimp at p
  | response a dt => obtain ⟨_, m⟩ := due; wsimp at m
  | close sp => obtain ⟨ph, _⟩ := due; wsimp at ph
  | deliver sp =>
      obtain ⟨_, _, data, tgt, ne, _, _, _, bytes⟩ := due
      cases data with
      | nil => exact ne rfl
      | cons b rest =>
          have := bytes 0 b rfl
          cases sp <;> wsimp at this
  | process sp n => obtain ⟨_, m⟩ := due; wsimp at m
  | pto sp =>
      obtain ⟨d, at_, le, _⟩ := due
      have := c3_pto_late at_
      wsimp at le
      omega
  | loss sp n =>
      obtain ⟨_, r, _, _, _, _, _, later, _, acked, _⟩ := due
      cases sp <;> wsimp at acked
  | crypto _ _ => exact timed
  | retire _ => exact timed
  | announce _ => exact timed
  | token _ => exact timed
  | stream _ => exact timed
  | elicit _ => exact timed

/-- At `d1` (1 ms later) nothing timed is due either. -/
theorem settled_d1 : SettledOn Duty.Timed d1 := by
  intro d timed due
  exfalso
  cases d with
  | flush => exact due (by unfold d1; wsimp)
  | ack sp n => obtain ⟨_, dl, owed, _⟩ := due; unfold d1 at owed; cases sp <;> wsimp at owed
  | probe sp => obtain ⟨_, owed⟩ := due; unfold d1 at owed; wsimp at owed
  | verdict sp n =>
      obtain ⟨_, r, _, acked, _⟩ := due; unfold d1 at acked; cases sp <;> wsimp at acked
  | done => obtain ⟨_, p⟩ := due; unfold d1 at p; wsimp at p
  | response a dt => obtain ⟨_, m⟩ := due; unfold d1 at m; wsimp at m
  | close sp => obtain ⟨ph, _⟩ := due; unfold d1 at ph; wsimp at ph
  | deliver sp =>
      obtain ⟨_, _, data, tgt, ne, _, _, _, bytes⟩ := due
      cases data with
      | nil => exact ne rfl
      | cons b rest =>
          have := bytes 0 b rfl
          unfold d1 at this
          cases sp <;> wsimp at this
  | process sp n => obtain ⟨_, m⟩ := due; unfold d1 at m; wsimp at m
  | pto sp =>
      obtain ⟨d, at_, le, _⟩ := due
      have := d1_pto_late at_
      unfold d1 at le; wsimp at le
      omega
  | loss sp n =>
      obtain ⟨_, r, _, _, _, _, _, later, _, acked, _⟩ := due
      unfold d1 at acked; cases sp <;> wsimp at acked
  | crypto _ _ => exact timed
  | retire _ => exact timed
  | announce _ => exact timed
  | token _ => exact timed
  | stream _ => exact timed
  | elicit _ => exact timed

/-- `Urgent` on a real trace: the flush duty is met before the first clock
step, and nothing timed is due at either clock step. -/
theorem urgent_run : Urgent punctualRun := by
  intro k adv
  obtain ⟨lt, now, ev, _⟩ := adv
  rcases punctual_event_clock lt ev with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact settled_c3
  · exact settled_d1

/-- The flush duty is due at step 2 and met there. -/
theorem punctual_flush_met :
    Due (punctualRun.state 2) .flush ∧
      Meets (punctualRun.state 2) .flush (punctualRun.event 2) (punctualRun.output 2) :=
  ⟨by show c2.datagram ≠ []; wsimp, .inl ⟨1200, rfl⟩⟩

theorem d2_c4 : d2 = c4 := by
  unfold d2 d1 c4 clocked
  wsimp
  simp [keepSmall]

theorem clock_sleep : Step c4 (.clock 1002) [] (clocked c4 1002) :=
  .clock (by wsimp) (by wsimp) (by wsimp)

noncomputable def sleepyState : Nat → Machine
  | 0 => c0 | 1 => c1 | 2 => c2 | 3 => c3 | 4 => d1 | 5 => c4 | _ => clocked c4 1002

def sleepyEvent : Nat → Event
  | 0 => .write .initial hello | 1 => .send .initial 0 1200 (hdr 0) chFrames
  | 2 => .flush 1200 | 3 => .clock 1 | 4 => .clock 1001 | _ => .clock 1002

/-- `punctualRun` through the first PTO time, then a clock step to 1002 with
no probe: the engine sleeps through an expired PTO. -/
noncomputable def sleepyRun : Trace where
  steps := 6
  state := sleepyState
  event := sleepyEvent
  output := clientOutput
  start := client_start
  valid n lt := by
    match n, lt with
    | 0, _ => exact write0
    | 1, _ => exact send0
    | 2, _ => exact flush0
    | 3, _ => exact clock_one
    | 4, _ => show Step d1 (.clock 1001) [] c4; rw [← d2_c4]; exact clock_pto
    | 5, _ => exact clock_sleep

/-- `sleepyRun` breaks `Urgent` at step 5: the Initial PTO is due at 1001
(`c4_due`), `.probe .initial` meets it (`probe4`), and the clock moves on. -/
theorem sleepy_not_urgent : ¬ Urgent sleepyRun := by
  intro u
  have adv : Advances sleepyRun 5 := ⟨by decide, 1002, rfl, by show c4.now < 1002; wsimp⟩
  exact u 5 adv (.pto .initial) trivial c4_due ⟨_, _, _, probe4, .inl rfl⟩

/-! ## `AcksOneOf` met on `ackedRun`, broken on `punctualRun`

`ackedRun` is `punctualRun` up to the clock stop at 1, then the clock stops at
40, the server's Initial with an ACK of Initial 0 arrives (round 16's
`ackedZero`), the client takes Initial 0's verdict, and the clock stops at 41.
It meets `AcksOneOf ackedRun .initial 0 1 40` (`acked_run_acks`): the one
ack-eliciting send, at 0, is acknowledged by the first state past 40. It also
meets `Urgent` and `Punctual`. `punctualRun` breaks `AcksOneOf … 1 1000`
(`punctual_not_acks`): Initial 0, sent at 0, is still unacknowledged at 1001. -/

/-- Acknowledging PADDING changes nothing. -/
theorem ack_padding (x : Machine) (sp : Space) (n : Nat) :
    (List.replicate n Frame.padding).foldl (fun c f => acknowledgeFrame c sp f) x = x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, List.foldl_cons]; exact ih _

/-- Acknowledging the ClientHello packet is acknowledging its CRYPTO frame. -/
theorem ack_hello (x : Machine) (sp : Space) :
    acknowledge x sp chFrames = acknowledgeFrame x sp (.crypto 0 hello) := by
  unfold acknowledge chFrames chCore
  rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
  unfold pad
  exact ack_padding _ _ _

/-- `ackedZero` after Initial 0's verdict. -/
noncomputable def z0 : Machine :=
  acknowledgeFrame { DutiesWitness.ackedZero with
    inFlight := DutiesWitness.ackedZero.inFlight - CurrentBytes DutiesWitness.ackedZero rec0,
    sent := setAt DutiesWitness.ackedZero.sent .initial
      (setAt (DutiesWitness.ackedZero.sent .initial) 0 (some { rec0 with acknowledged := true })) }
    .initial (.crypto 0 hello)

/-- `z0` at 41 ms. -/
noncomputable def z1 : Machine := clocked z0 41

/-- The verdict output. -/
noncomputable def verdictOut : List Effect :=
  if rec0.epoch = DutiesWitness.ackedZero.pathEpoch then [.feedback .initial 0 true] else []

/-- RFC 9002 Appendix A.7: Initial 0's verdict, after the ACK. -/
theorem verdict0 : Step DutiesWitness.ackedZero (.acked .initial 0) verdictOut z0 := by
  have h := Step.acked (s := DutiesWitness.ackedZero) (space := .initial) (number := 0)
    (record := rec0) (by asimp) (by asimp) (by asimp) rfl
  unfold z0
  rw [← ack_hello]
  exact h

theorem clock_forty : Step d1 (.clock 40) [] DutiesWitness.a1 := by
  have e : clocked d1 40 = DutiesWitness.a1 := by
    unfold d1 DutiesWitness.a1 clocked
    wsimp
    simp [keepSmall]
  rw [← e]
  exact .clock (by unfold d1; wsimp) (by unfold d1; wsimp) (by unfold d1; wsimp)

theorem clock_after : Step z0 (.clock 41) [] z1 :=
  .clock (by unfold z0 acknowledgeFrame; asimp) (by unfold z0 acknowledgeFrame; asimp) (by unfold z0 acknowledgeFrame; asimp)

/-- The ACK's packet output. -/
noncomputable def ackOut : List Effect := Classical.choose DutiesWitness.recvA

noncomputable def ackedState : Nat → Machine
  | 0 => c0 | 1 => c1 | 2 => c2 | 3 => c3 | 4 => d1 | 5 => DutiesWitness.a1
  | 6 => DutiesWitness.ackedZero | 7 => z0 | _ => z1

def ackedEvent : Nat → Event
  | 0 => .write .initial hello | 1 => .send .initial 0 1200 (hdr 0) chFrames
  | 2 => .flush 1200 | 3 => .clock 1 | 4 => .clock 40 | 5 => .packet DutiesWitness.qa
  | 6 => .acked .initial 0 | _ => .clock 41

noncomputable def ackedOutput : Nat → List Effect
  | 1 => sendOut c1 .initial 0 1200 (hdr 0) chFrames
  | 2 => [.datagram 1200 addr]
  | 5 => ackOut
  | 6 => verdictOut
  | _ => []

/-- The ClientHello is sent at 0 and acknowledged at 40; the verdict follows,
and the clock stops at 41. -/
noncomputable def ackedRun : Trace where
  steps := 8
  state := ackedState
  event := ackedEvent
  output := ackedOutput
  start := client_start
  valid n lt := by
    match n, lt with
    | 0, _ => exact write0
    | 1, _ => exact send0
    | 2, _ => exact flush0
    | 3, _ => exact clock_one
    | 4, _ => exact clock_forty
    | 5, _ => exact Classical.choose_spec DutiesWitness.recvA
    | 6, _ => exact verdict0
    | 7, _ => exact clock_after

theorem acked_now (k : Nat) (k_le : k ≤ 8) : (ackedRun.state k).now ≤ 40 ∨ k = 8 := by
  match k, k_le with
  | 0, _ | 1, _ | 2, _ | 3, _ => left; show (ackedState _).now ≤ 40; simp only [ackedState]; wsimp
  | 4, _ => left; show d1.now ≤ 40; unfold d1; wsimp
  | 5, _ => left; show DutiesWitness.a1.now ≤ 40; asimp
  | 6, _ => left; show DutiesWitness.ackedZero.now ≤ 40; asimp
  | 7, _ => left; show z0.now ≤ 40; unfold z0 acknowledgeFrame; asimp
  | 8, _ => right; rfl

/-- The only ack-eliciting send of `ackedRun` is Initial 0 at step 1. -/
theorem acked_eliciting {k n : Nat} (e : ElicitingAt ackedRun .initial k n) : k = 1 ∧ n = 0 := by
  obtain ⟨lt, bytes, header, frames, ev, -, -⟩ := e
  match k, lt with
  | 0, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => simp [ackedRun, ackedEvent] at ev
  | 1, _ =>
      simp only [ackedRun, ackedEvent, Event.send.injEq] at ev
      exact ⟨rfl, ev.2.1.symm⟩

/-- RFC 9002 section 6.1, the path's count met: of any one ack-eliciting
Initial packet sent from step 0, one is acknowledged by the first state more
than 40 ms after its send. -/
theorem acked_run_acks : AcksOneOf ackedRun .initial 0 1 40 := by
  intro sends len _ later m m_le past
  match sends, len with
  | [p], _ =>
    obtain ⟨k1, n0⟩ := acked_eliciting (later p (by simp)).2
    refine ⟨p, by simp, ?_⟩
    have sendNow : (ackedRun.state p.1).now = 0 := by
      rw [k1]; show c1.now = 0; wsimp
    have late := past p (by simp)
    rw [sendNow] at late
    rcases acked_now m m_le with early | rfl
    · omega
    · rw [n0]
      show z1.peerAcked .initial 0 = true
      unfold z1 z0 acknowledgeFrame
      asimp

/-- RFC 9002 section 6.1, the path's count broken: Initial 0, sent at 0, is
not acknowledged by 1001. -/
theorem punctual_not_acks : ¬ AcksOneOf punctualRun .initial 0 1 1000 := by
  intro h
  have at1 : ElicitingAt punctualRun .initial 1 0 :=
    ⟨by decide, 1200, hdr 0, chFrames, rfl, by simp [punctualRun, clientOutput, sendOut],
      by unfold chFrames chCore; simp [Eliciting]⟩
  obtain ⟨p, mem, acked⟩ := h [(1, 0)] rfl (List.pairwise_singleton _ _)
    (fun p hp => by simp only [List.mem_singleton] at hp; subst hp; exact ⟨Nat.zero_le _, at1⟩)
    5 (by decide) (fun p hp => by
      simp only [List.mem_singleton] at hp
      subst hp
      show c1.now + 1000 < d2.now
      unfold d2 d1
      wsimp)
  simp only [List.mem_singleton] at mem
  subst mem
  change d2.peerAcked .initial 0 = true at acked
  unfold d2 d1 at acked
  wsimp at acked

/-- After the verdict nothing timed is due at 40 ms: the only timer is the
client's anti-deadlock PTO at 160 (RFC 9002 section 6.2.2.1). -/
theorem settled_z0 : SettledOn Duty.Timed z0 := by
  intro d timed due
  exfalso
  cases d with
  | flush => exact due (by unfold z0 acknowledgeFrame; asimp)
  | ack sp n => obtain ⟨_, dl, owed, _⟩ := due; unfold z0 acknowledgeFrame at owed; cases sp <;> asimp at owed
  | probe sp => obtain ⟨_, owed⟩ := due; unfold z0 acknowledgeFrame at owed; asimp at owed
  | verdict sp n =>
      obtain ⟨_, r, e, _, unacked⟩ := due
      unfold z0 acknowledgeFrame at e
      cases sp <;> asimp at e
      split at e
      · simp only [Option.some.injEq] at e; subst e; simp at unacked
      · cases e
  | done => obtain ⟨_, p⟩ := due; unfold z0 acknowledgeFrame at p; asimp at p
  | response a dt => obtain ⟨_, m⟩ := due; unfold z0 acknowledgeFrame at m; asimp at m
  | close sp => obtain ⟨ph, _⟩ := due; unfold z0 acknowledgeFrame at ph; asimp at ph
  | deliver sp =>
      obtain ⟨_, _, data, tgt, ne, _, _, _, bytes⟩ := due
      cases data with
      | nil => exact ne rfl
      | cons b rest =>
          have := bytes 0 b rfl
          unfold z0 acknowledgeFrame at this
          cases sp <;> asimp at this
  | process sp n => obtain ⟨_, m⟩ := due; unfold z0 acknowledgeFrame at m; asimp at m
  | pto sp =>
      obtain ⟨d, ⟨_, _, _, branch⟩, le, _⟩ := due
      rcases branch with ⟨⟨_, ⟨n, r, e, ua, _⟩, _⟩, _⟩ | ⟨_, _, _, rfl⟩
      · unfold z0 acknowledgeFrame at e
        cases sp <;> asimp at e
        split at e
        · simp only [Option.some.injEq] at e; subst e; simp at ua
        · cases e
      · unfold z0 acknowledgeFrame at le
        asimp at le
        simp [PtoPeriod, RttSpec.Quic.pto, Rtt.shared, rttConfig] at le
  | loss sp n =>
      obtain ⟨_, r, e, ua, _⟩ := due
      unfold z0 acknowledgeFrame at e
      cases sp <;> asimp at e
      split at e
      · simp only [Option.some.injEq] at e; subst e; simp at ua
      · cases e
  | crypto _ _ => exact timed
  | retire _ => exact timed
  | announce _ => exact timed
  | token _ => exact timed
  | stream _ => exact timed
  | elicit _ => exact timed

theorem acked_event_clock {k now : Nat} (lt : k < 8) (ev : ackedEvent k = .clock now) :
    (k = 3 ∧ now = 1) ∨ (k = 4 ∧ now = 40) ∨ (k = 7 ∧ now = 41) := by
  match k, lt with
  | 0, _ | 1, _ | 2, _ | 5, _ | 6, _ => simp [ackedEvent] at ev
  | 3, _ => simp only [ackedEvent, Event.clock.injEq] at ev; exact .inl ⟨rfl, ev.symm⟩
  | 4, _ => simp only [ackedEvent, Event.clock.injEq] at ev; exact .inr (.inl ⟨rfl, ev.symm⟩)
  | 7, _ => simp only [ackedEvent, Event.clock.injEq] at ev; exact .inr (.inr ⟨rfl, ev.symm⟩)

/-- `Urgent` on `ackedRun`: nothing timed is due at the three clock steps. -/
theorem acked_urgent : Urgent ackedRun := by
  intro k adv
  obtain ⟨lt, now, ev, _⟩ := adv
  rcases acked_event_clock lt ev with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact settled_c3
  · exact settled_d1
  · exact settled_z0

/-- `Punctual` on `ackedRun`: at 1 the next wake is the PTO at 1001, past 40. -/
theorem acked_punctual : Punctual ackedRun := by
  intro k now lt ev d w early
  rcases acked_event_clock lt ev with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · change c3.now < d at early
    have : c3.now = 0 := by wsimp
    omega
  · have := d1_wakes w early
    omega
  · change z0.now < d at early
    have : z0.now = 40 := by unfold z0 acknowledgeFrame; asimp
    omega

#print axioms punctual_run
#print axioms late_not_punctual
#print axioms urgent_run
#print axioms punctual_flush_met
#print axioms sleepy_not_urgent
#print axioms acked_run_acks
#print axioms punctual_not_acks
#print axioms acked_urgent
#print axioms acked_punctual

end QuicConnSpec.TimedWitness
