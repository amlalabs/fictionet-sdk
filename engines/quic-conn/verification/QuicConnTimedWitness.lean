import QuicConnTimed
import QuicConnTrackedWitness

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

#print axioms punctual_run
#print axioms late_not_punctual
#print axioms urgent_run
#print axioms punctual_flush_met
#print axioms sleepy_not_urgent

end QuicConnSpec.TimedWitness
