module

public import RttSpec.Contract

@[expose] public section

/-!
# Runs of the RTT estimators

What holds for every sequence of estimator events, whatever samples and
acknowledgments arrive.

TCP (the finite profile `FiniteTcp` against the reference `Tcp`):

* Memory: every state a run reaches is `Bounded` (`FiniteTcp.run_bounded`):
  the RTO fits the clock, the backoff count is at most two, and the estimate's
  endpoints fit 80 bits.
* Refinement: the finite run refines the reference run on the same events
  (`FiniteTcp.run_refines`), so a retransmission the finite state allows is
  one RFC 6298 allows (`FiniteTcp.run_retransmit_allowed`).
* Progress: the RTO never falls below the configured minimum
  (`FiniteTcp.run_rto_floor`), so a restarted timer always has a wake
  strictly after now (`FiniteTcp.timer_restart_later`), and the timer runs
  whenever data is outstanding (`FiniteTcp.timer_running_after_send`,
  `FiniteTcp.timer_running_while_outstanding`).

QUIC (the clamped backoff `expireWithin` against the reference `expire`):

* Memory: every state a run reaches is `Bounded` (`Quic.run_bounded`).
* Refinement: the clamped run is the reference run with its count clamped
  (`Quic.run_clamps`), and the clamp changes no timer the connection can
  observe before its idle deadline (`Quic.run_pto_exact`,
  `Quic.run_arm_exact`).
* Progress: with no loss timer and an eligible packet number space a probe
  timer is armed (`Quic.arm_wakes`); `Quic.ptoWithin_after_start` places it
  strictly after its start.
-/

namespace RttSpec

/-- When a timer outcome asks to be served. -/
def TimerOutcome.time : TimerOutcome → Nat
  | .deadline time => time
  | .lifetime time => time

namespace Precision

/-- RFC 6298 section 2.4: the finite timeout keeps the configured floor. -/
theorem timeout_floor (cfg : Tcp.Config.Checked) (bounds : Estimate) :
    cfg.val.minimum ≤ timeout cfg bounds := by
  have valid := cfg.property
  cases hm : cfg.val.maximum with
  | none =>
    simp only [timeout, hm]
    exact Nat.le_max_left _ _
  | some cap =>
    simp only [timeout, hm]
    have top := valid.2.2.2 cap hm
    have floor := valid.2.2.1
    exact Nat.le_min.mpr ⟨by omega, Nat.le_max_left _ _⟩

end Precision

namespace FiniteTcp

/-- One event of a connection's retransmission estimator. -/
inductive Event where
  | observe (sample : Tcp.Sample)
  | expire (syn : Bool)
  | beginData
  | clear (forget : Bool)

/-- The event's times fit the clock. -/
def Event.Representable : Event → Prop
  | .observe sample => sample.Representable
  | _ => True

/-- The finite state after one event. -/
def step (cfg : Tcp.Config.Checked) (before : State) : Event → State
  | .observe sample => observe cfg before sample
  | .expire syn => expire cfg before syn
  | .beginData => beginData before
  | .clear forget => clear before forget

/-- The reference state after one event. -/
def exactStep (cfg : Tcp.Config.Checked) (before : Tcp.State) : Event → Tcp.State
  | .observe sample => Tcp.observe cfg before sample
  | .expire syn => Tcp.expire cfg before syn
  | .beginData => Tcp.beginData before
  | .clear forget => Tcp.clear before forget

/-- The finite state after a sequence of events. -/
def run (cfg : Tcp.Config.Checked) (events : List Event) : State :=
  events.foldl (step cfg) (initial cfg)

/-- The reference state after a sequence of events. -/
def exactRun (cfg : Tcp.Config.Checked) (events : List Event) : Tcp.State :=
  events.foldl (exactStep cfg) (Tcp.initial cfg)

theorem step_bounded (cfg : Tcp.Config.Checked) (before : State) (event : Event)
    (bounded : before.Bounded) (fits : event.Representable) : (step cfg before event).Bounded := by
  cases event with
  | observe sample => exact observe_bounded cfg before sample bounded fits
  | expire syn => exact expire_bounded cfg before syn bounded
  | beginData => exact beginData_bounded before bounded
  | clear forget => exact clear_bounded before forget bounded

theorem foldl_bounded (cfg : Tcp.Config.Checked) :
    ∀ (events : List Event) (before : State), before.Bounded →
      (∀ event ∈ events, event.Representable) → (events.foldl (step cfg) before).Bounded
  | [], _, bounded, _ => bounded
  | event :: events, before, bounded, fits =>
    foldl_bounded cfg events _
      (step_bounded cfg before event bounded (fits event (by simp)))
      (fun later member => fits later (by simp [member]))

/-- Memory bound. Whatever samples and expiries arrive, the estimator's
state stays within its fixed widths. -/
theorem run_bounded (cfg : Tcp.Config.Checked) (representable : cfg.val.Representable)
    (events : List Event) (fits : ∀ event ∈ events, event.Representable) :
    (run cfg events).Bounded :=
  foldl_bounded cfg events _ (initial_bounded cfg representable) fits

theorem step_refines (cfg : Tcp.Config.Checked) (before : State) (exact : Tcp.State)
    (event : Event) (refines : Refines before exact) :
    Refines (step cfg before event) (exactStep cfg exact event) := by
  cases event with
  | observe sample => exact observe_refines cfg before exact sample refines
  | expire syn => exact expire_refines cfg before exact syn refines
  | beginData => exact beginData_refines before exact refines
  | clear forget => exact clear_refines before exact forget refines

theorem foldl_refines (cfg : Tcp.Config.Checked) :
    ∀ (events : List Event) (before : State) (exact : Tcp.State), Refines before exact →
      Refines (events.foldl (step cfg) before) (events.foldl (exactStep cfg) exact)
  | [], _, _, refines => refines
  | event :: events, before, exact, refines =>
    foldl_refines cfg events _ _ (step_refines cfg before exact event refines)

/-- Refinement. The finite estimator's run refines the RFC 6298 reference
run on the same events. -/
theorem run_refines (cfg : Tcp.Config.Checked) (events : List Event) :
    Refines (run cfg events) (exactRun cfg events) :=
  foldl_refines cfg events _ _ (initial_refines cfg)

/-- A retransmission the finite state allows after any run is one the
reference RTO allows: the finite timer is never early. -/
theorem run_retransmit_allowed (cfg : Tcp.Config.Checked) (events : List Event)
    (now last : Nat) (clock : now < clockLimit)
    (allowed : Tcp.mayRetransmit now last (run cfg events).rto = true) :
    Tcp.mayRetransmit now last (exactRun cfg events).rto = true :=
  retransmit_refines _ _ now last (run_refines cfg events) clock allowed

theorem step_floor (cfg : Tcp.Config.Checked) (fits : cfg.val.minimum ≤ clockLimit)
    (before : State) (floor : cfg.val.minimum ≤ before.rto)
    (hshort : before.shortSynTimeout = true → cfg.val.minimum ≤ 3000) (event : Event) :
    cfg.val.minimum ≤ (step cfg before event).rto ∧
    ((step cfg before event).shortSynTimeout = true → cfg.val.minimum ≤ 3000) := by
  cases event with
  | observe sample =>
    simp only [step, observe]
    split
    · exact ⟨Nat.le_min.mpr ⟨fits, Precision.timeout_floor cfg _⟩, hshort⟩
    · exact ⟨floor, hshort⟩
  | expire syn =>
    refine ⟨Nat.le_min.mpr ⟨fits, (Tcp.timeout_limits cfg _).1⟩, ?_⟩
    simp only [step, expire, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    rintro (hs | ⟨_, hi⟩)
    · exact hshort hs
    · have hmin : cfg.val.minimum ≤ cfg.val.initialRto := cfg.property.2.2.1
      omega
  | beginData =>
    simp only [step, beginData]
    refine ⟨?_, by simp⟩
    split
    · rename_i hs
      exact hshort hs
    · exact floor
  | clear forget =>
    simp only [step, clear]
    split <;> exact ⟨floor, hshort⟩

theorem foldl_floor (cfg : Tcp.Config.Checked) (fits : cfg.val.minimum ≤ clockLimit) :
    ∀ (events : List Event) (before : State), cfg.val.minimum ≤ before.rto →
      (before.shortSynTimeout = true → cfg.val.minimum ≤ 3000) →
      cfg.val.minimum ≤ (events.foldl (step cfg) before).rto
  | [], _, floor, _ => floor
  | event :: events, before, floor, hshort =>
    have hstep := step_floor cfg fits before floor hshort event
    foldl_floor cfg fits events _ hstep.1 hstep.2

/-- RFC 6298 section 2.4: after any run the RTO is at least the configured
minimum, so at least one second. -/
theorem run_rto_floor (cfg : Tcp.Config.Checked) (representable : cfg.val.Representable)
    (events : List Event) :
    cfg.val.minimum ≤ (run cfg events).rto ∧ 1000 ≤ (run cfg events).rto := by
  have floor := foldl_floor cfg (Nat.le_of_lt representable.2.2.1) events (initial cfg)
    cfg.property.2.2.1 (by simp [initial])
  exact ⟨floor, Nat.le_trans cfg.property.2.1 floor⟩

/-- Progress. A timer restarted after an expiry always names a wake, and
the wake is strictly after now while the connection is alive. -/
theorem timer_restart_later (deadline : Option Nat) {now rto idle : Nat} (positive : 0 < rto)
    (alive : now < idle) :
    ∃ outcome, timer deadline now rto idle .restartedAfterExpiry = some outcome ∧
      now < outcome.time := by
  by_cases h : now + rto < idle
  · refine ⟨.deadline (now + rto), by simp [timer, Tcp.timer, h], ?_⟩
    show now < now + rto
    omega
  · exact ⟨.lifetime idle, by simp [timer, Tcp.timer, h], alive⟩

/-- RFC 6298 section 5.1: sending data leaves the timer running. -/
theorem timer_running_after_send (deadline : Option Nat) (now rto idle : Nat) :
    (timer deadline now rto idle .dataSent).isSome = true := by
  cases deadline <;> simp [timer, Tcp.timer]

/-- RFC 6298 sections 5.2 and 5.3: while data is outstanding the timer keeps
running through every acknowledgment. -/
theorem timer_running_while_outstanding (deadline : Option Nat) (now rto idle : Nat)
    (newData : Bool) (running : deadline.isSome = true ∨ newData = true) :
    (timer deadline now rto idle (.acknowledgment newData true)).isSome = true := by
  cases deadline <;> cases newData <;> simp_all [timer, Tcp.timer]

#print axioms run_bounded
#print axioms run_refines
#print axioms run_rto_floor
#print axioms timer_restart_later

end FiniteTcp

namespace Quic

/-- One event of a path's RTT state. -/
inductive Event where
  | receive (choice : Choice) (ack : Ack)
  | refresh (newest : Nat)
  | expire
  | discardKeys

/-- The event's times and counts fit the machine. -/
def Event.Representable : Event → Prop
  | .receive _ ack => ack.Representable
  | .refresh newest => newest < clockLimit
  | _ => True

/-- The state after one event, with the backoff count clamped. -/
def stepWithin (before : State) : Event → State
  | .receive choice ack => receive before choice ack
  | .refresh newest => refreshMinimum before newest
  | .expire => expireWithin before
  | .discardKeys => discardKeys before

/-- The reference state after one event. -/
def step (before : State) : Event → State
  | .receive choice ack => receive before choice ack
  | .refresh newest => refreshMinimum before newest
  | .expire => expire before
  | .discardKeys => discardKeys before

/-- The state after a sequence of events, with the backoff count clamped. -/
def runWithin (cfg : Config) (events : List Event) : State :=
  events.foldl stepWithin (initial cfg)

/-- The reference state after a sequence of events. -/
def run (cfg : Config) (events : List Event) : State :=
  events.foldl step (initial cfg)

theorem stepWithin_bounded (before : State) (event : Event) (bounded : before.Bounded)
    (fits : event.Representable) : (stepWithin before event).Bounded := by
  cases event with
  | receive choice ack => exact receive_bounded before choice ack bounded fits
  | refresh newest => exact refresh_bounded before newest bounded fits
  | expire => exact expire_bounded before bounded
  | discardKeys => exact discard_bounded before bounded

theorem foldl_bounded :
    ∀ (events : List Event) (before : State), before.Bounded →
      (∀ event ∈ events, event.Representable) → (events.foldl stepWithin before).Bounded
  | [], _, bounded, _ => bounded
  | event :: events, before, bounded, fits =>
    foldl_bounded events _
      (stepWithin_bounded before event bounded (fits event (by simp)))
      (fun later member => fits later (by simp [member]))

/-- Memory bound. Whatever acknowledgments and expiries arrive, the path's
RTT state stays within its fixed widths and its backoff count within 64. -/
theorem run_bounded (cfg : Config) (fits : cfg.initialRtt < clockLimit) (events : List Event)
    (representable : ∀ event ∈ events, event.Representable) : (runWithin cfg events).Bounded :=
  foldl_bounded events _ (initial_bounded cfg fits) representable

/-- The reference state with its backoff count clamped at 64. -/
def clamp (before : State) : State := { before with count := min 64 before.count }

theorem update_clamp (before : State) (choice : Choice) (space : Space) (confirmed : Bool)
    (sample delay maxAckDelay : Nat) :
    update (clamp before) choice space confirmed sample delay maxAckDelay =
      clamp (update before choice space confirmed sample delay maxAckDelay) := by
  unfold update clamp
  simp only
  repeat' split
  all_goals rfl

theorem stepWithin_clamp (before : State) (event : Event) :
    stepWithin (clamp before) event = clamp (step before event) := by
  cases event with
  | receive choice ack =>
    simp only [stepWithin, step, receive]
    cases sample ack with
    | none =>
      simp only [clamp, acknowledgedCount]
      repeat' split
      all_goals simp
    | some value =>
      simp only [update_clamp]
      simp only [clamp, acknowledgedCount]
      repeat' split
      all_goals simp
  | refresh newest => rfl
  | expire =>
    simp only [stepWithin, step, expireWithin, expire, clamp]
    congr 1
    omega
  | discardKeys => simp [stepWithin, step, discardKeys, clamp]

theorem foldl_clamps :
    ∀ (events : List Event) (before : State),
      events.foldl stepWithin (clamp before) = clamp (events.foldl step before)
  | [], _ => rfl
  | event :: events, before => by
    show events.foldl stepWithin (stepWithin (clamp before) event) = _
    rw [stepWithin_clamp]
    exact foldl_clamps events (step before event)

/-- Refinement. The clamped run is the reference run, with only the backoff
count clamped at 64. -/
theorem run_clamps (cfg : Config) (events : List Event) :
    runWithin cfg events = clamp (run cfg events) := by
  have start : initial cfg = clamp (initial cfg) := by simp [initial, clamp]
  unfold runWithin
  rw [start]
  exact foldl_clamps events (initial cfg)

/-- The clamp changes no probe timeout the connection can observe before its
idle deadline. -/
theorem run_pto_exact (cfg : Config) (events : List Event) (space : Space) (confirmed : Bool)
    (delay idleDeadline start : Nat) (clock : idleDeadline < clockLimit) :
    ptoWithin cfg (runWithin cfg events) space confirmed delay idleDeadline start =
      ptoWithin cfg (run cfg events) space confirmed delay idleDeadline start := by
  rw [run_clamps]
  exact pto_count_horizon cfg (run cfg events) space confirmed delay idleDeadline start clock

/-- The choice `arm` makes for one more candidate. -/
def armPick (cfg : Config) (before : State) (confirmed : Bool) (maxAckDelay : Nat)
    (selected : Option (Space × Nat)) (candidate : TimerCandidate) : Option (Space × Nat) :=
  if !eligibleTimer confirmed candidate then selected else
  let deadline := candidate.lastSent + pto cfg before candidate.space confirmed maxAckDelay
  match selected with
  | none => some (candidate.space, deadline)
  | some (_, earlier) =>
    if deadline < earlier then some (candidate.space, deadline) else selected

theorem arm_eq (cfg : Config) (before : State) (confirmed : Bool) (maxAckDelay : Nat)
    (lossTimer : Option Nat) (candidates : List TimerCandidate) :
    arm cfg before confirmed maxAckDelay lossTimer candidates =
      if lossTimer.isSome then none
      else candidates.foldl (armPick cfg before confirmed maxAckDelay) none := rfl

theorem armPick_isSome (cfg : Config) (before : State) (confirmed : Bool) (maxAckDelay : Nat)
    (selected : Option (Space × Nat)) (candidate : TimerCandidate) :
    (armPick cfg before confirmed maxAckDelay selected candidate).isSome =
      (selected.isSome || eligibleTimer confirmed candidate) := by
  unfold armPick
  cases eligibleTimer confirmed candidate with
  | false => simp
  | true =>
    cases selected with
    | none => simp
    | some pair =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.isSome_some, Bool.or_true]
      split <;> rfl

/-- Whether a timer is armed depends only on which candidates are eligible. -/
theorem armFold_isSome (cfg : Config) (before : State) (confirmed : Bool) (maxAckDelay : Nat) :
    ∀ (candidates : List TimerCandidate) (selected : Option (Space × Nat)),
      (candidates.foldl (armPick cfg before confirmed maxAckDelay) selected).isSome =
        (selected.isSome || candidates.any (eligibleTimer confirmed))
  | [], selected => by simp
  | candidate :: candidates, selected => by
    show (candidates.foldl _ (armPick cfg before confirmed maxAckDelay selected candidate)).isSome = _
    rw [armFold_isSome cfg before confirmed maxAckDelay candidates, armPick_isSome]
    simp [Bool.or_assoc]

/-- Every selected deadline is some candidate's send time plus its probe
timeout, so it is at least any lower bound on the probe timeouts. -/
theorem armFold_ge (cfg : Config) (before : State) (confirmed : Bool) (maxAckDelay floor : Nat)
    (large : ∀ space, floor ≤ pto cfg before space confirmed maxAckDelay) :
    ∀ (candidates : List TimerCandidate) (selected : Option (Space × Nat)),
      (∀ pair, selected = some pair → floor ≤ pair.2) →
      ∀ pair, candidates.foldl (armPick cfg before confirmed maxAckDelay) selected = some pair →
        floor ≤ pair.2
  | [], selected, held, pair, result => held pair result
  | candidate :: candidates, selected, held, pair, result => by
    refine armFold_ge cfg before confirmed maxAckDelay floor large candidates
      (armPick cfg before confirmed maxAckDelay selected candidate) ?_ pair result
    intro picked eq
    have bound := large candidate.space
    unfold armPick at eq
    dsimp only at eq
    repeat' split at eq
    all_goals first
      | exact held picked eq
      | (cases eq
         show floor ≤ candidate.lastSent + pto cfg before candidate.space confirmed maxAckDelay
         omega)

/-- With a backoff count of 64 or more, every probe timeout is beyond the
clock. -/
theorem pto_beyond_clock (cfg : Config.Checked) (before : State) (count : 64 ≤ before.count)
    (space : Space) (confirmed : Bool) (maxAckDelay : Nat) :
    clockLimit ≤ pto cfg.val before space confirmed maxAckDelay := by
  have base : 1 ≤ before.smoothed + max (4 * before.variation) cfg.val.granularity +
      (if space = .application ∧ confirmed = true then maxAckDelay else 0) := by
    have positive : 0 < cfg.val.granularity := cfg.property
    have := Nat.le_max_right (4 * before.variation) cfg.val.granularity
    omega
  have power : 2 ^ 64 ≤ 2 ^ before.count := Nat.pow_le_pow_right (by decide) count
  exact Nat.le_trans power (Nat.le_mul_of_pos_left _ base)

/-- With every probe timeout beyond the idle deadline, an armed timer is the
connection's lifetime. -/
theorem armWithin_beyond (cfg : Config) (before : State) (confirmed : Bool)
    (maxAckDelay : Nat) (lossTimer : Option Nat) (candidates : List TimerCandidate)
    (idleDeadline : Nat)
    (large : ∀ space, idleDeadline ≤ pto cfg before space confirmed maxAckDelay) :
    armWithin cfg before confirmed maxAckDelay lossTimer candidates idleDeadline =
      if lossTimer.isSome || !candidates.any (eligibleTimer confirmed) then none
      else some (.lifetime idleDeadline) := by
  unfold armWithin
  rw [arm_eq]
  cases lossTimer with
  | some time => simp
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Bool.false_or]
    have armed := armFold_isSome cfg before confirmed maxAckDelay candidates none
    have ge := armFold_ge cfg before confirmed maxAckDelay idleDeadline large candidates none
      (by intro pair eq; cases eq)
    cases result : candidates.foldl (armPick cfg before confirmed maxAckDelay) none with
    | none =>
      rw [result] at armed
      have quiet : candidates.any (eligibleTimer confirmed) = false := by simpa using armed.symm
      simp [quiet]
    | some pair =>
      rw [result] at armed
      have eligible : candidates.any (eligibleTimer confirmed) = true := by simpa using armed.symm
      have late := ge pair result
      cases pair with
      | mk space time =>
        have notEarly : ¬ time < idleDeadline := by
          have : idleDeadline ≤ time := late
          omega
        simp [eligible, notEarly]

/-- The clamp changes no armed timer the connection can observe before its
idle deadline. -/
theorem run_arm_exact (cfg : Config.Checked) (events : List Event) (confirmed : Bool)
    (maxAckDelay : Nat) (lossTimer : Option Nat) (candidates : List TimerCandidate)
    (idleDeadline : Nat) (clock : idleDeadline < clockLimit) :
    armWithin cfg.val (runWithin cfg.val events) confirmed maxAckDelay lossTimer candidates
        idleDeadline =
      armWithin cfg.val (run cfg.val events) confirmed maxAckDelay lossTimer candidates
        idleDeadline := by
  rw [run_clamps]
  generalize run cfg.val events = exact
  by_cases count : exact.count ≤ 64
  · have same : clamp exact = exact := by simp [clamp, Nat.min_eq_right count]
    rw [same]
  · have high : 64 ≤ exact.count := by omega
    have clamped : 64 ≤ (clamp exact).count := by simp [clamp]; omega
    rw [armWithin_beyond cfg.val (clamp exact) confirmed maxAckDelay lossTimer candidates
        idleDeadline (fun space => Nat.le_trans (Nat.le_of_lt clock)
          (pto_beyond_clock cfg (clamp exact) clamped space confirmed maxAckDelay)),
      armWithin_beyond cfg.val exact confirmed maxAckDelay lossTimer candidates
        idleDeadline (fun space => Nat.le_trans (Nat.le_of_lt clock)
          (pto_beyond_clock cfg exact high space confirmed maxAckDelay))]

/-- Progress. With no loss timer set and an eligible packet number space
holding an ack-eliciting packet, a probe timer is armed. With a loss timer
set, that timer is the wake. -/
theorem arm_wakes (cfg : Config) (before : State) (confirmed : Bool) (maxAckDelay : Nat)
    (candidates : List TimerCandidate)
    (eligible : candidates.any (eligibleTimer confirmed) = true) :
    (arm cfg before confirmed maxAckDelay none candidates).isSome = true := by
  rw [arm_eq]
  simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
  rw [armFold_isSome, eligible]
  rfl

#print axioms run_bounded
#print axioms run_clamps
#print axioms run_pto_exact
#print axioms run_arm_exact
#print axioms arm_wakes

end Quic

end RttSpec
