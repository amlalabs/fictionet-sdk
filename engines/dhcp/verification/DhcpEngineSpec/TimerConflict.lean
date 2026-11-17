import DhcpEngineSpec.Satisfiable

/-! RFC 2131 section 4.4.5: a full local output queue cannot postpone T1.
This counterexample starts empty and reaches BOUND through an ACK and a
successful address check, without constructing an unreachable full state. -/

namespace DhcpEngineSpec.TimerConflict

open Satisfiable

def config : ClientConfig := { exampleClient with outputCapacity := 4 }

/-- The former setup minimum was four slots. All other setup conditions
are unchanged by the reservation correction. -/
def FormerSound (c : ClientConfig) : Prop :=
  (∃ capacity, ({ c with outputCapacity := capacity } : ClientConfig).Sound) ∧
    4 ≤ c.outputCapacity

abbrev FormerRoom (c : ClientConfig) (s : ClientState) : Prop :=
  s.outputs.length + 4 ≤ c.outputCapacity

/-- Retain the old admission and pump fragment used by this concrete
run. Ordinary transitions require the old four-slot admission check;
expiry still bypasses admission. -/
inductive FormerTimer (c : ClientConfig) (r : Entropy) : ClientState → ClientState → Prop where
  | ordinary {s t} : ClientTimer c r s t → FormerRoom c s → FormerTimer c r s t
  | start (s) : timerKind c s = some .start → FormerRoom c s →
      FormerTimer c r s (startClient c r s)
  | expiry {s t} : ClientTimer c r s t →
      (timerKind c s = some .expire ∨ timerKind c s = some .candidateExpire) →
      FormerTimer c r s t

inductive FormerPump (c : ClientConfig) (r : Entropy) : ClientState → ClientState → Prop where
  | done (s) : timerKind c s = none → FormerPump c r s s
  | full (s) : ¬ FormerRoom c s → timerKind c s ≠ some .expire →
      timerKind c s ≠ some .candidateExpire → FormerPump c r s s
  | step {s t u} : FormerTimer c r s t → FormerPump c r t u → FormerPump c r s u

inductive FormerTransition (c : ClientConfig) (r : Entropy) :
    ClientState → ClientAction → ClientObservation → ClientState → Prop where
  | boot {s t u saved} : FormerPump c r s t → t.phase = .stopped → FormerRoom c t →
      FormerPump c r (bootClient r t saved) u →
      FormerTransition c r s (.command (.boot saved)) .consumed u
  | drain {s o rest t} : s.outputs = o :: rest →
      FormerPump c r { s with outputs := rest } t →
      FormerTransition c r s .drain (.output (some o)) t
  | receive {s t u v m} : FormerPump c r s t → FormerRoom c t →
      (t.phase ≠ .selecting ∨ t.offers.length < c.offerCapacity) →
      ClientInputStep c r t m u → FormerPump c r u v →
      FormerTransition c r s (.receive m) .consumed v
  | clear {s t u a x} : FormerPump c r s t → t.candidate = some x →
      x.lease.configuration.address = a → FormerRoom c t →
      FormerPump c r (bindClient c t x.lease) u →
      FormerTransition c r s (.probe a .clear) .consumed u
  | tick {s t u ms} : FormerPump c r { s with now := s.now + ms } t →
      FormerPump c r t u → FormerTransition c r s (.tick ms) .consumed u

inductive FormerRun (c : ClientConfig) (r : Entropy) :
    List ClientAction → List ClientObservation → ClientState → Prop where
  | nil : FormerSound c → FormerRun c r [] [] {}
  | append {acts obs s a o t} : FormerRun c r acts obs s →
      FormerTransition c r s a o t → FormerRun c r (acts ++ [a]) (obs ++ [o]) t

def FormerCorrect (c : ClientConfig)
    (step : Entropy → ClientState → ClientAction → ClientObservation × ClientState) : Prop :=
  ∀ r acts obs s, FormerRun c r acts obs s → ∀ a,
    (∃ o t, FormerTransition c r s a o t) →
    FormerTransition c r s a (step r s a).1 (step r s a).2

theorem former_config_sound : FormerSound config := by
  exact ⟨⟨64, exampleClient_sound⟩, by decide⟩

def checked : ClientState := { cChecking with outputs := [] }

def bound : ClientState := bindClient config checked candidateLease

def late : ClientState := { bound with now := bound.now + 1800000 }

private theorem checking_drain :
    FormerTransition config exampleEntropy cChecking .drain
      (.output (some (.checkAddress 0xc000020a 0 exampleClient.hwAddr))) checked := by
  refine .drain ?_ (.done _ ?_)
  · decide
  · decide

private theorem checked_bind :
    FormerTransition config exampleEntropy checked (.probe 0xc000020a .clear) .consumed bound := by
  refine .clear (.done _ ?_) ?_ ?_ ?_ (.done _ ?_)
  all_goals decide

private theorem late_kind : timerKind config late = some .renew := by decide

private theorem late_full : ¬ FormerRoom config late := by decide

private theorem late_pump : FormerPump config exampleEntropy late late :=
  .full _ late_full (by rw [late_kind]; decide) (by rw [late_kind]; decide)

theorem full_tick : FormerTransition config exampleEntropy bound (.tick 1800000) .consumed late :=
  .tick late_pump late_pump

def actions : List ClientAction :=
  [.command (.boot (some savedLease)), .drain, .receive ackMessage, .drain,
    .probe 0xc000020a .clear]

def observations : List ClientObservation :=
  [.consumed, .output (some (.send rebootRequest)), .consumed,
    .output (some (.checkAddress 0xc000020a 0 exampleClient.hwAddr)), .consumed]

theorem reachable_bound : FormerRun config exampleEntropy actions observations bound := by
  have boot : FormerTransition config exampleEntropy {}
      (.command (.boot (some savedLease))) .consumed cRebooting :=
    .boot (.done _ h_start_quiet) rfl (by decide)
      (.step (.start _ cBooted_due (by decide)) (.done _ cRebooting_quiet))
  have drained : FormerTransition config exampleEntropy cRebooting .drain
      (.output (some (.send rebootRequest))) cDrained :=
    .drain cRebooting_outputs (.done _ cDrained_quiet)
  have ack : FormerTransition config exampleEntropy cDrained
      (.receive ackMessage) .consumed cChecking :=
    .receive (.done _ cDrained_quiet) (by decide) (.inl (by decide))
      (.ack _ _ _ h_ack_actionable (by rw [h_drained_phase]; decide)
        (by rw [h_drained_phase]; decide) rfl ack_lease)
      (.done _ cChecking_quiet)
  exact .append (.append (.append (.append (.append (.nil former_config_sound) boot) drained) ack)
    checking_drain) checked_bind

theorem reachable_late : FormerRun config exampleEntropy
    (actions ++ [.tick 1800000]) (observations ++ [.consumed]) late :=
  .append reachable_bound full_tick

private theorem late_pump_unique {t : ClientState}
    (pump : FormerPump config exampleEntropy late t) : t = late := by
  cases pump with
  | done _ no => simp [late_kind] at no
  | full => rfl
  | step timer _ =>
    cases timer with
    | ordinary _ room => exact (late_full room).elim
    | start kind _ => simp [late_kind] at kind
    | expiry _ kind => simp [late_kind] at kind

theorem tick_unique {o : ClientObservation} {t : ClientState}
    (transition : FormerTransition config exampleEntropy bound (.tick 1800000) o t) :
    o = .consumed ∧ t = late := by
  cases transition with
  | tick pumpedClock pumped =>
    have same := late_pump_unique pumpedClock
    subst same
    exact ⟨rfl, late_pump_unique pumped⟩

/-- Only timing fields are used below. Seconds are the protocol clock;
the engine clock is milliseconds. All fields describing a BOUND exchange
are taken from the concrete run rather than supplied as assumptions. -/
def view (s : ClientState) : Dhcp.ClientState where
  phase := match s.phase with
    | .bound => .bound
    | .renewing => .renewing
    | .rebinding => .rebinding
    | _ => .init
  xid := s.xid
  sentAt := s.requestAt / 1000
  processStartedAt := s.startedAt / 1000
  discoverSecs := s.discoverSecs
  discoverDst := s.discoverDestination
  offers := []
  chosen := none
  lease := s.lease.map fun l => {
    addr := l.configuration.address, server := l.server,
    t1 := l.t1.map (· / 1000), t2 := l.t2.map (· / 1000), expiry := l.expires.map (· / 1000) }
  remembered := none
  informAddr := s.informAddress
  unicastLeft := 0
  lastDst := s.discoverDestination
  broadcastTried := true
  clientId := config.clientId
  noReuse := if s.rebootRejected then (s.remembered.map (·.configuration.address)).toList else []

theorem late_breaks_timers :
    ¬ Dhcp.ClientTimersMust (view bound) (.timeT1 1800) (view late) := by
  intro must
  have no := must.1 {
    addr := 0xc000020a, server := 0xc0000201,
    t1 := some 1800, t2 := some 3150, expiry := some 3600 }
    1800 (by decide) rfl (by decide) rfl (by decide)
  exact no (by decide)

/-- Every implementation meeting the engine contract on this reachable
input violates the protocol's timer contract on that same input. -/
theorem engine_timer_conflict
    (step : Entropy → ClientState → ClientAction → ClientObservation × ClientState)
    (correct : FormerCorrect config step) :
    ¬ Dhcp.ClientTimersMust (view bound) (.timeT1 1800)
      (view (step exampleEntropy bound (.tick 1800000)).2) := by
  have follows := correct exampleEntropy actions observations bound reachable_bound
    (.tick 1800000) ⟨.consumed, late, full_tick⟩
  have same := (tick_unique follows).2
  rw [same]
  exact late_breaks_timers

/-- The corrected setup rejects the four-slot run because it cannot
reserve both mandatory requests and expiry after binding. -/
theorem former_setup_rejected : ¬ config.Sound := by
  intro sound
  have small := sound.2.2.2.2.2.2.2.2.2.2.2
  change 6 ≤ 4 at small
  omega

private theorem sound_of_run {c : ClientConfig} {r : Entropy} {acts obs s}
    (run : ClientRun c r acts obs s) : c.Sound := by
  induction run with
  | nil sound => exact sound
  | append _ _ ih => exact ih

theorem former_run_rejected : ¬ ClientRun config exampleEntropy
    (actions ++ [.tick 1800000]) (observations ++ [.consumed]) late := by
  intro run
  exact former_setup_rejected (sound_of_run run)

#print axioms former_config_sound
#print axioms full_tick
#print axioms reachable_bound
#print axioms reachable_late
#print axioms tick_unique
#print axioms late_breaks_timers
#print axioms engine_timer_conflict
#print axioms former_setup_rejected
#print axioms former_run_rejected

end DhcpEngineSpec.TimerConflict
