import EngineHttp1Acceptance.Fixture
import Http1Engine.Effect.Http1.TimeoutOpen
import Http1Engine.Effect.Http1.TimeoutClient
import Http1BridgeEncoderState

/-! Nonzero opening time, distinct waits, and three wrong clocks. -/

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineRuns Http1EngineAcceptance Http1OverPipeAcceptance Http1Timeout

namespace Http1ClockExample

private abbrev E := Http1 Unit Unit Unit NoClock 1024#usize 270#usize 1#usize 6#usize 6#usize
private abbrev Driver := Calls E Unit Unit Unit NoClock
private def real : Driver := native aRU aMU cBU hHU kKU fixtureClock
private def settings : Config := { cfg with idle_timeout := some 2000#u64 }

private def disabled (s : E) : E := { s with config := { s.config with idle_timeout := none } }

/-- This clock advertises its idle time but ignores it when stepping. -/
private def neverStops : Driver := { real with
  advance := fun s => do
    let (did, after) ← real.advance (disabled s)
    ok (did, { after with config := s.config })
  step := fun s now => do
    let (did, after) ← real.step (disabled s) now
    ok (did, { after with config := s.config }) }

/-- This one also leaves idle time out of the next wake. -/
private def noIdle : Driver := { neverStops with wake := fun s => real.wake (disabled s) }

/-- Starting a body forgets the requested wait. -/
private def forgetWait : Driver := { real with
  beginBody := fun s n kind _ expects => real.beginBody s n kind false expects
  above := fun s now cmd => do
    let (reply, after) ← real.above s now cmd
    match s.write, after.write with
    | .Ready, .Body w => ok (reply, { after with write := .Body { w with waiting := none } })
    | _, _ => ok (reply, after) }

private structure Fresh (s : E) : Prop extends Opened settings 10000#u64 s where
  made : real.new 10000#u64 settings false () () = ok (some s)

private theorem opened : ∃ s, Fresh s := by
  obtain ⟨d, hd⟩ := client_ok
  obtain ⟨e, he, -⟩ := Http1Bridge.Encoder.new_spec (LINES := 270#usize) kKU () cfg.decoder.limits
  have fits : Http1.fits 1024#usize 270#usize 1#usize 6#usize 6#usize
      aRU aMU cBU hHU kKU fixtureClock settings false = ok true := fits_ok false
  obtain ⟨s, made, init⟩ := open_client aRU aMU cBU hHU kKU fixtureClock 10000#u64 () () fits hd he
  exact ⟨s, { toOpened := init, made := made }⟩

private theorem quiet {s : E} (h : Fresh s) (cfg : Config) (w : Write)
    (tick : writeTickDue 10000#u64 w = false) : QuietClient { s with config := cfg, write := w } where
  live := h.live
  client := h.client
  read := h.read
  below := h.below
  segment := h.segment
  budget := by simp only [h.pending]; scalar_tac
  room := by simp [Space, h.user, h.wire]
  tick := by simp [h.now, tick]

private theorem alarm {s : E} (h : Fresh s) (w : Write)
    (tick : writeTickDue 10000#u64 w = false) :
    real.wake { s with write := w } = ok (earliest (writeAlarm w) (some 12000#u64)) := by
  have ready : QuietClient { s with write := w } := quiet h s.config w tick
  have enabled : IdleEnabled { s with write := w } := by
    exact ⟨by simp [Space, h.peer, h.user, h.wire], by simp [h.client]⟩
  have deadline := idle_deadline aRU aMU cBU hHU kKU fixtureClock
    (duration := 2000#u64) (due := 12000#u64) (by simp [h.config, settings]) (by simp [h.last]) enabled
  exact wake_client aRU aMU cBU hHU kKU fixtureClock ready deadline (by simp [h.now])

private theorem wake_test {s : E} (h : Fresh s) :
    real.wake s = ok (some 12000#u64) ∧ noIdle.wake s = ok none := by
  have ready : QuietClient (disabled s) := quiet h _ s.write (by rw [h.write]; rfl)
  have off := no_idle aRU aMU cBU hHU kKU fixtureClock (s := disabled s) rfl
  have noAlarm := wake_client aRU aMU cBU hHU kKU fixtureClock ready off (by simp)
  change real.wake (disabled s) = ok (earliest (writeAlarm s.write) none) at noAlarm
  have atOpen := alarm h s.write (by rw [h.write]; rfl)
  have noWait : writeAlarm s.write = none := by rw [h.write]; rfl
  rw [noWait] at atOpen noAlarm
  exact ⟨atOpen, noAlarm⟩

private theorem mark {s : E} (h : Fresh s) : real.activity s = ok s := by
  change rules.Http1.active aRU aMU cBU hHU kKU fixtureClock s = ok s
  rw [active_eq]
  have same := h.now.trans h.last.symm
  cases s
  simp only at same ⊢
  rw [same]

structure TwoWakes (s next : E) : Prop where
  first : Since real settings 10000#u64 none s
  idle : real.wake s = ok (some 12000#u64)
  sent : Since real settings 10000#u64 (some (0#u64, 10000#u64)) next
  release : real.wake next = ok (some 11000#u64)

/-- The native clock gives both settings their own wake, starting at tick 10000. -/
theorem native_wakes : ∃ s next, TwoWakes s next := by
  obtain ⟨s, h⟩ := opened
  obtain ⟨w, run, wait⟩ := start_length aRU aMU cBU hHU kKU fixtureClock s 0#u64 4#u64 true
  have trace := Since.waiting (calls := real) (mark h) run
  have sent : Since real settings 10000#u64 (some (0#u64, 10000#u64)) { s with write := .Body w } := by
    rw [← h.now, ← h.config]
    exact trace
  have time : w.waiting = some 11000#u64 := by
    rw [h.now, h.config] at wait
    exact wait.trans (by decide +kernel)
  have tick : writeTickDue 10000#u64 (.Body w) = false := by simp [writeTickDue, time]
  have alarmAt := alarm h (.Body w) tick
  rw [writeAlarm, time] at alarmAt
  exact ⟨s, _, { first := .opened h.made, idle := (wake_test h).1, sent := sent, release := alarmAt }⟩

private theorem missed {s : E} (h : Fresh s) :
    let timed := { s with now := max s.now 12000#u64 }
    neverStops.advance timed = ok (false, timed) := by
  have off : rules.Http1.wake aRU aMU cBU hHU kKU fixtureClock (disabled s) = ok none :=
    (wake_test h).2
  have before := (step_before_wake aRU aMU cBU hHU kKU fixtureClock
    (now := 12000#u64) off (by simp)).1
  have later : 12000#u64 > (disabled s).now := by simp [disabled, h.now]
  rw [ite_eq_left later] at before
  have run := quiet_advance aRU aMU cBU hHU kKU fixtureClock before
  simp only [max_eq_right (le_of_lt later)] at run
  have clock : max s.now 12000#u64 = 12000#u64 := max_eq_right (le_of_lt later)
  simp only [disabled] at run
  simp only [clock, neverStops, real, native, disabled, run, bind_ok, uncurry_apply_pair]

private theorem idle_check {calls : Driver} {s : E} (h : Fresh s)
    (made : calls.new 10000#u64 settings false () () = ok (some s)) (claim : Timeouts calls) :
    WakesBy calls s 12000#u64 ∧ Expire calls s 12000#u64 := by
  obtain ⟨users, writes⟩ := Http1EnginePorts.new_retryQueues aRU aMU cBU hHU kKU fixtureClock h.made
  have check := (claim _ _ _ _ (.opened made) h.live
    (by rw [h.pending]; scalar_tac) users writes).1 12000#u64 ⟨2000, rfl, rfl⟩
    ⟨by simp [Space, h.peer, h.wire, h.user], by simp [h.client]⟩
  exact ⟨check.1, check.2 _ le_rfl (by simp [h.below]) (by simp [IdleTurn, h.client])⟩

theorem missing_idle_refuted : ¬ Timeouts noIdle := by
  intro claim
  obtain ⟨s, h⟩ := opened
  obtain ⟨_, wake, _⟩ := (idle_check (calls := noIdle) h h.made claim).1
  rw [(wake_test h).2] at wake
  simp at wake

theorem missed_step_refuted : ¬ Timeouts neverStops := by
  intro claim
  obtain ⟨s, h⟩ := opened
  have noFirst {effect} (run : First neverStops s 12000#u64 effect) : False := by
    obtain ⟨_, first, _⟩ := run
    simp [missed h] at first
  exact (idle_check (calls := neverStops) h h.made claim).2.elim noFirst noFirst

theorem forgotten_wait_refuted : ¬ Timeouts forgetWait := by
  intro claim
  obtain ⟨s, h⟩ := opened
  obtain ⟨users, writes⟩ := Http1EnginePorts.new_retryQueues aRU aMU cBU hHU kKU fixtureClock h.made
  obtain ⟨w, run, wait⟩ := start_length aRU aMU cBU hHU kKU fixtureClock s 0#u64 4#u64 false
  have trace : Since forgetWait s.config s.now (some (0#u64, s.now)) { s with write := .Body w } :=
    .waiting (active := s) (kind := .Length 4#u64) (mark h) run
  have check := (claim _ _ _ _ trace h.live (by simp only [h.pending]; scalar_tac) users writes).2
    0#u64 s.now 11000#u64 rfl (by rw [h.now, h.config]; rfl)
    (by simp [Space, h.user, h.wire])
  obtain ⟨t, hit, bound⟩ := check.1
  have forgot : w.waiting = none := wait
  have tick : writeTickDue 10000#u64 (.Body w) = false := by simp [writeTickDue, forgot]
  have late := alarm h (.Body w) tick
  rw [writeAlarm, forgot] at late
  have eq : some 12000#u64 = some t := Result.ok_injective (late.symm.trans hit)
  obtain rfl := Option.some.inj eq
  exact (by decide : ¬ (12000#u64 : U64) ≤ 11000#u64) bound

end Http1ClockExample
