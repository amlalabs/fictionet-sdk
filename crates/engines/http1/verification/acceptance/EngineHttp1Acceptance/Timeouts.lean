import EngineHttp1Acceptance.Fixture
import Http1Engine.TimeoutSpec
import Http1Engine.Effect.Http1.RetryQueues
import Http1BridgeEncoderState

/-! Nonzero opening time, distinct waits, and three wrong clocks. -/

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineAcceptance Http1OverPipeAcceptance Http1Timeout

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

private structure Fresh (s : E) : Prop where
  made : real.new 10000#u64 settings false () () = ok (some s)
  config : s.config = settings
  client : s.server = false
  live : s.connection.live = true
  peer : s.connection.peer_ended = false
  read : s.read = .Head
  write : s.write = .Ready
  now : s.now = 10000#u64
  last : s.last_activity = 10000#u64
  below : s.below = .Open
  segment : s.segment = none
  user : s.user.len = 0#usize
  wire : s.wire.len = 0#usize
  parked : s.parked = 0#usize
  pending : s.rules.pending = 0#usize

private theorem opened : ∃ s, Fresh s := by
  obtain ⟨d, hd⟩ := client_ok
  obtain ⟨e, he, -⟩ := Http1Bridge.Encoder.new_spec (LINES := 270#usize) kKU () cfg.decoder.limits
  obtain ⟨t, ht⟩ := table_new_ok U64 (Exchange Unit) 1#usize
  obtain ⟨q, hq⟩ := queue_new_ok (Wire Unit) 6#usize
  obtain ⟨u, hu⟩ := queue_new_ok (Event Unit) 6#usize
  have fits : Http1.fits 1024#usize 270#usize 1#usize 6#usize 6#usize
      aRU aMU cBU hHU kKU fixtureClock settings false = ok true := fits_ok false
  suffices ∃ s, real.new 10000#u64 settings false () () = ok (some s) ∧ Fresh s by
    exact ⟨_, this.choose_spec.2⟩
  ·
    simp only [real, native, Http1.new, fits, fixtureClock, bind_ok, Bool.false_eq_true,
      ↓reduceIte, show settings.decoder = cfg.decoder by rfl, hd, he, ht, hq, hu, connection.Rules.new]
    refine ⟨_, rfl, ?_⟩
    constructor
    · simp only [real, native, Http1.new, fits, fixtureClock, bind_ok, Bool.false_eq_true,
        ↓reduceIte, show settings.decoder = cfg.decoder by rfl, hd, he, ht, hq, hu, connection.Rules.new]
    all_goals rfl


private def waiting (s : E) (due : Option U64) : E :=
  { s with write := .Body ⟨0#u64, some 4#u64, due, true, true, false, ⟨false, false⟩⟩ }

private theorem wake_test {s : E} (h : Fresh s) :
    real.wake s = ok (some 12000#u64) ∧
    noIdle.wake s = ok none ∧
    real.wake (waiting s (some 11000#u64)) = ok (some 11000#u64) ∧
    forgetWait.wake (waiting s none) = ok (some 12000#u64) := by
  have sum : U64.checked_add 10000#u64 2000#u64 = some 12000#u64 := by decide +kernel
  have width := usize_sub_eq 6#usize 0#usize 6#usize (by simp) (by simp)
  have ends := usize_add_eq 0#usize 2#usize 2#usize (by simp)
  simp [noIdle, neverStops, forgetWait, real, native, disabled, waiting, rules.Http1.wake,
    rules.Http1.enabled, rules.Http1.own_work, rules.Http1.readable, rules.Http1.message_ready,
    rules.Http1.end_ready, rules.Http1.read_room, rules.Http1.room, rules.Http1.idle_deadline,
    rules.Http1.timed_out, rules.Http1.stop_writes, rules.Http1.may_close_locally, rules.later,
    rules.RULE_EVENTS, rules.RULE_WRITES, rules.READ_WRITES, rules.HEAD_EVENTS,
    connection.Rules.impl.pending, fictionet_core.queue.Queue.impl.len, width, ends, sum,
    h.live, h.peer, h.now, h.last, h.write, h.read, h.client, h.config, h.segment, h.user, h.wire,
    h.pending, h.parked, h.below, settings, core.option.Option.is_some]



private theorem mark {s : E} (h : Fresh s) : real.activity s = ok s := by
  have eq := h.now.trans h.last.symm
  cases s
  simp only [real, native, rules.Http1.active] at *
  rw [eq]

/-- The native clock gives both settings their own wake, starting at tick 10000. -/
theorem native_wakes :
    ∃ s next : E, Since real settings 10000#u64 none s ∧
      real.wake s = ok (some 12000#u64) ∧
      Since real settings 10000#u64 (some (0#u64, 10000#u64)) next ∧
      real.wake next = ok (some 11000#u64) := by
  obtain ⟨s, h⟩ := opened
  refine ⟨s, waiting s (some 11000#u64), .opened h.made, (wake_test h).1, ?_, (wake_test h).2.2.1⟩
  rw [← h.now, ← h.config]
  apply Since.waiting (active := s) (kind := .Length 4#u64) (mark h)
  have sum : U64.checked_add 10000#u64 1000#u64 = some 11000#u64 := by decide +kernel
  simp [real, native, waiting, rules.Http1.start_request_body, rules.later, h.now, h.config,
    settings, cfg, sum]

private theorem missed {s : E} (h : Fresh s) :
    let timed := { s with now := max s.now 12000#u64 }
    neverStops.advance timed = ok (false, timed) := by
  have width := usize_sub_eq 6#usize 0#usize 6#usize (by simp) (by simp)
  have ends := usize_add_eq 0#usize 2#usize 2#usize (by simp)
  simp [neverStops, real, native, disabled, rules.Http1.advance, rules.Http1.drive,
    rules.Http1.own_work, rules.Http1.receive, rules.Http1.readable, rules.Http1.message_ready,
    rules.Http1.end_ready, rules.Http1.read_room, rules.Http1.room, rules.Http1.idle_deadline,
    rules.Http1.timed_out, rules.RULE_EVENTS, rules.RULE_WRITES, rules.READ_WRITES, rules.HEAD_EVENTS,
    connection.Rules.impl.pending, fictionet_core.queue.Queue.impl.len, width, ends,
    h.live, h.write, h.read, h.client, h.segment, h.user, h.wire, h.pending, h.parked, h.below]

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
  rw [(wake_test h).2.1] at wake
  simp at wake

theorem missed_step_refuted : ¬ Timeouts neverStops := by
  intro claim
  obtain ⟨s, h⟩ := opened
  rcases (idle_check (calls := neverStops) h h.made claim).2 with
    ⟨_, first, _⟩ | ⟨_, first, _⟩ <;> simp [missed h] at first

theorem forgotten_wait_refuted : ¬ Timeouts forgetWait := by
  intro claim
  obtain ⟨s, h⟩ := opened
  obtain ⟨users, writes⟩ := Http1EnginePorts.new_retryQueues aRU aMU cBU hHU kKU fixtureClock h.made
  have trace : Since forgetWait s.config s.now (some (0#u64, s.now)) (waiting s none) := by
    apply Since.waiting (active := s) (kind := .Length 4#u64)
    · exact mark h
    · simp [forgetWait, real, native, waiting, rules.Http1.start_request_body]
  have check := (claim _ _ _ _ trace h.live (by change s.rules.pending.val + 2 ≤ _
                                                rw [h.pending]; scalar_tac) users writes).2
    0#u64 s.now 11000#u64 rfl (by rw [h.now, h.config]; rfl)
    (by simp [Space, waiting, h.user, h.wire])
  obtain ⟨t, hit, bound⟩ := check.1
  rw [(wake_test h).2.2.2] at hit
  obtain rfl := Option.some.inj (Result.ok_injective hit)
  exact (by decide : ¬ (12000#u64 : U64) ≤ 11000#u64) bound


end Http1ClockExample
