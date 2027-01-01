import Http1Engine.Effect.Timeout.Effects
import Http1Engine.Effect.Timeout.Space
import Http1Engine.Top.Timeouts
import EngineHttp1Acceptance.IntakeRetry
import Http1Engine.Effect.Http1.TimeoutOpen
import Http1Engine.Effect.Http1.TimeoutClient
import Http1BridgeEncoderState

/-! Nonzero opening time, distinct waits, and four wrong clocks. -/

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

/-- The fixture accepts a prevalidated request head. Both variants run
the native body transition, one with the wait bit cleared. -/
private def intake (keep : Bool) : Driver := { real with
  above := fun s now cmd => do
    match cmd with
    | .Request _ _ _ _ _ _ kind wait =>
      let timed := { s with now := max s.now now.micros, last_activity := max s.now now.micros }
      let started ← rules.Http1.start_request_body aRU aMU cBU hHU kKU fixtureClock timed
        0#u64 kind (keep && wait) true
      ok (.Ok (), started)
    | _ => real.above s now cmd }

private def request : Command Unit Unit :=
  .Request () Http1RequestFixture.requestContext Http1RequestFixture.requestLine.method
    Http1RequestFixture.requestLine.target Http1RequestFixture.requestLine.version () (.Length 4#u64) true

private def forgetWait := intake false

private structure Fresh (s : E) : Prop extends Opened settings ⟨10000#u64⟩ s where
  made : real.new ⟨10000#u64⟩ settings false () () = ok (some s)

private theorem opened : ∃ s, Fresh s := by
  obtain ⟨d, hd⟩ := client_ok
  obtain ⟨e, he, -⟩ := Http1Bridge.Encoder.new_spec (LINES := 270#usize) kKU () cfg.decoder.limits
  have fits : Http1.fits 1024#usize 270#usize 1#usize 6#usize 6#usize
      aRU aMU cBU hHU kKU fixtureClock settings false = ok true := fits_ok false
  obtain ⟨s, made, init⟩ := open_client aRU aMU cBU hHU kKU fixtureClock ⟨10000#u64⟩ () () fits hd he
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
    real.wake { s with write := w } = ok ((earliest (writeAlarm w) (some 12000#u64)).map Machines.moment) := by
  have ready : QuietClient { s with write := w } := quiet h s.config w tick
  have enabled : IdleEnabled { s with write := w } := by
    exact ⟨by simp [Space, h.peer, h.user, h.wire], by simp [h.client]⟩
  have deadline := idle_deadline aRU aMU cBU hHU kKU fixtureClock
    (duration := 2000#u64) (due := 12000#u64) (by simp [h.config, settings]) (by simp [h.last]) enabled
  exact wake_client aRU aMU cBU hHU kKU fixtureClock ready deadline (by simp [h.now])

private theorem wake_test {s : E} (h : Fresh s) :
    real.wake s = ok (some ⟨12000#u64⟩) ∧ noIdle.wake s = ok none := by
  have ready : QuietClient (disabled s) := quiet h _ s.write (by rw [h.write]; rfl)
  have off := no_idle aRU aMU cBU hHU kKU fixtureClock (s := disabled s) rfl
  have noAlarm := wake_client aRU aMU cBU hHU kKU fixtureClock ready off (by simp)
  change real.wake (disabled s) = ok ((earliest (writeAlarm s.write) none).map Machines.moment) at noAlarm
  have atOpen := alarm h s.write (by rw [h.write]; rfl)
  have noWait : writeAlarm s.write = none := by rw [h.write]; rfl
  rw [noWait] at atOpen noAlarm
  exact ⟨atOpen, noAlarm⟩

private theorem take {s : E} (h : Fresh s) (keep : Bool) :
    ∃ w, (intake keep).above s ⟨10000#u64⟩ request = ok (.Ok (), { s with write := .Body w }) ∧
      w.waiting = if keep then some 11000#u64 else none := by
  obtain ⟨w, run, wait⟩ := start_length aRU aMU cBU hHU kKU fixtureClock s 0#u64 4#u64 keep
  have same : { s with now := max s.now 10000#u64, last_activity := max s.now 10000#u64 } = s := by
    have now := h.now
    have last := h.last
    cases s
    simp only at now last ⊢
    rw [now, last, max_self]
  refine ⟨w, ?_, ?_⟩
  · simp only [intake, request, same, Bool.and_true, run, bind_ok]
  · rw [h.now, h.config] at wait
    exact wait.trans (by cases keep <;> decide +kernel)

structure TwoWakes (s next : E) : Prop where
  first : real.new ⟨10000#u64⟩ settings false () () = ok (some s)
  idle : real.wake s = ok (some ⟨12000#u64⟩)
  sent : (intake true).above s ⟨10000#u64⟩ request = ok (.Ok (), next)
  release : real.wake next = ok (some ⟨11000#u64⟩)

/-- Both native wake calculations on the same clock as the prevalidated head. -/
theorem native_wakes : ∃ s next, TwoWakes s next := by
  obtain ⟨s, h⟩ := opened
  obtain ⟨w, sent, time⟩ := take h true
  have tick : writeTickDue 10000#u64 (.Body w) = false := by simp [writeTickDue, time]
  have alarmAt := alarm h (.Body w) tick
  rw [writeAlarm, time] at alarmAt
  exact ⟨s, _, { first := h.made, idle := (wake_test h).1, sent, release := alarmAt }⟩

private theorem missed {s : E} (h : Fresh s) :
    let timed := { s with now := max s.now 12000#u64 }
    neverStops.advance timed = ok (false, timed) := by
  have off : rules.Http1.wake aRU aMU cBU hHU kKU fixtureClock (disabled s) = ok none :=
    (wake_test h).2
  have before := (step_before_wake aRU aMU cBU hHU kKU fixtureClock
    (now := ⟨12000#u64⟩) off (by simp)).1
  have later : 12000#u64 > (disabled s).now := by simp [disabled, h.now]
  rw [ite_eq_left later] at before
  have run := quiet_advance aRU aMU cBU hHU kKU fixtureClock before
  simp only [max_eq_right (le_of_lt later)] at run
  have clock : max s.now 12000#u64 = 12000#u64 := max_eq_right (le_of_lt later)
  simp only [disabled] at run
  simp only [clock, neverStops, real, native, disabled, run, bind_ok, uncurry_apply_pair]

private theorem idle_check {calls : Driver} {s : E} (h : Fresh s)
    (made : calls.new ⟨10000#u64⟩ settings false () () = ok (some s)) (claim : Timeouts calls) :
    WakesBy calls s 12000#u64 ∧ Expire calls s ⟨12000#u64⟩ := by
  obtain ⟨m, history, deadlines⟩ := claim _ _ _ _ (.start made)
  cases history
  have check := (deadlines h.live).1 12000#u64 ⟨2000, rfl, rfl⟩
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
  have noFirst {effect} (run : First neverStops s ⟨12000#u64⟩ effect) : False := by
    obtain ⟨_, first, _⟩ := run
    simp [missed h] at first
  exact (idle_check (calls := neverStops) h h.made claim).2.elim noFirst noFirst

theorem forgotten_wait_refuted : ¬ Timeouts forgetWait := by
  intro claim
  obtain ⟨s, h⟩ := opened
  obtain ⟨w, sent, forgot⟩ := take h false
  have run : Run forgetWait settings ⟨10000#u64⟩ [(s, .above ⟨10000#u64⟩ request)]
      { s with write := .Body w } := .more (.start h.made) sent
  refine (claim _ _ _ _ run).elim fun _ checked => ?_
  have deadlines := checked.2
  cases checked.1 with
  | more prior changed _ =>
    cases prior
    simp only [Update, Committed, h.write, request, initial, max_self, ↓reduceIte] at changed
    subst_vars
    have check := (deadlines h.live).2 w.number 10000#u64 11000#u64 rfl rfl
      (by simp [Space, h.user, h.wire])
    obtain ⟨t, hit, bound⟩ := check.1
    have tick : writeTickDue 10000#u64 (.Body w) = false := by simp [writeTickDue, forgot]
    have late := alarm h (.Body w) tick
    rw [writeAlarm, forgot] at late
    have eq : some ⟨12000#u64⟩ = some t := Result.ok_injective (late.symm.trans hit)
    obtain rfl := Option.some.inj eq
    exact (by decide : ¬ (12000#u64 : U64) ≤ 11000#u64) bound

open fictionet_interface_streams
open Http1EngineRunsAcceptance

private abbrev Pipe := Http1 (Slice U8) Unit Unit NoClock 1024#usize 270#usize 1#usize 6#usize 6#usize
private def server : Calls Pipe (Slice U8) Unit Unit NoClock :=
  native sliceRef sliceMut sliceClone hHU kKU fixtureClock

/-- The port accepts the fragment on the previous tick. It advances
the clock, but leaves the last activity at the old instant. -/
private def ignoreReceipt := { server with
  below := fun s now ev => do
    let (reply, after) ← server.below s ⟨s.now⟩ ev
    ok (reply, { after with now := max s.now now.micros, last_activity := s.last_activity }) }

private theorem primed_clock {s primed : Pipe}
    (made : server.new ⟨0#u64⟩ cfg true () () = ok (some s))
    (ran : server.above s ⟨0#u64⟩ .Finish = ok (.Ok (), primed)) :
    primed.now = 0#u64 ∧ primed.last_activity = 0#u64 := by
  have run : Run server cfg ⟨0#u64⟩ [(s, .above ⟨0#u64⟩ .Finish)] primed := .more (.start made) ran
  obtain ⟨_, history⟩ := http1_timeout_history sliceRef sliceMut sliceClone hHU kKU fixtureClock run
  cases history with
  | more prior changed record =>
    cases prior
    simp only [Update, Committed, Progress, initial, max_self] at changed
    grind only [cases Recorded]

theorem ignored_receipt_refuted : ¬ Timeouts ignoreReceipt := by
  intro claim
  refine (pipe_data_intake hHU).elim fun s states => ?_
  refine states.elim fun primed after => ?_
  refine after.elim fun blocked pipe => ?_
  have made := pipe.1
  have ran := pipe.2.1
  have loaded := pipe.2.2.1
  obtain ⟨now, last⟩ := primed_clock made ran
  let event := fictionet_interface_byte_stream.Event.Data Streams.Over.Example.o₁
  let next := { blocked with now := max primed.now 1#u64, last_activity := primed.last_activity }
  have taken : ignoreReceipt.below primed ⟨1#u64⟩ event = ok (.Ok (), next) := by
    simp only [ignoreReceipt, server, native, event, now, loaded, bind_ok, uncurry_apply_pair, next]
  have run : Run ignoreReceipt cfg ⟨0#u64⟩
      [(primed, .below ⟨1#u64⟩ event), (s, .above ⟨0#u64⟩ .Finish)] next :=
    .more (.more (.start made) ran) taken
  refine (claim _ _ _ _ run).elim fun _ checked => ?_
  cases checked.1 with
  | more prior changed record =>
    cases prior with
    | more _ _ old =>
      have arrived (prev : Times) : ArrivalDue sliceRef cfg prev ⟨1#u64⟩ event := by
        use Streams.Over.Example.o₁, 1#usize, 1#usize
        simp [event, first_fragment_sizes.1, first_fragment_sizes.2, cfg]
      simp only [Update] at changed
      have fresh := changed.2 (arrived _)
      rw [← old.clock, now, ← record.stamp] at fresh
      change primed.last_activity = max 0#u64 1#u64 at fresh
      rw [last] at fresh
      exact (by decide : ¬ (0#u64 : U64) = max 0#u64 1#u64) fresh

/-- The only work in this step is the native Continue release. -/
private theorem release {s : E} (h : Fresh s) {w : Sending} (time : w.waiting = some 11000#u64) :
    let pending := { s with write := Write.Body w }
    let timed := { pending with now := max pending.now 11000#u64 }
    ∃ after, real.advance timed = ok (true, after) ∧ TickEffect timed after w ∧
      real.step pending ⟨11000#u64⟩ = ok (true, after) := by
  intro pending timed
  have held : Http1EnginePorts.RetryQueues timed :=
    Http1EnginePorts.new_retryQueues aRU aMU cBU hHU kKU fixtureClock (s := s) h.made
  have now : timed.now = 11000#u64 := by simp [timed, pending, h.now]
  obtain ⟨after, move, post⟩ := tick_action aRU aMU cBU hHU kKU fixtureClock (s := timed)
    h.live (by simp [timed, pending, h.below]) held (by simp [Space, timed, pending, h.user, h.wire])
    (w := w) rfl (by simp [writeTickDue, timed, pending, h.now, time])
  have live : after.connection.live = true := by rw [post.live]; exact h.live
  have client : after.server = false := post.client.trans h.client
  have room : Space after 4 := by
    have size := post.sent.len
    simp [timed, pending, h.user] at size
    simp [Space, size, post.wire, timed, pending, h.wire]
  have ready : QuietClient after :=
    { live, client, read := post.read.trans h.read, below := post.below.trans h.below
      segment := post.segment.trans h.segment, room
      budget := by rw [post.pending]; change s.rules.pending.val + 2 ≤ _; rw [h.pending]; scalar_tac
      tick := by simp [post.body, writeTickDue] }
  have enabled : IdleEnabled after := by
    refine ⟨⟨room.1, ?_⟩, by simp [client]⟩
    simp [post.wire, post.live, timed, pending, h.peer, h.wire]
  have deadline := idle_deadline aRU aMU cBU hHU kKU fixtureClock
    (duration := 2000#u64) (due := 12000#u64) (by simp [post.config, timed, pending, h.config, settings])
    (by simp [post.last, timed, pending, h.last]) enabled
  have wake := wake_client aRU aMU cBU hHU kKU fixtureClock ready deadline (by simp [post.now, now])
  rw [post.body, writeAlarm] at wake
  have rest := (step_before_wake aRU aMU cBU hHU kKU fixtureClock
    (now := ⟨0#u64⟩) wake (by simp [earliest])).1
  rw [ite_eq_right (by scalar_tac)] at rest
  refine ⟨after, move, post, ?_⟩
  obtain ⟨_, eq, _, step⟩ := first_rule aRU aMU cBU hHU kKU fixtureClock
    (s := pending) (now := ⟨11000#u64⟩) (effect := fun _ => True) move trivial
  cases (Prod.mk.inj (Result.ok_injective (move.symm.trans eq))).2
  exact (step true after).mpr ⟨rfl, false, rest⟩

/-- Restarting the idle clock on every working step also restarts it
when a local wait expires without any traffic. -/
private def restart : Driver := { intake true with
  advance := fun s => do
    let (did, after) ← real.advance s
    ok (did, if did then { after with last_activity := after.now } else after)
  step := fun s now => do
    let (did, after) ← real.step s now
    ok (did, if did then { after with last_activity := after.now } else after) }

/-- A working step clears a wait but fails to deliver its notice. -/
private def silent : Driver := { intake true with
  step := fun s now => do
    let (did, after) ← real.step s now
    if did then
      match after.write with
      | .Body w => ok (true, { after with write := .Body { w with waiting := none }, user := s.user })
      | _ => ok (true, after)
    else ok (false, after) }

theorem working_restart_refuted : ¬ StepActivity restart := by
  intro claim
  obtain ⟨s, h⟩ := opened
  obtain ⟨w, sent, time⟩ := take h true
  obtain ⟨after, move, post, step⟩ := release h time
  let pending := { s with write := Write.Body w }
  have run : Run restart settings ⟨10000#u64⟩ [(s, .above ⟨10000#u64⟩ request)] pending :=
    .more (.start h.made) sent
  have call : restart.step pending ⟨11000#u64⟩ = ok (true, { after with last_activity := after.now }) := by
    simp only [restart, pending, step, bind_ok, uncurry_apply_pair, ↓reduceIte]
  cases claim _ _ _ _ run _ _ _ call with
  | more ran law _ =>
    simp only [restart, pending, move, bind_ok, uncurry_apply_pair, ↓reduceIte] at ran
    cases (Prod.mk.inj (Result.ok_injective ran)).2
    have live : after.connection.live = true := by rw [post.live]; exact h.live
    obtain ⟨es, push, _, still⟩ := (law.2 live).2
    cases push.unique post.sent
    have eq := still (by simp [Traffic, post.wire, post.front, Message, pending, h.read])
    change after.now = s.last_activity at eq
    simp [post.now, h.now, h.last] at eq

theorem silent_release_refuted : ¬ StepWait silent := by
  intro claim
  obtain ⟨s, h⟩ := opened
  obtain ⟨w, sent, time⟩ := take h true
  obtain ⟨after, _, post, step⟩ := release h time
  let pending := { s with write := Write.Body w }
  have run : Run silent settings ⟨10000#u64⟩ [(s, .above ⟨10000#u64⟩ request)] pending :=
    .more (.start h.made) sent
  have call : silent.step pending ⟨11000#u64⟩ =
      ok (true, { after with write := .Body { w with waiting := none }, user := s.user }) := by
    simp only [silent, pending, step, bind_ok, uncurry_apply_pair, ↓reduceIte, post.body]
  rcases (claim _ _ _ _ run).1 _ _ _ call w 11000#u64 rfl time with same | ended | ⟨_, es, pushed, mem⟩
  · have eq := congrArg Sending.waiting (Write.Body.inj same)
    simp [time] at eq
  · contradiction
  · cases pushed.unique (Http1EngineLengthBody.Pushed.refl s.user)
    contradiction

end Http1ClockExample
