import Http1Engine.Effect.Timeout.Turns

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineRuns
open Http1EngineLengthBody (Pushed bind_eq_ok)
open fictionet_core (Time)
open Http1Timeout
open Http1EngineReturns

set_option autoImplicit false

namespace Http1Timeout

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

local notation "Engine" => Http1 B H K C HEAD LINES PENDING USER WIRE
local notation "driver" => native (HEAD := HEAD) (LINES := LINES) (PENDING := PENDING)
  (USER := USER) (WIRE := WIRE) aR aM cB hH kK cC

variable {s next : Http1 B H K C HEAD LINES PENDING USER WIRE}

variable {mid : Http1 B H K C HEAD LINES PENDING USER WIRE}

theorem Writer.trans (first : Writer s mid) (last : Writer mid next)
    {xs ys} (before : Pushed s.user mid.user xs) (after : Pushed mid.user next.user ys) :
    Writer s next := by
  cases last
  case same eq => exact first.then_same eq after
  case stop ended => exact .stop ended
  case release w body release notice =>
    have original := first
    cases first with
    | same same =>
      obtain ⟨_, sent, mem⟩ := notice
      refine .release w (same.symm.trans body) release ?_
      exact ⟨_, before.trans sent, List.mem_append_right _ mem⟩
    | stop stop => rw [stop] at body; contradiction
    | release _ _ cleared _ =>
      have eq := Write.Body.inj (cleared.symm.trans body)
      subst w
      exact original.then_same (release.trans cleared.symm) after

theorem Writer.wait (h : Writer s next) : WaitKept s next := by
  intro w _ body _
  cases h with
  | same eq => exact .inl (eq.trans body)
  | stop stop => exact .inr (.inl stop)
  | release _ old cleared notice =>
    cases Write.Body.inj (body.symm.trans old)
    exact .inr (.inr ⟨cleared, notice⟩)

theorem Writer.released {w : Sending} (h : Writer s next) (body : s.write = .Body w)
    (free : w.waiting = none) : next.write = .Body w ∨ next.write = .Ended := by
  cases h with
  | same eq => exact .inl (eq.trans body)
  | stop stop => exact .inr stop
  | release _ old cleared _ =>
    cases Write.Body.inj (body.symm.trans old)
    rw [← free] at cleared
    exact .inl cleared

theorem turn_writer {calls : Calls (Http1 B H K C HEAD LINES PENDING USER WIRE) B H K C} {did}
    (turn : Turn calls Checked s did next) :
    Writer s next ∧ ∃ es, Pushed s.user next.user es := by
  induction turn with
  | done _ check => exact ⟨check.write, check.events⟩
  | more _ check _ ih =>
    obtain ⟨_, before⟩ := check.events
    obtain ⟨_, after⟩ := ih.2
    exact ⟨check.write.trans ih.1 before after, _, before.trans after⟩

inductive InputTurn (s : Engine) (t : Time) (ev : fictionet_interface_byte_stream.Event B)
    (next : Engine) : Prop where
  | fed (fed : Engine) (did : Bool) (empty : s.segment = none)
      (feed : rules.Http1.receive_stream aR aM cB hH kK cC {s with now := max s.now t.micros} ev = ok fed)
      (turn : Turn driver Checked fed did next)

theorem checked_input {cfg opened turns t ev} (run : Run driver cfg opened turns s)
    (call : Http1.take_below aR aM cB hH kK cC s t ev = ok (.Ok (), next)) :
    InputTurn aR aM cB hH kK cC s t ev next := by
  obtain ⟨timed, fed, did, h⟩ := take_event_readback aR aM cB hH kK cC _ _ _ _ call
  have path := Http1EngineReturns.Underway.take run h.room h.time h.feed
  have tick := Result.ok_injective ((time_max ..).symm.trans h.time)
  subst timed
  have clean := feed_read aR aM cB hH kK cC h.feed (reads_body (s := s) aR aM cB hH kK cC run)
  have loop := h.settle
  rw [Http1EngineLengthBody.settle_eq] at loop
  obtain ⟨moved, _, turn⟩ := checked_loop aR aM cB hH kK cC _ _ _ loop path clean
  have room := h.room
  rw [room_below_eq, ok.injEq] at room
  have empty : s.segment = none := by simpa using (Bool.and_eq_true _ _).mp room |>.2
  exact .fed fed moved empty h.feed turn

private theorem below_writer {cfg opened turns t ev answer} (run : Run driver cfg opened turns s)
    (call : Http1.take_below aR aM cB hH kK cC s t ev = ok (answer,next)) : Writer s next := by
  cases answer with
  | Err back =>
    obtain ⟨_, rfl⟩ := Http1EnginePortIntake.take_below_refused aR aM cB hH kK cC call
    exact .same rfl
  | Ok u =>
    cases u
    cases checked_input aR aM cB hH kK cC run call
    rename_i fed _ _ feed turn
    have writer := (turn_writer turn).1
    have same : fed.write = s.write ∧ fed.user = s.user := by
      cases http1_take_below_effect aR aM cB hH kK cC _ _ _ feed with
      | sameCore sc user => exact ⟨sc.write, user⟩
      | loaded _ _ _ eq => rw [eq]; exact ⟨rfl,rfl⟩
    simpa only [Writer, same.1, same.2] using writer

theorem http1_step_wait : StepWait driver := by
  intro cfg opened turns s run
  constructor
  · intro now did final call
    have write := (turn_writer (checked_step aR aM cB hH kK cC run call)).1
    exact write.wait
  · intro now event answer final call
    exact (below_writer aR aM cB hH kK cC run call).wait

end Http1Timeout
