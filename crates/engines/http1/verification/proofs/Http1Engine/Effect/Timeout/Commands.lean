import Http1Engine.Effect.Timeout.HeadWrites
import Http1Engine.Effect.Timeout.Content
import Http1Engine.Effect.Timeout.Space
import Http1Engine.Effect.Http1.DirectedStep
import Http1Engine.Top.Timeouts

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineRuns
open Http1EngineLengthBody (Pushed bind_eq_ok)
open fictionet_core (Time)
open Http1Timeout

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

variable {cmd : Command B H} {done : Bool}

def Issued (s next : Engine) (cmd : Command B H) : Prop :=
  CommandMark s next ∧
    (s.write ≠ .Ready → next.write = s.write ∨ EndsWait cmd s next)

private theorem Issued.body (mark : CommandMark s next)
    (kind : EndsWait cmd s next = (WritesMore s next ∨ next.connection.live = false)) :
    Issued s next cmd := by
  refine ⟨mark, fun _ => ?_⟩
  rw [kind]
  rcases mark with same | wrote
  · exact .inl same.1
  cases live : next.connection.live
  · exact .inr (.inr rfl)
  · exact .inr (.inl (wrote live).1)

private theorem closing (free : s.wire.len.val + 6 ≤ WIRE.val)
    (call : rules.Http1.application_close aR aM cB hH kK cC s = ok (done, next)) :
    Issued s next (.Close : Command B H) := by
  cases (application_close_iff ..).mp call with
  | refused _ eq =>
    cases eq
    have quiet : CommandMark s s := .inl ⟨rfl, rfl, rfl⟩
    exact ⟨quiet, fun _ => .inl rfl⟩
  | closed _ _ stop eq =>
    cases eq
    have h := stop_result aR aM cB hH kK cC (by omega) stop
    exact ⟨.inr (fun live => ⟨(h.2 live).2.2, (h.2 live).2.1⟩), fun _ => .inr h.1⟩

private theorem issued (free : s.wire.len.val + 6 ≤ WIRE.val)
    (ran : CommandStepRun aR aM cB hH kK cC s next cmd done) : Issued s next cmd := by
  cases ran <;> subst cmd
  case request call =>
    have h := request_mark aR aM cB hH kK cC free call
    exact ⟨h.1, fun busy => .inl (h.2 busy)⟩
  case response call =>
    have h := response_mark aR aM cB hH kK cC free call
    exact ⟨h.1, fun busy => .inl (h.2 busy)⟩
  case content call => exact .body (content_mark aR aM cB hH kK cC free call) rfl
  case finishCloseDelim body _ call =>
    exact .body (close_end_mark aR aM cB hH kK cC body free call) rfl
  case finishBody call | finishWith call => exact .body (end_mark aR aM cB hH kK cC free call) rfl
  case process call =>
    cases (process_iff ..).mp call <;> grind only [Issued, CommandMark, occupied]
  case processed call =>
    cases (processed_iff ..).mp call <;> grind only [Issued, CommandMark, occupied]
  case close call => exact closing aR aM cB hH kK cC free call

private theorem refusal {mid : Http1 B H K C HEAD LINES PENDING USER WIRE}
    (h : Issued s mid cmd) (frame : Fixed mid next) : Issued s next cmd := by
  have same : EndsWait cmd s next = EndsWait cmd s mid := by
    cases cmd <;> simp [EndsWait, WritesMore, frame.write, frame.wire, frame.front, frame.connection]
  grind only [Issued, CommandMark, occupied, cases Fixed]

theorem above_mark {cfg opened turns t} (run : Run driver cfg opened turns s)
    (call : Http1.take_above aR aM cB hH kK cC s t cmd = ok (.Ok (), next)) :
    Issued {s with now := max s.now t.micros} next cmd := by
  have free (live : s.connection.live = true) :=
    (http1_timeout_space aR aM cB hH kK cC _ _ _ _ run live _ _ _ call).2.1
  obtain ⟨_, timed, time, action⟩ := Http1EngineOverPipe.take_above_readback aR aM cB hH kK cC _ _ _ _ call
  rw [time_max, ok.injEq] at time
  subst timed
  cases (command_iff ..).mp action with
  | dead _ emit =>
    have frame := emit_frame aR aM cB hH kK cC emit
    have quiet : CommandMark {s with now := max s.now t.micros} next :=
      .inl ⟨frame.write, by rw [occupied, frame.wire, frame.front]; rfl, frame.stamp⟩
    exact ⟨quiet, fun _ => .inl frame.write⟩
  | accepted live ran => exact issued aR aM cB hH kK cC (free live) ran
  | refused live _ _ ran _ emit =>
    have h := emit_frame aR aM cB hH kK cC emit
    refine refusal (issued aR aM cB hH kK cC (free live) ran) ?_
    constructor <;> grind only [cases Fixed]

theorem http1_command_wait : CommandWait driver := by
  intro cfg opened turns s run now cmd answer next call w due body _
  cases answer with
  | Err back =>
    rw [(Http1EnginePortIntake.take_above_refused aR aM cB hH kK cC call).1]
    exact .inl body
  | Ok u =>
    cases u
    have h := above_mark aR aM cB hH kK cC run call
    rcases h.2 (by simp [body]) with same | ends
    · exact .inl (same.trans body)
    · exact .inr ⟨rfl, by cases cmd <;> exact ends⟩

end Http1Timeout
