import Http1Engine.Effect.Timeout.HeadSpace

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

theorem data_space {rd b}
    (run : rules.Http1.receive_data aR aM cB hH kK cC s rd = ok (b,next)) :
    Cost s next 2 0 := by
  cases (receive_data_iff ..).mp run <;> grind only [Cost, active_eq, ok.injEq, → emit_cost]

private theorem end_space {rd}
    (run : rules.Http1.receive_end aR aM cB hH kK cC s rd = ok next) :
    Cost s next 2 0 := by
  obtain ⟨r⟩ := (receive_end_iff ..).mp run
  have post := r.hfr
  rw [← Result.ok_injective ((active_eq ..).symm.trans r.hact)] at post
  have h := (finish_receive_cost aR aM cB hH kK cC post).1
  grind only [Cost]

theorem failed_space {rd reason status}
    (run : rules.Http1.fail_body aR aM cB hH kK cC s rd reason status = ok next) :
    Cost s next 1 0 ∧ (next.connection.live = true → next.read = .Discard ∧ next.write = s.write) := by
  cases (fail_body_iff ..).mp run <;>
    grind only [Cost, → closed, → emit_cost, → emit_frame, cases Fixed]

theorem decoded_space {event base} (room : ReadSpace s)
    (run : rules.Http1.decoded aR aM cB hH kK cC s event base = ok next) : Safe next := by
  cases (decoded_iff ..).mp run
  case respHead _ call =>
    have result := response_space aR aM cB hH kK cC (by exact room) call
    exact result
  case brokenBody =>
    apply Cost.safe _ room
    rename_i call
    obtain ⟨post⟩ := (body_failure_iff ..).mp call
    have h := (failed_space aR aM cB hH kK cC post.fail_body).1
    grind only [Cost]
  all_goals apply Cost.safe _ room
  all_goals grind only [Cost, → request_space, → rejection_space, → rejection_dead, → data_space, → end_space]

theorem gave_up_space
    (run : rules.Http1.gave_up aR aM cB hH kK cC s = ok next) : Cost s next 2 0 := by
  cases (gave_up_iff ..).mp run <;> grind only [Cost, → rejection_dead, → failed_space]

end Http1Timeout
