import Http1Engine.Effect.Timeout.ResponseCost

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

private theorem dispatched_cost {cmd done}
    (h : CommandStepRun aR aM cB hH kK cC s next cmd done) : Cost s next 1 4 := by
  cases h
  case close call =>
    cases (application_close_iff ..).mp call <;> grind only [Cost, → stop_cost]
  case finishCloseDelim call =>
    cases (send_close_delimited_end_iff ..).mp call <;>
      grind only [Cost, → half_cost, → finish_live]
  case process call => cases (process_iff ..).mp call <;> grind only [Cost]
  case processed call => cases (processed_iff ..).mp call <;> grind only [Cost]
  all_goals grind only [Cost, → content_cost, → request_cost, → response_cost, → end_cost]

theorem command_safe {cfg opened turns t cmd} (run : Run driver cfg opened turns s)
    (call : Http1.take_above aR aM cB hH kK cC s t cmd = ok (.Ok (), next)) : Safe next := by
  intro live
  obtain ⟨_, timed, time, action⟩ := Http1EngineOverPipe.take_above_readback aR aM cB hH kK cC _ _ _ _ call
  rw [time_max, ok.injEq] at time
  subst timed
  have cost : Cost s next 2 4 := by
    cases (command_iff ..).mp action <;> grind only [Cost, → dispatched_cost, → emit_cost]
  obtain ⟨up, users, writes⟩ := cost live
  have free := http1_timeout_space aR aM cB hH kK cC _ _ _ _ run up _ _ _ call
  have := free.2.1
  have := free.1
  exact plenty (by omega) (by omega)

end Http1Timeout
