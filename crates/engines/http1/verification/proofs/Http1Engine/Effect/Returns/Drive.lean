import Http1Engine.PublicReturns
import Http1Engine.Effect.Returns.SendError
import Http1Engine.Effect.Returns.Close
import Http1Engine.Effect.Http1.TimeoutTick

open Aeneas Aeneas.Std Result fictionet_engine_http1

set_option autoImplicit false

namespace Http1EngineReturns

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

variable (s : Http1 B H K C HEAD LINES PENDING USER WIRE)

open Http1EngineRuns Http1EnginePorts
local notation "Engine" => Http1 B H K C HEAD LINES PENDING USER WIRE

variable {s} {did : Bool}

theorem drive_returns (ops : Supplied aR aM cB hH kK cC) (held : RetryQueues s)
    {work : rules.Own} (task : rules.Http1.own_work aR aM cB hH kK cC s = ok (some work)) :
    ∃ next, rules.Http1.drive aR aM cB hH kK cC s = ok (true, next) := by
  simp only [drive_iff]
  cases work with
  | Tick =>
    cases body : s.write with
    | Ready | Ended =>
      exact ⟨_, .tick rfl task ((tick_iff ..).mpr (.other (by simp [body]) rfl))⟩
    | Body w =>
      have queued : RetryQueues { s with write := .Body { w with waiting := none } } := held
      obtain ⟨_, sent⟩ := emit_returns aR aM cB hH kK cC queued (.BodyMayProceed w.number) rfl rfl
      exact ⟨_, .tick rfl task ((tick_iff ..).mpr (.body w body sent))⟩
  | Timeout =>
    obtain ⟨_, stop⟩ := stop_returns aR aM cB hH kK cC s held
    exact ⟨_, .timeout rfl task stop⟩
  | FinishServer =>
    obtain ⟨_, half⟩ := half_close_returns aR aM cB hH kK cC held
    have after := half_close_retryQueues aR aM cB hH kK cC held half
    obtain ⟨_, finish⟩ := finish_closure_returns aR aM cB hH kK cC after
    exact ⟨_, .finishServer rfl task ((finish_server_iff ..).mpr ⟨_, half, finish⟩)⟩
  | ContinueNow =>
    obtain ⟨row, first⟩ := Http1Timeout.oldest_returns s
    cases row with
    | none => exact ⟨_, .continueNowNone rfl rfl task first⟩
    | some info =>
      obtain ⟨_, reply⟩ := Response.continue_returns aR aM cB hH kK cC held ops.date info
      exact ⟨_, .continueNow rfl info task first reply⟩
  | SendError =>
    obtain ⟨row, first⟩ := Http1Timeout.oldest_returns s
    cases row with
    | none => exact ⟨_, .sendErrorNone rfl rfl task first⟩
    | some info =>
      obtain ⟨_, reply⟩ := send_error_returns aR aM cB hH kK cC ops held first
      exact ⟨_, .sendError rfl info task first reply⟩

end Http1EngineReturns
