import Http1Engine.Top.RetryChecks
import Http1Engine.Top.RetryValidation

open Aeneas Aeneas.Std Result fictionet_engine_http1

set_option autoImplicit false

namespace Http1EnginePorts

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

/-- Replacing the buffer preserves the head passed to the encoder. -/
theorem required_checks {cmd : Command B H} {old replace buffer}
    {timed : Http1 B H K C HEAD LINES PENDING USER WIRE}
    (eq : commandBuffer cmd = some (old, replace))
    (refs : ∀ b, ∃ bytes, aR.as_ref b = ok bytes)
    (writable : ∃ view, aM.as_mut buffer = ok view) (calls : RetryCalls hH kK)
    (clock : ∀ c t, ∃ date, cC.date c t = ok date)
    (active : ActiveRetryHead hH timed (replace buffer)) :
    RequiredChecks aR aM cB hH kK cC timed (replace buffer) := by
  cases cmd <;> cases eq
  case Request =>
    exact request_validation aR aM cB hH kK cC refs writable calls
  case Response =>
    intro info facts oldest found
    exact Response.checks aR aM cB hH kK cC refs writable calls clock oldest found
  case FinishWith => cases active

theorem retry_validation :
    RetryValidation (HEAD := HEAD) (LINES := LINES) (PENDING := PENDING)
      (USER := USER) (WIRE := WIRE) aR aM cB hH kK cC := by
  intro s next now cmd returned needed old replace reached refused eq
    returns buffer bytes readable enough refs writable clones heads clock knows timed time live active
  have calls := RetryCalls.of_callbacks hH kK heads knows
  exact required_checks aR aM cB hH kK cC eq refs writable calls clock active

/-- On every public history, retrying with enough space returns an
answer other than Room when the caller's operations return. -/
theorem intake_room_retry_returns :
    IntakeRoomRetryReturns (HEAD := HEAD) (LINES := LINES) (PENDING := PENDING)
      (USER := USER) (WIRE := WIRE) aR aM cB hH kK cC (Http1.take_above aR aM cB hH kK cC) :=
  (intake_room_retry_iff_validation aR aM cB hH kK cC).mpr (retry_validation aR aM cB hH kK cC)

end Http1EnginePorts
