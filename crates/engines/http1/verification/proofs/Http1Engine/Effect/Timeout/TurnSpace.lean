import Http1Engine.Effect.Timeout.DutySpace
import Http1Engine.Effect.Timeout.TimerSpace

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

private theorem drive_safe (safe : Safe s) (up : s.connection.live = true)
    (run : rules.Http1.drive aR aM cB hH kK cC s = ok (true,next)) : Safe next := by
  cases (drive_iff ..).mp run
  case none => contradiction
  case sendErrorNone | continueNowNone => subst next; exact safe
  case tick _ own call => exact tick_safe aR aM cB hH kK cC safe up own call
  case timeout _ _ call => exact stop_safe aR aM cB hH kK cC safe up call
  case sendError _ _ own _ call =>
    have room := duty aR aM cB hH kK cC own (by simp) (by simp)
    exact error_safe aR aM cB hH kK cC room.1 safe call
  case continueNow _ _ own _ call =>
    have room := duty aR aM cB hH kK cC own (by simp) (by simp)
    exact continue_safe aR aM cB hH kK cC room.1 room.2 call
  case finishServer _ own call =>
    have room := duty aR aM cB hH kK cC own (by simp) (by simp)
    exact finished_safe aR aM cB hH kK cC room.1 call

theorem advance_safe {b} (safe : Safe s)
    (run : rules.Http1.advance aR aM cB hH kK cC s = ok (b,next)) : Safe next := by
  cases (advance_iff ..).mp run
  case transportFailed =>
    rename_i call _
    obtain ⟨h⟩ := (transport_failed_iff ..).mp call
    simp [Safe, (closed aR aM cB hH kK cC h.hcl).1]
  case transportNoRoom | deadHanded => subst next; exact safe
  case drove up _ call _ => exact drive_safe aR aM cB hH kK cC safe up call
  case received =>
    rename_i mid drive read
    have same : mid = s := by cases (drive_iff ..).mp drive <;> grind only
    subst mid
    exact receive_safe aR aM cB hH kK cC safe read
  case deadRelease => rename_i call; exact release_safe aR aM cB hH kK cC safe call

theorem turn_safe {b} (turn : Turn driver Checked s b next) (safe : Safe s) : Safe next := by
  induction turn with
  | done stop _ => exact advance_safe aR aM cB hH kK cC safe stop
  | more move _ _ ih => exact ih (advance_safe aR aM cB hH kK cC safe move)

theorem input_safe {cfg opened turns t ev} (run : Run driver cfg opened turns s)
    (call : Http1.take_below aR aM cB hH kK cC s t ev = ok (.Ok (), next)) (safe : Safe s) :
    Safe next := by
  cases checked_input aR aM cB hH kK cC run call
  rename_i feed turn
  apply turn_safe aR aM cB hH kK cC turn
  cases (http1_take_below_iff ..).mp feed <;> subst_vars <;> exact safe

end Http1Timeout
