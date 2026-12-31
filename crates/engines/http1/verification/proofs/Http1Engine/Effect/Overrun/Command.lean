import Http1Engine.Effect.Overrun.Agrees
import Http1Engine.Effect.Overrun.Request
import Http1Engine.Effect.Overrun.Response

/-! # What a command puts out -/

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineRuns
open Http1EnginePorts (Agrees WriterSafe)
open Http1EngineReturns (RunInv)

set_option autoImplicit false

namespace Http1Timeout

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

local notation "Engine" => Http1 B H K C HEAD LINES PENDING USER WIRE

variable {s next : Http1 B H K C HEAD LINES PENDING USER WIRE}

private theorem encoded_frame {head response room cl out}
    (run : rules.Http1.encode_response aR aM cB hH kK cC s head response room cl = ok (out, next)) :
    next.config = s.config ∧ next.exchanges = s.exchanges ∧ next.oldest = s.oldest := by
  cases (encode_response_iff ..).mp run <;> grind only [cases EncodeResponseTail]

private theorem closing_fits
    {done} (run : rules.Http1.send_close_delimited_end aR aM cB hH kK cC s = ok (done, next)) :
    Fits s next 2 2 := by
  cases (send_close_delimited_end_iff ..).mp run <;>
    grind only [Fits, → half_fits, → finish_closure_fits]

private theorem step_fits {cmd done} (inv : RunInv s) (live : s.connection.live = true)
    (safe : WriterSafe s) (agrees : Agrees s)
    (run : CommandStepRun aR aM cB hH kK cC s next cmd done) : Fits s next 3 5 := by
  cases run
  case request call =>
    exact (request_fits aR aM cB hH kK cC (.of_run inv live) call).mono (by simp) (by simp)
  case response call =>
    refine (respond_fits aR aM cB hH kK cC ?_ call).mono (by simp) (by simp)
    intro row close bytes mid server old due encoded
    exact continue_ready inv live server old due
      (WriterSafe.encodeResponse aR aM cB hH kK cC rfl encoded (WriterSafe.watch (request := false) safe)).1
      (encoded_frame aR aM cB hH kK cC encoded)
      (encode_response_state aR aM cB hH kK cC encoded).2.2
  case content call =>
    exact (content_fits aR aM cB hH kK cC agrees call).mono (by simp) (by simp)
  case finishBody call | finishWith call =>
    exact (end_fits aR aM cB hH kK cC call).mono (by simp) (by simp)
  case finishCloseDelim call => exact (closing_fits aR aM cB hH kK cC call).mono (by simp) (by simp)
  case process call => cases (process_iff ..).mp call <;> grind only [Fits]
  case processed call => cases (processed_iff ..).mp call <;> grind only [Fits]
  case close call =>
    cases (application_close_iff ..).mp call with
    | refused => grind only [Fits]
    | closed _ _ stop eq =>
      cases eq
      exact (stop_fits aR aM cB hH kK cC stop).mono (by split <;> omega) (by split <;> omega)

theorem command_fits {cmd} (inv : RunInv s) (safe : WriterSafe s) (agrees : Agrees s)
    (run : rules.Http1.command aR aM cB hH kK cC s cmd = ok next) : Fits s next 4 5 := by
  cases (command_iff ..).mp run with
  | dead _ emit => grind only [Fits, → emit_fits]
  | accepted live call =>
    exact (step_fits aR aM cB hH kK cC inv live safe agrees call).mono (by simp) (by simp)
  | refused live _ _ call _ emit =>
    have := step_fits aR aM cB hH kK cC inv live safe agrees call
    grind only [Fits, → emit_fits]

end Http1Timeout
