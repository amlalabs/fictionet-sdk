import Http1Engine.Effect.Overrun.Close
import Http1Engine.Effect.Overrun.Continue

/-! # What a response puts out -/

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineRuns
open Http1EngineLengthBody (bind_eq_ok)

set_option autoImplicit false

namespace Http1Timeout

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

local notation "Engine" => Http1 B H K C HEAD LINES PENDING USER WIRE

variable {s next : Http1 B H K C HEAD LINES PENDING USER WIRE}

private theorem encoded_fits {head response room cl out}
    (run : rules.Http1.encode_response aR aM cB hH kK cC s head response room cl = ok (out, next)) :
    Fits s next 0 0 := by
  cases (encode_response_iff ..).mp run <;> grind only [Fits, cases EncodeResponseTail]

theorem resume_fits {connect}
    (run : rules.Http1.resume_after_connect aR aM cB hH kK cC s connect = ok next) :
    Fits s next 0 0 := by
  rw [resume_after_connect_eq, ok.injEq] at run
  split at run <;> grind only [Fits]

theorem start_fits {number cl kind ca bytes}
    (run : rules.Http1.start_response aR aM cB hH kK cC s number cl kind ca bytes = ok next) :
    Fits s next 2 3 := by
  cases (start_response_iff ..).mp run
  case body => cases cl <;> grind only [Fits, → send_fits, active_eq, ok.injEq]
  all_goals grind only [Fits, → send_fits, → half_fits, → finish_closure_fits, active_eq, ok.injEq]

private theorem final_fits {row facts head response room drain done}
    (run : rules.Http1.server_final aR aM cB hH kK cC s row facts head response room drain =
      ok (done, next)) : Fits s next 2 3 := by
  cases (server_final_iff ..).mp run <;>
    grind only [Fits, → encoded_fits, → resume_fits, → drop_fits, → start_fits]

private theorem interim_fits {row facts head response room done}
    (ready : ∀ bytes mid, rules.Http1.encode_response aR aM cB hH kK cC s head
      { response with kind := .None } room facts.connection.close = ok (some bytes, mid) →
        row.expect.continue_due = true → ContinueReady mid)
    (run : rules.Http1.server_interim aR aM cB hH kK cC s row facts head response room =
      ok (done, next)) : Fits s next 2 4 := by
  cases (server_interim_iff ..).mp run
  case sentClose first _ _ _ _ _ _ _ | sentKeep first _ _ _ _ _ =>
    split at first <;> grind only [Fits, → encoded_fits, → continue_fits, → send_fits, → half_fits,
      → finish_closure_fits, active_eq, ok.injEq]
  all_goals grind only [Fits, → encoded_fits]

private theorem upgrade_fits {facts head response room done}
    (run : rules.Http1.server_upgrade aR aM cB hH kK cC s facts head response room =
      ok (done, next)) : Fits s next 2 1 := by
  cases (server_upgrade_iff ..).mp run <;>
    grind only [Fits, → encoded_fits, → drop_fits, → send_fits, → hand_over_fits]

private theorem tunnel_fits {head response room done}
    (run : rules.Http1.server_tunnel aR aM cB hH kK cC s head response room = ok (done, next)) :
    Fits s next 2 1 := by
  cases (server_tunnel_iff ..).mp run <;>
    grind only [Fits, → encoded_fits, → drop_fits, → send_fits, → hand_over_fits]

theorem respond_fits {head response room drain done}
    (ready : ∀ row close bytes mid, s.server = true →
      connection.Rules.oldest s.rules = ok (some row) → row.expect.continue_due = true →
      rules.Http1.encode_response aR aM cB hH kK cC s head { response with kind := .None } room
        close = ok (some bytes, mid) → ContinueReady mid)
    (run : rules.Http1.respond aR aM cB hH kK cC s head response room drain = ok (done, next)) :
    Fits s next 2 4 := by
  cases (respond_iff ..).mp run
  case interim server _ row facts old _ _ _ call =>
    exact interim_fits aR aM cB hH kK cC
      (fun bytes mid encoded due => ready row _ bytes mid server old due encoded) call
  all_goals grind only [Fits, → upgrade_fits, → tunnel_fits, → final_fits]

end Http1Timeout
