import Http1Engine.Effect.Timeout.CommandCost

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

private theorem response_encoded {head response room cl out}
    (run : rules.Http1.encode_response aR aM cB hH kK cC s head response room cl = ok (out,next)) :
    Cost s next 0 0 := by
  cases (encode_response_iff ..).mp run <;> grind only [Cost, cases EncodeResponseTail]

theorem resume_cost {connect}
    (run : rules.Http1.resume_after_connect aR aM cB hH kK cC s connect = ok next) :
    Cost s next 0 0 := by
  rw [resume_after_connect_eq, ok.injEq] at run
  split at run <;> grind only [Cost]

theorem opening_cost {number cl kind ca bytes}
    (run : rules.Http1.start_response aR aM cB hH kK cC s number cl kind ca bytes = ok next) :
    Cost s next 0 2 := by
  cases (start_response_iff ..).mp run
  case body => cases cl <;> grind only [Cost, → send_cost, active_eq, ok.injEq]
  all_goals grind only [Cost, → send_cost, → half_cost, → finish_live, active_eq, ok.injEq]

private theorem final_cost {row facts head response room drain done}
    (run : rules.Http1.server_final aR aM cB hH kK cC s row facts head response room drain = ok (done,next)) :
    Cost s next 0 2 := by
  cases (server_final_iff ..).mp run <;>
    grind only [Cost, → response_encoded, cases Fixed, → resume_cost, → drop_frame, → opening_cost]

theorem continue_cost {row}
    (run : rules.Http1.continue_now aR aM cB hH kK cC s row = ok next) :
    Cost s next 0 1 := by
  cases (continue_now_iff ..).mp run <;> grind only [Cost, active_eq, ok.injEq, → send_cost]

private theorem interim_cost {row facts head response room done}
    (run : rules.Http1.server_interim aR aM cB hH kK cC s row facts head response room = ok (done,next)) :
    Cost s next 0 3 := by
  cases (server_interim_iff ..).mp run
  case sentClose pre _ _ _ _ _ _ _ | sentKeep pre _ _ _ _ _ =>
    split at pre <;> grind only [Cost, → response_encoded, → continue_cost,
      → send_cost, → half_cost, → finish_live, active_eq, ok.injEq]
  all_goals grind only [Cost, → response_encoded]

private theorem upgrade_cost {facts head response room done}
    (run : rules.Http1.server_upgrade aR aM cB hH kK cC s facts head response room = ok (done,next)) :
    Cost s next 0 0 := by
  cases (server_upgrade_iff ..).mp run <;> grind only [Cost, → response_encoded, → handed]

private theorem tunnel_cost {head response room done}
    (run : rules.Http1.server_tunnel aR aM cB hH kK cC s head response room = ok (done,next)) :
    Cost s next 0 0 := by
  cases (server_tunnel_iff ..).mp run <;> grind only [Cost, → response_encoded, → handed]

theorem response_cost {head response room drain done}
    (run : rules.Http1.respond aR aM cB hH kK cC s head response room drain = ok (done,next)) :
    Cost s next 0 3 := by
  cases (respond_iff ..).mp run <;>
    grind only [Cost, → interim_cost, → final_cost, → upgrade_cost, → tunnel_cost]

end Http1Timeout
