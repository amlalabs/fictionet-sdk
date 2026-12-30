import Http1Engine.Effect.Timeout.Writes
import Http1Engine.Effect.Timeout.Automatic
import Http1Engine.Effect.Http1.TimeoutRequest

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

theorem request_mark {head line room kind wait ctx done} (free : s.wire.len.val + 6 ≤ WIRE.val)
    (run : rules.Http1.client_request aR aM cB hH kK cC s head line room kind wait ctx =
      ok (done,next)) : HeadMark s next := by
  cases (client_request_iff ..).mp run
  case sent =>
    rename_i active start send eq
    split at start <;> grind only [HeadMark, CommandMark, occupied, active_eq, ok.injEq,
      NoOutput, Unchanged, → encoded, → inserted, → begin_wait, cases BodyStarted, → wrote]
  all_goals grind only [HeadMark, CommandMark, occupied, NoOutput, Unchanged, → encoded, → inserted]

private theorem response_frame {head response room cl out}
    (run : rules.Http1.encode_response aR aM cB hH kK cC s head response room cl = ok (out,next)) :
    Fixed s next := by
  cases (encode_response_iff ..).mp run <;> constructor <;> grind only [cases EncodeResponseTail]

private theorem opening {number cl kind ca bytes}
    (run : rules.Http1.start_response aR aM cB hH kK cC s number cl kind ca bytes = ok next) :
    s.wire.len.val + 2 ≤ WIRE.val → next.connection.live = true →
      occupied s < occupied next ∧ next.last_activity = s.now := by
  cases (start_response_iff ..).mp run
  case body => cases cl <;> grind only [occupied, → wrote, active_eq, ok.injEq]
  all_goals grind only [occupied, → wrote, → half_more, active_eq, ok.injEq]

private theorem final_command {row facts head response room drain done}
    (run : rules.Http1.server_final aR aM cB hH kK cC s row facts head response room drain = ok (done,next)) :
    s.wire.len.val + 6 ≤ WIRE.val → CommandMark s next := by
  cases (server_final_iff ..).mp run <;>
    grind only [CommandMark, occupied, → response_frame, cases Fixed, → resume, → drop_frame, → opening]

private theorem preliminary {row}
    (run : rules.Http1.continue_now aR aM cB hH kK cC s row = ok next) :
    s.wire.len.val < WIRE.val → occupied s ≤ occupied next ∧ next.now = s.now ∧
      next.wire.len.val ≤ s.wire.len.val + 1 := by
  cases (continue_now_iff ..).mp run <;> grind only [occupied, active_eq, ok.injEq, → wrote]

private theorem interim_command {row facts head response room done}
    (run : rules.Http1.server_interim aR aM cB hH kK cC s row facts head response room = ok (done,next)) :
    s.wire.len.val + 6 ≤ WIRE.val → CommandMark s next := by
  cases (server_interim_iff ..).mp run
  case sentClose pre _ _ _ _ _ _ _ | sentKeep pre _ _ _ _ _ =>
    split at pre <;> grind (splits := 13) only [CommandMark, occupied, → response_frame, cases Fixed, → preliminary,
      → wrote, → half_more, active_eq, ok.injEq]
  all_goals grind only [CommandMark, occupied, → response_frame, cases Fixed]

private theorem upgrade_command {facts head response room done}
    (run : rules.Http1.server_upgrade aR aM cB hH kK cC s facts head response room = ok (done,next)) :
    CommandMark s next := by
  cases (server_upgrade_iff ..).mp run <;> grind only [CommandMark, occupied, → response_frame, cases Fixed, → handed]

private theorem tunnel_command {head response room done}
    (run : rules.Http1.server_tunnel aR aM cB hH kK cC s head response room = ok (done,next)) :
    CommandMark s next := by
  cases (server_tunnel_iff ..).mp run <;> grind only [CommandMark, occupied, → response_frame, cases Fixed, → handed]

theorem response_mark {head response room drain done} (free : s.wire.len.val + 6 ≤ WIRE.val)
    (run : rules.Http1.respond aR aM cB hH kK cC s head response room drain = ok (done,next)) :
    HeadMark s next := by
  cases (respond_iff ..).mp run <;>
    grind only [HeadMark, CommandMark, → interim_command, → final_command, → upgrade_command, → tunnel_command]

end Http1Timeout
