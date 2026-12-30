import Http1Engine.Effect.Timeout.Reserve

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

theorem finish_cost {w} (call : rules.Http1.finish_sending aR aM cB hH kK cC s w = ok next) :
    Cost s next 0 1 := by
  cases (finish_sending_iff ..).mp call <;>
    grind only [Cost, → half_cost, → finish_live, → handed, active_eq, ok.injEq]

private theorem data_cost {bytes length before}
    (h : SendDataSent aR aM cB hH kK cC s next bytes length before) : Cost s next 0 3 := by
  have pre : Cost s h.s1 0 1 := by
    have first := h.hs1
    split at first
    · obtain ⟨_, _, send⟩ := bind_eq_ok.mp first
      grind only [Cost, → send_cost]
    · grind only [Cost, ok.injEq]
  have body := send_cost aR aM cB hH kK cC h.hs2
  have active := h.hact
  have suffix := h.hs3
  unfold sendDataSuffix at suffix
  split at suffix
  · split at suffix
    · obtain ⟨_, _, send⟩ := bind_eq_ok.mp suffix
      grind only [Cost, → send_cost, active_eq, ok.injEq]
    · grind only [Cost, active_eq, ok.injEq]
  · grind only [Cost, active_eq, ok.injEq]

theorem content_cost {bytes done}
    (call : rules.Http1.send_data aR aM cB hH kK cC s bytes = ok (done,next)) :
    Cost s next 0 4 := by
  cases (send_data_iff ..).mp call
  case noneSent h _ | someKeep h _ | someFinish h _ _ _ _ _ =>
    have written := data_cost aR aM cB hH kK cC h
    grind only [Cost, → finish_cost]
  all_goals grind only [Cost]

theorem end_cost {trailers done}
    (call : rules.Http1.send_end aR aM cB hH kK cC s trailers = ok (done,next)) :
    Cost s next 0 2 := by
  cases (send_end_iff ..).mp call
  case run tail =>
    cases tail <;> grind only [Cost, → send_cost, → finish_cost]
  all_goals grind only [Cost]

private theorem request_encoded {head line room kind wait ctx out}
    (run : rules.Http1.encode_request aR aM cB hH kK cC s head line room kind wait ctx = ok (out,next)) :
    Cost s next 0 0 := by
  cases (encode_request_iff ..).mp run <;> grind only [Cost]

private theorem body_cost {number kind wait expects}
    (run : rules.Http1.start_request_body aR aM cB hH kK cC s number kind wait expects = ok next) :
    Cost s next 0 0 := by
  cases (start_request_body_iff ..).mp run <;> grind only [Cost]

theorem request_cost {head line room kind wait ctx done}
    (run : rules.Http1.client_request aR aM cB hH kK cC s head line room kind wait ctx =
      ok (done,next)) : Cost s next 0 1 := by
  cases (client_request_iff ..).mp run
  case sent =>
    rename_i active start send eq
    split at start <;> grind only [Cost, active_eq, ok.injEq, → request_encoded, → inserted_frame,
      cases Fixed, → body_cost, → send_cost]
  all_goals grind only [Cost, → request_encoded, → inserted_frame, cases Fixed]

end Http1Timeout
