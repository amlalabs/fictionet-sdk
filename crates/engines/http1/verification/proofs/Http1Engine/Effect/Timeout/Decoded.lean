import Http1Engine.Effect.Timeout.Request
import Http1Engine.Effect.Timeout.Response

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

theorem failed_tail {mid : Http1 B H K C HEAD LINES PENDING USER WIRE} {rd reason status} (first : Receipt s mid)
    (run : rules.Http1.fail_body aR aM cB hH kK cC mid rd reason status = ok next) :
    Receipt s next := by
  cases (fail_body_iff ..).mp run
  case server =>
    rename_i emit
    have f := emit_frame aR aM cB hH kK cC emit
    have post := (emit_core aR aM cB hH kK cC _ _ _ emit).2
    rcases post with ⟨_, sent⟩ | ⟨_, sent⟩ <;>
      exact first.after f.write (by rw [f.connection]; exact id) (by rw [f.read]; simp [Delivers])
        f.stamp f.front f.wire sent (by simp [Message])
  all_goals
    rename_i call
    have stop := closed aR aM cB hH kK cC call
    exact .close stop.1 stop.2

theorem decoded_receipt {ev base} (clean : Delivers s.read) (free : s.user.len.val + 6 ≤ USER.val)
    (run : rules.Http1.decoded aR aM cB hH kK cC s ev base = ok next) : Receipt s next := by
  cases (decoded_iff ..).mp run
  case reqHead _ call =>
    have := request_receipt aR aM cB hH kK cC (by exact clean) (by exact free) call
    exact this
  case rejHead _ _ call => exact (rejected_receipt aR aM cB hH kK cC (by exact free) call).1
  case respHead _ call =>
    have := response_receipt aR aM cB hH kK cC (by exact clean) (by exact free) call
    exact this
  case rejResp _ _ call => exact rejected_response aR aM cB hH kK cC call
  case contentBody =>
    rename_i read _ _ _ _ _ _ _ _ call
    have := data_receipt aR aM cB hH kK cC (by rfl) (by dsimp only; rw [← read]; exact clean) (by exact free) call
    exact this
  case endBody _ _ read call =>
    have := end_receipt aR aM cB hH kK cC (by exact read) (by exact clean) (by exact free) call
    exact this
  case brokenBody =>
    rename_i call
    obtain ⟨post⟩ := (body_failure_iff ..).mp call
    exact failed_tail aR aM cB hH kK cC (.id clean) post.fail_body
  all_goals subst next; exact .same rfl clean rfl rfl rfl rfl

theorem gave_up_receipt (clean : Delivers s.read)
    (run : rules.Http1.gave_up aR aM cB hH kK cC s = ok next) : Receipt s next := by
  cases (gave_up_iff ..).mp run
  case clientHead => rename_i call; exact rejected_response aR aM cB hH kK cC call
  case clientBody => rename_i call; exact failed_tail aR aM cB hH kK cC (.id clean) call
  all_goals subst next; exact .same rfl clean rfl rfl rfl rfl

end Http1Timeout
