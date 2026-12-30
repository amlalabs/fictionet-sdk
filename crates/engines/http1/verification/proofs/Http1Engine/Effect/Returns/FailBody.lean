import Http1Engine.PublicReturns
import Http1Engine.Effect.Returns.ReceiveData

open Aeneas Aeneas.Std Result fictionet_engine_http1

set_option autoImplicit false

namespace Http1EngineReturns

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

variable (s : Http1 B H K C HEAD LINES PENDING USER WIRE)

open Http1EngineRuns
open Http1EngineLengthBody (ok_eq_ok bind_eq_ok uadd_ok usub_ok usize_saturating_sub_val)
local notation "Engine" => Http1 B H K C HEAD LINES PENDING USER WIRE

variable {s} {next : Http1 B H K C HEAD LINES PENDING USER WIRE}
open Http1EnginePorts Http1EngineRules

private theorem failed_returns {r : connection.Rules PENDING}
    (fit : PendingFits r) (space : r.errors.val < Usize.max) (n : U64)
    (reason : fictionet_engine_http1.Error) (status : U16) :
    Returns (r.content_failed n reason status) := by
  have start : PendingFits { r with stop_requests := true } := fit
  obtain ⟨i, row⟩ := start.row n
  by_cases out : i ≥ PENDING
  · exact ⟨_, (content_failed_iff ..).mpr (.missed i row out rfl)⟩
  have valid : i.val < r.rows.val.length := by rw [rows_length]; scalar_tac
  have get := List.getElem?_eq_getElem valid
  by_cases none : r.rows.val[i.val].error = none
  · obtain ⟨total, inc, _⟩ := Http1Bridge.usize_add_ok r.errors 1#usize (by scalar_tac)
    exact ⟨_, (content_failed_iff ..).mpr (.setError i row out _ get none total inc rfl)⟩
  exact ⟨_, (content_failed_iff ..).mpr (.hadError i row out _ get none rfl)⟩

theorem fail_body_returns (held : RetryQueues s)
    (server : s.server = true → PendingFits s.rules ∧ s.rules.errors.val < Usize.max)
    (rd : Receiving) (reason : fictionet_engine_http1.Error) (status : U16) :
    Returns (rules.Http1.fail_body aR aM cB hH kK cC s rd reason status) := by
  cases side : s.server
  case true =>
    obtain ⟨fit, space⟩ := server side
    obtain ⟨r, fail⟩ := failed_returns fit space rd.number reason status
    have queue : RetryQueues { s with read := .Discard, rules := r } := held
    obtain ⟨_, emit⟩ := emit_returns aR aM cB hH kK cC queue (.Error rd.number reason) rfl rfl
    exact ⟨_, (fail_body_iff ..).mpr (.server side r fail emit)⟩
  obtain ⟨mid, first⟩ := emit_returns aR aM cB hH kK cC held (.Error rd.number reason) rfl rfl
  have queue := emit_retryQueues aR aM cB hH kK cC held first
  by_cases missing : reason = .Incomplete
  · subst reason
    obtain ⟨_, close⟩ := close_returns aR aM cB hH kK cC queue
    exact ⟨_, (fail_body_iff ..).mpr (.clientIncomplete side rfl mid first close)⟩
  obtain ⟨last, second⟩ := emit_returns aR aM cB hH kK cC queue (.Error rd.number .Incomplete) rfl rfl
  obtain ⟨_, close⟩ := close_returns aR aM cB hH kK cC (emit_retryQueues aR aM cB hH kK cC queue second)
  exact ⟨_, (fail_body_iff ..).mpr (.clientOther side missing mid last first second close)⟩

end Http1EngineReturns
