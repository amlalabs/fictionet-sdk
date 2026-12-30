import Http1Engine.PublicReturns
import Http1Engine.Effect.Returns.EndOfStream
import Http1Engine.Effect.Returns.ResponseHead
import Http1Engine.Effect.Http1.GaveUp
import Http1Engine.Effect.Rules.ErrorStatus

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

theorem broken_returns (held : RetryQueues s) (room : BodyRoom s)
    (err : fictionet_proto_http1.http1.head.RequestError) (base : Usize) :
    Returns (rules.Http1.decoded aR aM cB hH kK cC s (.BrokenBody err) base) := by
  by_cases body : ∃ rd, s.read = .Body rd
  · obtain ⟨rd, mode⟩ := body
    have why : Returns (if s.server then rules.error_for err else ok Error.BrokenChunked) := by
      split
      · exact error_for_returns err
      · exact ⟨_, rfl⟩
    obtain ⟨reason, reasonEq⟩ := why
    have status := error_status_eq reason
    obtain ⟨last, run⟩ := fail_body_returns aR aM cB hH kK cC held (room rd mode) rd reason
      (errorStatusVal reason)
    refine ⟨last, (decoded_iff ..).mpr (.brokenBody err rfl rd mode ?_)⟩
    exact (body_failure_iff ..).mpr ⟨{
      reason := reason, status := _, reason_eq := reasonEq, status_eq := status, fail_body := run }⟩
  exact ⟨_, (decoded_iff ..).mpr (.brokenOther err rfl (not_exists.mp body) rfl)⟩

theorem gave_up_returns (held : RetryQueues s) :
    Returns (rules.Http1.gave_up aR aM cB hH kK cC s) := by
  simp only [Returns, gave_up_iff]
  cases side : s.server
  case true => exact ⟨_, .serverNoop side rfl⟩
  cases mode : s.read with
  | Head =>
    obtain ⟨_, run⟩ := client_rejected_returns aR aM cB hH kK cC held none
    exact ⟨_, .clientHead side mode run⟩
  | Body rd =>
    obtain ⟨_, run⟩ := fail_body_returns aR aM cB hH kK cC held (by simp [side]) rd .Incomplete 400#u16
    exact ⟨_, .clientBody side rd mode run⟩
  | Ended => exact ⟨_, .clientOther side (.ended mode) rfl⟩
  | Paused => exact ⟨_, .clientOther side (.paused mode) rfl⟩
  | Discard => exact ⟨_, .clientOther side (.discard mode) rfl⟩

end Http1EngineReturns
