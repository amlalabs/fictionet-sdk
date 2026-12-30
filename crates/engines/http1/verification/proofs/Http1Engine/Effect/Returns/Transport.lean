import Http1Engine.PublicReturns
import Http1Engine.Effect.Returns.Dead
import Http1Engine.Effect.Http1.TimeoutStop
import Http1Engine.Effect.Http1.RetryQueueClose

open Aeneas Aeneas.Std Result fictionet_engine_http1

set_option autoImplicit false

namespace Http1EngineReturns

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

variable (s : Http1 B H K C HEAD LINES PENDING USER WIRE)

open Http1EngineRuns Http1EnginePorts

variable {s}

theorem transport_returns (held : RetryQueues s) :
    ∃ next, rules.Http1.transport_failed aR aM cB hH kK cC s = ok next ∧
      next.connection.live = false := by
  obtain ⟨mid, abandon⟩ := Http1Timeout.abandon_returns aR aM cB hH kK cC held
  have before := abandon_response_retryQueues aR aM cB hH kK cC held abandon
  obtain ⟨_, items⟩ := before.2.holds
  obtain ⟨q, drained, empty⟩ := drain_wire_returns items items.1
  let cleared :=
    { mid with
      read := .Ended, wire := q, front := none, wire_octets := 0#usize,
      reading := { mid.reading with settled := true } }
  have valid : RetryQueues cleared := And.intro before.1 ⟨[], empty, Nat.le_refl 0, fun _ => rfl⟩
  obtain ⟨next, close⟩ := close_returns aR aM cB hH kK cC valid
  exact ⟨next, (transport_failed_iff _ _ _ _ _ _ _ _).mpr
    ⟨{ s2 := mid, hab := abandon, q, hloop := drained, hcl := close }⟩,
    (close_core aR aM cB hH kK cC _ _ close).not_live⟩

theorem settle_failed (held : RetryQueues s) (failed : s.below = .Failed) (did : Bool) :
    Returns (Http1.settle_loop aR aM cB hH kK cC s did) := by
  cases live : s.connection.live
  case false => exact settle_dead aR aM cB hH kK cC live did
  obtain ⟨room, space⟩ := wake_room aR aM cB hH kK cC s rules.RULE_EVENTS 0#usize
  cases room
  case false =>
    exact stopped aR aM cB hH kK cC ((advance_iff _ _ _ _ _ _ _ _ _).mpr
      (.transportNoRoom live failed space rfl rfl)) did
  obtain ⟨_, ran, dead⟩ := transport_returns aR aM cB hH kK cC held
  exact (advanced aR aM cB hH kK cC ((advance_iff _ _ _ _ _ _ _ _ _).mpr
    (.transportFailed live failed space ran rfl)) did).mpr (settle_dead aR aM cB hH kK cC dead true)

end Http1EngineReturns
