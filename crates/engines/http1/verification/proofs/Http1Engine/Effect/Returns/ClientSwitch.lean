import Http1Engine.PublicReturns
import Http1Engine.Effect.Http1.RetryQueueClientRead
import Http1Engine.Effect.Http1.RetryResponseProgress
import Http1Engine.Effect.Rules.Switched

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

theorem after_drop (held : RetryQueues s) (space : s.parked.val < Usize.max)
    (run : rules.Http1.drop_oldest aR aM cB hH kK cC s = ok next) :
    RetryQueues next ∧ next.parked.val < Usize.max ∧ next.server = s.server := by
  cases (drop_oldest_iff aR aM cB hH kK cC _ _).mp run <;> subst next <;> exact ⟨held, space, rfl⟩

theorem switch_returns (held : RetryQueues s) (space : s.parked.val < Usize.max)
    {info} (first : connection.Rules.oldest s.rules = ok (some info)) :
    Returns (rules.Http1.client_upgrade aR aM cB hH kK cC s) ∧
      ∀ status, Returns (rules.Http1.client_tunnel aR aM cB hH kK cC s status) := by
  obtain ⟨r, removed⟩ := Response.remove first
  have switch := rules_switched_iff.mpr ⟨_, removed, rfl⟩
  let base := { s with rules := { r with stop_requests := true, stop_processing := true } }
  obtain ⟨mid, drop⟩ := Response.drop aR aM cB hH kK cC base
  obtain ⟨safe, room, _⟩ := after_drop aR aM cB hH kK cC (s := base) held space drop
  have num := rules_first_eq s.rules
  constructor
  · let hand := Handoff.mk s.rules.first false
    obtain ⟨sent, emit⟩ := emit_sized_returns aR aM cB hH kK cC safe
      (.Interim s.rules.first 101#u16 101#u16) (n := 0#usize) rfl (by scalar_tac) (fun _ => room)
    by_cases ready : sent.write = .Ready
    · have kept := emit_retryQueues aR aM cB hH kK cC safe emit
      obtain ⟨_, pass⟩ := hand_over_returns aR aM cB hH kK cC (s := { sent with read := .Paused }) kept hand
      exact ⟨_, (client_upgrade_iff aR aM cB hH kK cC _ _).mpr
        (.handOver _ _ mid sent num switch drop emit ready hand rfl rfl pass)⟩
    exact ⟨_, (client_upgrade_iff aR aM cB hH kK cC _ _).mpr
      (.pending _ _ mid sent num switch drop emit ready hand rfl rfl rfl)⟩
  · intro status
    let hand := Handoff.mk s.rules.first true
    have paused : RetryQueues { mid with read := .Paused } := safe
    obtain ⟨sent, emit⟩ := emit_sized_returns aR aM cB hH kK cC paused
      (.ResponseHead s.rules.first status status) (n := 0#usize) rfl (by scalar_tac) (fun _ => room)
    obtain ⟨_, pass⟩ := hand_over_returns aR aM cB hH kK cC
      (emit_retryQueues aR aM cB hH kK cC paused emit) hand
    exact ⟨_, (client_tunnel_iff aR aM cB hH kK cC _ _ _).mpr
      ⟨{ num := _, r := _, s1 := mid, s2 := sent, hnum := num, hsw := switch, hdrop := drop,
         hemit := emit, hand := hand, hhand_num := rfl, hhand_tun := rfl, hho := pass }⟩⟩

theorem invalid_returns (held : RetryQueues s) :
    Returns (rules.Http1.client_invalid_upgrade aR aM cB hH kK cC s) := by
  obtain ⟨mid, emit⟩ := emit_returns aR aM cB hH kK cC held (.Error s.rules.first .InvalidSwitch) rfl rfl
  obtain ⟨_, close⟩ := close_returns aR aM cB hH kK cC (emit_retryQueues aR aM cB hH kK cC held emit)
  exact ⟨_, (client_invalid_upgrade_iff aR aM cB hH kK cC _ _).mpr
    ⟨{ num := _, s1 := mid, hnum := rules_first_eq _, he1 := emit, hcl := close }⟩⟩

end Http1EngineReturns
