import Http1Engine.PublicReturns
import Http1Engine.Effect.Returns.Offered
import Http1Engine.Effect.Returns.ClientFinal
import Http1Engine.Effect.Returns.ClientInterim
import Http1Engine.Effect.Http1.TimeoutDeadline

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

theorem response_head_returns (ops : Supplied aR aM cB hH kK cC)
    (held : RetryQueues s) (client : s.server = false) (space : s.parked.val < Usize.max) :
    Returns (rules.Http1.response_head aR aM cB hH kK cC s) := by
  obtain ⟨row, first⟩ := Http1Timeout.oldest_returns s
  cases row with
  | none => exact ⟨_, (response_head_iff aR aM cB hH kK cC _ _).mpr (.idle first rfl)⟩
  | some info =>
    let head := s.decoder.response
    have modern := at_least_11_spec head.version
    obtain ⟨upgrade, tunnel⟩ := switch_returns aR aM cB hH kK cC held space first
    by_cases sw : head.status = 101#u16
    · obtain ⟨sel, checked⟩ := selects_offered_returns aR aM cB hH kK cC s ops
      cases good : info.upgrade && head.connection_upgrade && head.upgrade && sel with
      | true =>
        obtain ⟨_, run⟩ := upgrade
        exact ⟨_, (response_head_iff aR aM cB hH kK cC _ _).mpr
          (.upgrade info _ sel first modern sw checked good run)⟩
      | false =>
        obtain ⟨_, run⟩ := invalid_returns aR aM cB hH kK cC held
        exact ⟨_, (response_head_iff aR aM cB hH kK cC _ _).mpr
          (.invalidUpgrade info _ sel first modern sw checked good run)⟩
    let faulty := head.transfer_encoding && decide (head.version.minor = 0#u8)
    let version := (Http1Bridge.Head.specVersion head.version).atLeast11
    by_cases interim : 100 ≤ head.status.val ∧ head.status.val ≤ 199
    · obtain ⟨_, run⟩ := interim_returns aR aM cB hH kK cC held space head.status version
        head.connection_close faulty head.after
      exact ⟨_, (response_head_iff aR aM cB hH kK cC _ _).mpr
        (.interim info _ first modern sw interim run)⟩
    by_cases tun : head.kind = .Tunnel
    · obtain ⟨_, run⟩ := tunnel head.status
      exact ⟨_, (response_head_iff aR aM cB hH kK cC _ _).mpr
        (.tunnel info _ first modern sw interim tun run)⟩
    obtain ⟨_, run⟩ := final_returns aR aM cB hH kK cC held client space first head.status head.kind
      version (afterIsClose head.after || head.connection_close || faulty) head.connection_close
    exact ⟨_, (response_head_iff aR aM cB hH kK cC _ _).mpr
      (.final info _ first modern sw interim tun run)⟩

theorem client_rejected_returns (held : RetryQueues s) (framing) :
    Returns (rules.Http1.client_rejected aR aM cB hH kK cC s framing) := by
  have error : Returns (rules.response_error framing) := by
    unfold rules.response_error
    split
    · exact ⟨_, rfl⟩
    · split <;> exact ⟨_, rfl⟩
  unfold rules.Http1.client_rejected
  simp only [connection.Rules.impl.pending, rules_first_eq, bind_ok]
  obtain ⟨err, read⟩ := error
  split
  · rw [read, bind_ok]
    obtain ⟨mid, run⟩ := emit_returns aR aM cB hH kK cC held (.Error s.rules.first err) rfl rfl
    rw [run, bind_ok]
    exact close_returns aR aM cB hH kK cC (emit_retryQueues aR aM cB hH kK cC held run)
  · rw [bind_ok]
    exact close_returns aR aM cB hH kK cC held

end Http1EngineReturns
