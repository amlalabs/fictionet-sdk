import Http1Engine.PublicReturns
import Http1Engine.Effect.Returns.ClientStop
import Http1Engine.Effect.Rules.First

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

private theorem proceed_returns (held : RetryQueues s) (space : s.parked.val < Usize.max)
    (status : U16) (num : U64) :
    ∃ next, clientInterimProceed aR aM cB hH kK cC s status num = ok next ∧
      RetryQueues next ∧ next.parked.val < Usize.max := by
  unfold clientInterimProceed
  split
  · split
    · exact ⟨_, rfl, held, space⟩
    · rename_i w _
      split
      · have safe : RetryQueues { s with write := .Body { w with waiting := none } } := held
        obtain ⟨mid, run⟩ := emit_returns aR aM cB hH kK cC safe (.BodyMayProceed num) rfl rfl
        refine ⟨mid, run, emit_retryQueues aR aM cB hH kK cC safe run, ?_⟩
        rw [emit_free aR aM cB hH kK cC (ev := .BodyMayProceed num) rfl run]
        exact space
      · exact ⟨_, rfl, held, space⟩
    · exact ⟨_, rfl, held, space⟩
  · exact ⟨_, rfl, held, space⟩

theorem interim_returns (held : RetryQueues s) (space : s.parked.val < Usize.max)
    (status : U16) (modern close faulty : Bool) (after : fictionet_proto_http1.http1.head.After) :
    Returns (rules.Http1.client_interim aR aM cB hH kK cC s status modern close faulty after) := by
  let num := s.rules.first
  obtain ⟨mid, proceed, safe, room⟩ := proceed_returns aR aM cB hH kK cC held space status num
  let active := { mid with last_activity := mid.now }
  have act := active_eq aR aM cB hH kK cC mid
  let r := { active.rules with stop_requests :=
    active.rules.stop_requests || ((close || afterIsClose after) || faulty) }
  let base := { active with
    rules := r, connection := { active.connection with peer11 := active.connection.peer11 || modern } }
  obtain ⟨eff, effective⟩ := effective_returns status
  obtain ⟨sent, emit⟩ := emit_sized_returns aR aM cB hH kK cC (s := base) safe (.Interim num status eff)
    (n := 0#usize) rfl (by scalar_tac) (fun _ => room)
  cases bad : faulty || close with
  | false =>
    exact ⟨_, (client_interim_iff aR aM cB hH kK cC _ _ _ _ _ _ _).mpr
      (.stay num eff mid active r (rules_first_eq _) proceed act rfl effective emit bad)⟩
  | true =>
    have kept := emit_retryQueues aR aM cB hH kK cC (s := base) safe emit
    have history : RetryQueues { sent with history := { sent.history with last_complete_closed := close } } := kept
    obtain ⟨last, err⟩ := emit_returns aR aM cB hH kK cC history (.Error num .Incomplete) rfl rfl
    obtain ⟨_, endRun⟩ := close_returns aR aM cB hH kK cC (emit_retryQueues aR aM cB hH kK cC history err)
    exact ⟨_, (client_interim_iff aR aM cB hH kK cC _ _ _ _ _ _ _).mpr
      (.closing num eff mid active sent last r (rules_first_eq _) proceed act rfl effective emit bad err endRun)⟩

end Http1EngineReturns
