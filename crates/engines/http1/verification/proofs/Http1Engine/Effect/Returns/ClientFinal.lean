import Http1Engine.PublicReturns
import Http1Engine.Effect.Returns.ClientStop
import Http1Engine.Effect.Returns.ClientSwitch
import Http1Engine.Effect.Returns.FinishReceive
import Http1Engine.Effect.Rules.FinalReceived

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

open fictionet_proto_http1

private structure HeadSpace (s : Http1 B H K C HEAD LINES PENDING USER WIRE) : Prop where
  queues : RetryQueues s
  client : s.server = false
  room : s.parked.val < Usize.max

private theorem can_stop (held : RetryQueues s) (client : s.server = false)
    (space : s.parked.val < Usize.max) (closing : Bool) :
    ∃ next, (if closing then rules.Http1.stop_body aR aM cB hH kK cC s else ok s) = ok next ∧
      HeadSpace next := by
  split
  · obtain ⟨mid, run, park⟩ := stop_body_returns aR aM cB hH kK cC held
    refine ⟨mid, run, ?_⟩
    exact {
      queues := stop_body_retryQueues aR aM cB hH kK cC held run,
      client := (stop_body_core aR aM cB hH kK cC _ _ run).server.trans client, room := park.symm ▸ space }
  · exact ⟨_, rfl, { queues := held, client := client, room := space }⟩

private theorem repeat_event (held : RetryQueues s) (client : s.server = false)
    (again : Bool) (num : U64) :
    ∃ next, (if again then rules.Http1.emit aR aM cB hH kK cC s (.RepeatWithoutExpect num)
      else ok s) = ok next ∧ RetryQueues next ∧ next.server = false := by
  split
  · obtain ⟨mid, run⟩ := emit_returns aR aM cB hH kK cC held (.RepeatWithoutExpect num) rfl rfl
    exact ⟨mid, run, emit_retryQueues aR aM cB hH kK cC held run,
      (emit_core aR aM cB hH kK cC _ _ _ run).1.server.trans client⟩
  · exact ⟨_, rfl, held, client⟩

theorem final_returns (held : RetryQueues s) (client : s.server = false)
    (space : s.parked.val < Usize.max) {info} (first : connection.Rules.oldest s.rules = ok (some info))
    (status : U16) (kind : http1.head.BodyKind) (modern closes explicit : Bool) :
    Returns (rules.Http1.client_final aR aM cB hH kK cC s info status kind modern closes explicit) := by
  simp only [rules.Http1.client_final, rules_first_eq, bind_ok]
  apply bind_returns (by split <;> exact ⟨_, rfl⟩)
  intro toClose
  let closing := info.close || closes || toClose
  obtain ⟨r, removed⟩ := Response.remove first
  have fin := (rules_final_received_iff (closes := closing)).mpr ⟨_, removed, rfl⟩
  let base := { s with rules := { r with stop_requests := r.stop_requests || closing, recovery_gate := false } }
  obtain ⟨mid, drop⟩ := Response.drop aR aM cB hH kK cC base
  obtain ⟨safe, room, side⟩ := after_drop aR aM cB hH kK cC (s := base) held space drop
  let active := { mid with
    last_activity := mid.now,
    connection := { mid.connection with peer11 := mid.connection.peer11 || modern } }
  obtain ⟨stopped, stop, kept⟩ := can_stop aR aM cB hH kK cC (s := active) safe
    (side.trans client) room closing
  obtain ⟨eff, effective⟩ := effective_returns status
  obtain ⟨sent, emit⟩ := emit_sized_returns aR aM cB hH kK cC kept.queues
    (.ResponseHead s.rules.first status eff) (n := 0#usize) rfl (by scalar_tac) (fun _ => kept.room)
  obtain ⟨last, repeatRun, queues, lastSide⟩ := repeat_event aR aM cB hH kK cC
    (emit_retryQueues aR aM cB hH kK cC kept.queues emit)
    ((emit_core aR aM cB hH kK cC _ _ _ emit).1.server.trans kept.client)
    (status = 417#u16 && info.expect.expects) s.rules.first
  dsimp only [active, base, closing] at fin drop stop
  simp only [fin, bind_ok, drop, active_eq, stop, effective, emit, repeatRun, empty_body_eq]
  split
  · exact finish_receive_returns aR aM cB hH kK cC queues (by simp [lastSide]) _ _ (by simp)
  · exact ⟨_, rfl⟩

end Http1EngineReturns
