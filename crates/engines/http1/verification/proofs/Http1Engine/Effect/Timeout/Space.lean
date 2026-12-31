import Http1Engine.TimeoutSpace
import Http1Engine.Effect.Http1.DirectedStep
import Http1Engine.Effect.Http1.TakesCommand

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineRuns
open Http1EngineLengthBody (Pushed bind_eq_ok)
open fictionet_core (Time)
open Http1Timeout

set_option autoImplicit false

namespace Http1EngineRuns

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

local notation "Engine" => Http1 B H K C HEAD LINES PENDING USER WIRE
local notation "driver" => native (HEAD := HEAD) (LINES := LINES) (PENDING := PENDING)
  (USER := USER) (WIRE := WIRE) aR aM cB hH kK cC

variable {s next : Http1 B H K C HEAD LINES PENDING USER WIRE}

/-- An engine that takes commands has room for any of them. -/
theorem command_space (live : s.connection.live = true)
    (room : rules.Http1.room_above aR aM cB hH kK cC s = ok true) :
    s.user.len.val + 6 ≤ USER.val ∧ s.wire.len.val + 6 ≤ WIRE.val := by
  rw [rules.Http1.room_above, takes_command_eq, ite_eq_left live] at room
  cases (command_room_iff ..).mp room with
  | noRoom _ _ _ eq | wireOver _ _ _ _ eq | pieceShort _ _ _ _ _ _ _ eq => cases eq
  | checked _ add space _ _ _ _ _ _ _ =>
    rw [rules.RULE_WRITES, rules.READ_WRITES] at add
    have total := Http1EngineLengthBody.uadd_ok add
    rw [rules.HEAD_EVENTS] at space
    cases (room_iff ..).mp space with
    | userOver _ eq | wireOver _ _ eq | userShort _ _ _ _ _ eq => cases eq
    | checked _ _ _ one lo _ two eq =>
      have a := Http1EngineLengthBody.usub_ok one
      have b := Http1EngineLengthBody.usub_ok two
      have hi := of_decide_eq_true eq.symm
      constructor <;> scalar_tac

theorem http1_timeout_space : TimeoutSpace driver := by
  intro cfg opened turns s _ live now cmd next accepted
  obtain ⟨users, wires⟩ := command_space aR aM cB hH kK cC live
    (Http1EngineOverPipe.take_above_readback aR aM cB hH kK cC _ _ _ _ accepted).1
  refine ⟨users, wires, fun h k => ⟨⟨by omega, by omega⟩, fun client => ?_⟩⟩
  exact ⟨⟨by omega, by cases next.write <;> cases next.connection.peer_ended <;> simp <;> omega⟩, by simp [client]⟩

end Http1EngineRuns
