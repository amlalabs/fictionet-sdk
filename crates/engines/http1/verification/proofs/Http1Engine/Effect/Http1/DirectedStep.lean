module
public import FictionetEngineHttp1.Groups.Http1_step
public import FictionetEngineHttp1.Groups.rules_Http1_start_request_body
public import FictionetEngineHttp1.Groups.Http1_take_above
public import FictionetEngineHttp1.Groups.rules_Http1_command
public import Http1Engine.Effect.Core.Result
import all FictionetEngineHttp1.Groups.Http1_step
import all FictionetEngineHttp1.Groups.Http1_take_above
@[expose] public section

/-! The clock step shared by the application's command and the engine step. -/

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineLengthBody (bind_eq_ok ok_eq_ok)

namespace Http1EngineOverPipe

set_option autoImplicit false

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

/-- A command that was taken had queue room, and ran after the clock step. -/
theorem take_above_readback (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (t : fictionet_core.Time) (cmd : Command B H)
    (h : Http1.take_above aR aM cB hH kK cC s t cmd = ok (.Ok (), s')) :
    rules.Http1.room_above aR aM cB hH kK cC s = ok true ∧
      ∃ timed, rules.Http1.time aR aM cB hH kK cC s t = ok timed ∧
        rules.Http1.command aR aM cB hH kK cC timed cmd = ok s' := by
  unfold Http1.take_above at h
  rw [bind_eq_ok] at h
  obtain ⟨room, hroom, h⟩ := h
  cases room with
  | false => simp at h
  | true =>
    rw [ite_eq_left (show true = true from rfl), bind_eq_ok] at h
    obtain ⟨needed, _, h⟩ := h
    cases needed with
    | some _ => simp at h
    | none =>
      rw [bind_eq_ok] at h
      obtain ⟨timed, htime, h⟩ := h
      rw [bind_eq_ok] at h
      obtain ⟨result, hcommand, hresult⟩ := h
      rw [ok_eq_ok] at hresult
      have equal : result = s' := congrArg Prod.snd hresult
      subst result
      exact ⟨hroom, timed, htime, hcommand⟩

theorem step_eq (s : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (t : fictionet_core.Time) :
    Http1.step aR aM cB hH kK cC s t =
      (do
        let u ← rules.Http1.time aR aM cB hH kK cC s t
        Http1.settle aR aM cB hH kK cC u) := by rfl

end Http1EngineOverPipe
