import Http1Engine.PublicReturns
import Http1Engine.Effect.Http1.RetryQueueClientRead
import Http1Engine.Effect.Http1.RetryFinishSending
import Http1Engine.Effect.Returns.DecoderEnd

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

theorem emit_free {ev : Event B} (free : emitParks ev = false)
    (run : rules.Http1.emit aR aM cB hH kK cC s ev = ok next) :
    next.parked = s.parked := by
  cases (emit_iff aR aM cB hH kK cC _ _ _).mp run with
  | parked _ _ _ _ _ _ parks _ _ _ => simp [free] at parks
  | _ => subst next; rfl

theorem stop_body_returns (held : RetryQueues s) :
    ∃ next, rules.Http1.stop_body aR aM cB hH kK cC s = ok next ∧ next.parked = s.parked := by
  obtain ⟨mid, can, park⟩ := cancel_returns aR aM cB hH kK cC held
  cases kind : mid.write with
  | Ready => exact ⟨_, (stop_body_iff aR aM cB hH kK cC _ _).mpr (.ready mid can kind rfl), park⟩
  | Ended => exact ⟨_, (stop_body_iff aR aM cB hH kK cC _ _).mpr (.ended mid can kind rfl), park⟩
  | Body w =>
    have kept := cancel_requests_retryQueues aR aM cB hH kK cC held can
    have safe : RetryQueues { mid with write := .Ended } := kept
    obtain ⟨sent, finish⟩ := send_returns aR aM cB hH kK cC safe .Finish
    obtain ⟨last, emit⟩ := emit_returns aR aM cB hH kK cC
      (send_retryQueues aR aM cB hH kK cC safe finish) (.StoppedBody w.number) rfl rfl
    refine ⟨last, (stop_body_iff aR aM cB hH kK cC _ _).mpr (.body mid can w kind sent finish emit), ?_⟩
    rw [emit_free aR aM cB hH kK cC (ev := .StoppedBody w.number) rfl emit,
      send_parked aR aM cB hH kK cC finish]
    exact park

theorem effective_returns (status : U16) : Returns (rules.effective_status status) := by
  unfold rules.effective_status
  split
  · exact ⟨_, rfl⟩
  split
  · exact ⟨_, rfl⟩
  obtain ⟨cl, div, val⟩ := Library.ok_of_spec (U16.div_spec status (y := 100#u16) (by decide))
  obtain ⟨_, rem, _⟩ := Library.ok_of_spec (U16.rem_spec status (y := 100#u16) (by decide))
  rw [div, bind_ok, rem, bind_ok]
  apply bind_returns (by split <;> exact ⟨_, rfl⟩)
  intro most
  apply bind_returns (by repeat' first | split | exact ⟨_, rfl⟩)
  intro known
  split
  · exact ⟨_, rfl⟩
  obtain ⟨_, mul, _⟩ := Library.ok_of_spec (U16.mul_spec (x := cl) (y := 100#u16) (by scalar_tac))
  exact ⟨_, mul⟩

end Http1EngineReturns
