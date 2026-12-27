module
public import Http1Engine.Effect.Http1.AbandonResponse
public import Http1Engine.Effect.Http1.HalfClose
public import Http1Engine.Effect.Http1.FinishClosure
import all FictionetEngineHttp1.Groups.rules_Http1_stop
@[expose] public section

/-! # Effect lemma for `rules.Http1.stop` -/

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineLengthBody (ok_eq_ok)

namespace Http1EngineRuns

set_option autoImplicit false

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

/-- This side had ended its direction. -/
def writeEnded : Write → Bool
  | .Ended => true
  | _ => false

/-- Exact equation for `rules.Http1.stop`. -/
theorem stop_eq (s : Http1 B H K C HEAD LINES PENDING USER WIRE) :
    rules.Http1.stop aR aM cB hH kK cC s = (do
      let s_ab ← rules.Http1.abandon_response aR aM cB hH kK cC s
      let s_hc ← rules.Http1.half_close aR aM cB hH kK cC s_ab
      rules.Http1.finish_closure aR aM cB hH kK cC s_hc (writeEnded s.write)) := by
  unfold rules.Http1.stop
  cases hw : s.write <;>
    (simp only [bind_ok, uncurry_apply_pair, writeEnded]; rw [← hw])

/-- The steps of `rules.Http1.stop`. -/
structure StopRun (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE) where
  s_ab : Http1 B H K C HEAD LINES PENDING USER WIRE
  s_hc : Http1 B H K C HEAD LINES PENDING USER WIRE
  abandon : rules.Http1.abandon_response aR aM cB hH kK cC s = ok s_ab
  half_close : rules.Http1.half_close aR aM cB hH kK cC s_ab = ok s_hc
  finish_closure :
    rules.Http1.finish_closure aR aM cB hH kK cC s_hc (writeEnded s.write) = ok s'

theorem stop_effect (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (h : rules.Http1.stop aR aM cB hH kK cC s = ok s') :
    Nonempty (StopRun aR aM cB hH kK cC s s') := by
  rw [stop_eq] at h
  ok_simp h
  obtain ⟨s_ab, hab, h⟩ := h
  obtain ⟨s_hc, hhc, hfc⟩ := h
  exact ⟨{ s_ab, s_hc, abandon := hab, half_close := hhc, finish_closure := hfc }⟩

end Http1EngineRuns
