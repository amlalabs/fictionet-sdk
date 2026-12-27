module
public import Http1Engine.Effect.Http1.AbandonResponse
public import Http1Engine.Effect.Http1.HalfClose
public import Http1Engine.Effect.Http1.FinishClosure
import all FictionetEngineHttp1.Groups.rules_Http1_timed_out
import all FictionetEngineHttp1.Groups.rules_Http1_timeout
@[expose] public section

/-! # Effect lemma for `rules.Http1.timeout` -/

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineLengthBody (ok_eq_ok)

namespace Http1EngineRuns

set_option autoImplicit false

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

/-- Pure operational postcondition of `rules.Http1.timeout`. -/
structure TimeoutEffectPost (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE) where
  s_ab : Http1 B H K C HEAD LINES PENDING USER WIRE
  s_hc : Http1 B H K C HEAD LINES PENDING USER WIRE
  abandon : rules.Http1.abandon_response aR aM cB hH kK cC s = ok s_ab
  half_close : rules.Http1.half_close aR aM cB hH kK cC s_ab = ok s_hc
  finish_closure : rules.Http1.finish_closure aR aM cB hH kK cC s_hc = ok s'

/-- Two-way effect lemma for `rules.Http1.timeout`. -/
theorem timeout_iff (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE) :
    rules.Http1.timeout aR aM cB hH kK cC s = ok s' ↔
      Nonempty (TimeoutEffectPost aR aM cB hH kK cC s s') := by
  unfold rules.Http1.timeout
  constructor
  · intro h
    ok_simp h
    obtain ⟨s2, hab, h⟩ := h
    obtain ⟨s3, hhc, hfc⟩ := h
    exact ⟨{ s_ab := s2, s_hc := s3, abandon := hab, half_close := hhc, finish_closure := hfc }⟩
  · rintro ⟨t⟩
    rw [t.abandon, Std.bind_ok, t.half_close, Std.bind_ok, t.finish_closure]

theorem timeout_effect (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (h : rules.Http1.timeout aR aM cB hH kK cC s = ok s') :
    Nonempty (TimeoutEffectPost aR aM cB hH kK cC s s') :=
  (timeout_iff aR aM cB hH kK cC s s').mp h

/-- A host without an idle timeout never reaches the timeout deadline. -/
theorem timed_out_none (s : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (idle : s.config.idle_timeout = none) :
    rules.Http1.timed_out aR aM cB hH kK cC s = ok false := by
  unfold rules.Http1.timed_out
  rw [idle]

end Http1EngineRuns
