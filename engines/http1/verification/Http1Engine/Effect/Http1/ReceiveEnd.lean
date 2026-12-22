module
public import Http1Engine.Effect.Http1.Shared
import all FictionetEngineHttp1.Groups.rules_Http1_receive_end
@[expose] public section

/-! # Effect lemma for `rules.Http1.receive_end` -/

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineLengthBody (ok_eq_ok)

namespace Http1EngineRuns

set_option autoImplicit false

section ReceiveEndEffect

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

/-- Exact witness structure for `rules.Http1.receive_end`. -/
structure ReceiveEndRun (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE) (rd : Receiving) where
  s_act : Http1 B H K C HEAD LINES PENDING USER WIRE
  tr : Usize
  hact : rules.Http1.active aR aM cB hH kK cC s = ok s_act
  htr : fictionet_proto_http1.http1.decoder.Decoder.impl.fields s_act.decoder = ok tr
  hfr : rules.Http1.finish_receive aR aM cB hH kK cC s_act rd tr = ok s'

/-- Exact two-way effect lemma for `rules.Http1.receive_end`. -/
theorem receive_end_iff (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE) (rd : Receiving) :
    rules.Http1.receive_end aR aM cB hH kK cC s rd = ok s' ↔
    Nonempty (ReceiveEndRun aR aM cB hH kK cC s s' rd) := by
  constructor
  · intro h
    unfold rules.Http1.receive_end at h
    ok_simp h
    obtain ⟨s_act, hact, h⟩ := h
    obtain ⟨tr, htr, hfr⟩ := h
    exact ⟨{ s_act := s_act, tr := tr, hact := hact, htr := htr, hfr := hfr }⟩
  · intro ⟨r⟩
    unfold rules.Http1.receive_end
    rw [r.hact]; simp only [bind_ok]; rw [r.htr]; simp only [bind_ok]; exact r.hfr

/-- Pure effect of `rules.Http1.receive_end`. -/
theorem receive_end_effect (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE) (rd : Receiving)
    (h : rules.Http1.receive_end aR aM cB hH kK cC s rd = ok s') :
    ∃ s_act tr,
      rules.Http1.active aR aM cB hH kK cC s = ok s_act ∧
      rules.Http1.finish_receive aR aM cB hH kK cC s_act rd tr = ok s' := by
  obtain ⟨r⟩ := (receive_end_iff aR aM cB hH kK cC s s' rd).mp h
  exact ⟨r.s_act, r.tr, r.hact, r.hfr⟩

end ReceiveEndEffect

end Http1EngineRuns
