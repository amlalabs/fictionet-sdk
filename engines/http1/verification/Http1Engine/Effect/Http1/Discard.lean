module
public import Http1Engine.Effect.Http1.Active
import all FictionetEngineHttp1.Groups.rules_Http1_discard
@[expose] public section

/-! # Effect lemma for `rules.Http1.discard` -/

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineLengthBody (ok_eq_ok)

namespace Http1EngineRuns

set_option autoImplicit false

section DiscardEffect

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

/-- Exact branch relation for `rules.Http1.discard`. -/
inductive DiscardRun (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE) : Prop where
  | noSegment
      (hseg : s.segment = none)
      (hact : rules.Http1.active aR aM cB hH kK cC
        { s with segment := none, carry := none, reading := { s.reading with again := false } } = ok s')
  | someSegment
      (held : Held B) (len : Usize)
      (hseg : s.segment = some held)
      (hlen : fictionet_core.byte_stream.octets.Octets.len aR held.bytes = ok len)
      (hact : rules.Http1.active aR aM cB hH kK cC
        { s with segment := some { held with «at» := len }, carry := none,
                 reading := { s.reading with again := false } } = ok s')

/-- Exact two-way effect lemma for `rules.Http1.discard`. -/
theorem discard_iff (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE) :
    rules.Http1.discard aR aM cB hH kK cC s = ok s' ↔
    DiscardRun aR aM cB hH kK cC s s' := by
  constructor
  · intro h
    unfold rules.Http1.discard at h
    cases hseg : s.segment with
    | none =>
      rw [hseg] at h; simp only [bind_ok] at h
      exact .noSegment hseg h
    | some held =>
      rw [hseg] at h; ok_simp h
      obtain ⟨o, ⟨len, hlen, ho⟩, hact⟩ := h
      subst ho
      exact .someSegment held len hseg hlen hact
  · intro h
    unfold rules.Http1.discard
    cases h with
    | noSegment hseg hact => simp only [hseg, bind_ok]; exact hact
    | someSegment held len hseg hlen hact =>
      simp only [hseg]; rw [hlen]; simp only [bind_ok]; exact hact

/-- Pure effect of `rules.Http1.discard`. -/
theorem discard_effect (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (h : rules.Http1.discard aR aM cB hH kK cC s = ok s') :
    ∃ seg',
      (∀ held', seg' = some held' → ∃ held, s.segment = some held ∧ held'.bytes = held.bytes) ∧
      SameCore { s with segment := seg', carry := none,
                        reading := { s.reading with again := false } } s' ∧
      s'.user = s.user := by
  cases (discard_iff aR aM cB hH kK cC s s').mp h with
  | noSegment _ hact =>
    obtain ⟨sc, hu⟩ := active_core aR aM cB hH kK cC _ s' hact
    exact ⟨none, (fun _ h' => nomatch h'), sc, hu⟩
  | someSegment held len hseg _ hact =>
    obtain ⟨sc, hu⟩ := active_core aR aM cB hH kK cC _ s' hact
    refine ⟨some { held with «at» := len }, fun held' h' => ?_, sc, hu⟩
    cases h'; exact ⟨held, hseg, rfl⟩

end DiscardEffect

end Http1EngineRuns
