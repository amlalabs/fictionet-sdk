module
public import Http1Engine.Effect.Http1.Shared
import all FictionetEngineHttp1.Groups.rules_Http1_release_segment
@[expose] public section

/-! # Effect lemma for `rules.Http1.release_segment` -/

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineLengthBody (ok_eq_ok)

namespace Http1EngineRuns

set_option autoImplicit false

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

/-- Exact run relation of `rules.Http1.release_segment`. -/
inductive ReleaseSegmentRun (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (whole b : Bool) : Prop where
  | cleared (hrel : rules.Http1.releasable aR aM cB hH kK cC s whole = ok true)
      (hb : b = true)
      (hs' : s' = { s with segment := none, carry := none, reading := { s.reading with again := false } })
  | kept (hrel : rules.Http1.releasable aR aM cB hH kK cC s whole = ok false)
      (hb : b = false) (hs' : s' = s)

/-- Two-way effect lemma for `rules.Http1.release_segment`. -/
theorem release_segment_iff (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (whole b : Bool) :
    rules.Http1.release_segment aR aM cB hH kK cC s whole = ok (b, s') ↔
      ReleaseSegmentRun aR aM cB hH kK cC s s' whole b := by
  unfold rules.Http1.release_segment
  constructor
  · intro h
    ok_simp h
    obtain ⟨b1, hb1, h⟩ := h
    cases b1 with
    | true =>
      simp only [↓reduceIte, ok_eq_ok, Prod.mk.injEq] at h
      exact .cleared hb1 h.1.symm h.2.symm
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, ok_eq_ok, Prod.mk.injEq] at h
      exact .kept hb1 h.1.symm h.2.symm
  · intro h
    cases h with
    | cleared hrel hb hs' => simp [hrel, hb, hs']
    | kept hrel hb hs' => simp [hrel, hb, hs']

/-- Postcondition of `rules.Http1.release_segment`. -/
inductive ReleaseSegmentOutcome (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE) : Prop where
  | kept (eq : s' = s)
  | cleared (eq : s' = {
      s with
      segment := none, carry := none
      reading := { s.reading with again := false }
    })

theorem http1_release_segment_effect (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (whole b : Bool) (h : rules.Http1.release_segment aR aM cB hH kK cC s whole = ok (b, s')) :
    ReleaseSegmentOutcome s s' := by
  cases (release_segment_iff aR aM cB hH kK cC s s' whole b).mp h with
  | cleared _ _ hs' => exact .cleared hs'
  | kept _ _ hs' => exact .kept hs'

end Http1EngineRuns
