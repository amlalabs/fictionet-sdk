module
public import Http1Engine.Effect.Http1.Shared
import all FictionetEngineHttp1.Groups.rules_RULE_WRITES
@[expose] public section

/-! # Effect lemma for `Http1.fits` -/

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineLengthBody (ok_eq_ok)

namespace Http1EngineRuns

set_option autoImplicit false

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

/-- Pure configuration bounds checked by `Http1.fits` once capacities fit. -/
def configFits (config : Config) : Bool :=
  !decide (config.stream_segment < 1#usize) &&
  !decide (config.user_octets < 1#usize) &&
  !decide (config.piece < 1#usize) &&
  !decide (config.transport_octets < config.piece)

/-- Exact run relation of `Http1.fits`. -/
inductive Http1FitsRun (HEAD LINES PENDING USER WIRE : Usize) (config : Config) (b : Bool) : Prop where
  | pendingZero (hp : PENDING < 1#usize) (hb : b = false)
  | userSmall (hp : ¬ PENDING < 1#usize) (hu : USER < 6#usize) (hb : b = false)
  | wireSmall (hp : ¬ PENDING < 1#usize) (hu : ¬ USER < 6#usize)
      (i : Usize) (hi : rules.RULE_WRITES + rules.READ_WRITES = ok i)
      (hw : WIRE < i) (hb : b = false)
  | userPendingSmall (hp : ¬ PENDING < 1#usize) (hu : ¬ USER < 6#usize)
      (i : Usize) (hi : rules.RULE_WRITES + rules.READ_WRITES = ok i)
      (hw : ¬ WIRE < i) (i1 : Usize) (hi1 : USER - 5#usize = ok i1)
      (hup : i1 < PENDING) (hb : b = false)
  | checked (hp : ¬ PENDING < 1#usize) (hu : ¬ USER < 6#usize)
      (i : Usize) (hi : rules.RULE_WRITES + rules.READ_WRITES = ok i)
      (hw : ¬ WIRE < i) (i1 : Usize) (hi1 : USER - 5#usize = ok i1)
      (hup : ¬ i1 < PENDING) (hb : b = configFits config)

/-- Two-way effect lemma for `Http1.fits`. -/
theorem http1_fits_iff (config : Config) (b : Bool) :
    Http1.fits HEAD LINES PENDING USER WIRE aR aM cB hH kK cC config = ok b ↔
      Http1FitsRun HEAD LINES PENDING USER WIRE config b := by
  have hcfg : (if config.stream_segment < 1#usize then ok false
      else if config.user_octets < 1#usize then ok false
      else if config.piece < 1#usize then ok false
      else if config.transport_octets < config.piece then ok false
      else ok true) = ok (configFits config) := by
    unfold configFits
    by_cases h1 : config.stream_segment < 1#usize
    · simp [h1]
    · by_cases h2 : config.user_octets < 1#usize
      · simp [h1, h2]
      · by_cases h3 : config.piece < 1#usize
        · simp [h1, h2, h3]
        · by_cases h4 : config.transport_octets < config.piece <;> simp [h1, h2, h3, h4]
  unfold Http1.fits
  constructor
  · intro h
    split at h
    · exact .pendingZero ‹_› (ok_eq_ok.mp h).symm
    · split at h
      · exact .userSmall ‹_› ‹_› (ok_eq_ok.mp h).symm
      · ok_simp h
        obtain ⟨i, hi, h⟩ := h
        split at h
        · exact .wireSmall ‹_› ‹_› i hi ‹_› (ok_eq_ok.mp h).symm
        · ok_simp h
          obtain ⟨i1, hi1, h⟩ := h
          split at h
          · exact .userPendingSmall ‹_› ‹_› i hi ‹_› i1 hi1 ‹_› (ok_eq_ok.mp h).symm
          · rw [hcfg] at h
            exact .checked ‹_› ‹_› i hi ‹_› i1 hi1 ‹_› (ok_eq_ok.mp h).symm
  · intro h
    cases h with
    | pendingZero hp hb => simp [hp, hb]
    | userSmall hp hu hb => simp [hp, hu, hb]
    | wireSmall hp hu i hi hw hb =>
      simp only [hp, hu, ↓reduceIte]; rw [hi]; simp only [bind_ok, hw, ↓reduceIte, hb]
    | userPendingSmall hp hu i hi hw i1 hi1 hup hb =>
      simp only [hp, hu, ↓reduceIte]; rw [hi]; simp only [bind_ok, hw, ↓reduceIte]
      rw [hi1]; simp only [bind_ok, hup, ↓reduceIte, hb]
    | checked hp hu i hi hw i1 hi1 hup hb =>
      simp only [hp, hu, ↓reduceIte]; rw [hi]; simp only [bind_ok, hw, ↓reduceIte]
      rw [hi1]; simp only [bind_ok, hup, ↓reduceIte, hcfg, hb]

theorem http1_fits_pending_pos {config : Config}
    (h : Http1.fits HEAD LINES PENDING USER WIRE aR aM cB hH kK cC config = ok true) :
    0 < PENDING.val := by
  cases (http1_fits_iff aR aM cB hH kK cC config true).mp h with
  | pendingZero _ hb | userSmall _ _ hb | wireSmall _ _ _ _ _ hb | userPendingSmall _ _ _ _ _ _ _ _ hb =>
    cases hb
  | checked hp _ _ _ _ _ _ _ _ =>
    have := (UScalar.lt_equiv PENDING 1#usize).not.mp hp
    simp at this; omega

end Http1EngineRuns
