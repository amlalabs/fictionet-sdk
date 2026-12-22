module
public import Http1Engine.Effect.Rules.Oldest
public import Http1Engine.Effect.Rules.MayClose
import all FictionetEngineHttp1.Groups.connection_Rules_final_allowed
@[expose] public section

/-! # Effect lemma for `connection.Rules.final_allowed` -/

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineLengthBody (bind_eq_ok bind_tc_eq_ok itree_bind_eq_ok ok_eq_ok)

namespace Http1EngineRules

set_option autoImplicit false

variable {P : Usize}

/-- Exact run relation of `connection.Rules.final_allowed`. -/
inductive FinalAllowedRun (r : connection.Rules P) (closes b : Bool) : Prop where
  | stopped (hsp : r.stop_processing = true) (hb : b = false)
  | noOldest (hsp : r.stop_processing = false) (ho : connection.Rules.oldest r = ok none) (hb : b = false)
  | hasError (hsp : r.stop_processing = false) (info : connection.Info)
      (ho : connection.Rules.oldest r = ok (some info))
      (herr : info.error.isSome = true) (hb : b = false)
  | checked (hsp : r.stop_processing = false) (info : connection.Info)
      (ho : connection.Rules.oldest r = ok (some info))
      (herr : info.error = none)
      (b1 : Bool) (hmay : connection.Rules.may_close r = ok b1)
      (hb : b = (!closes || b1))

/-- Two-way effect lemma for `connection.Rules.final_allowed`. -/
theorem final_allowed_iff (r : connection.Rules P) (closes b : Bool) :
    connection.Rules.final_allowed r closes = ok b ↔ FinalAllowedRun r closes b := by
  unfold connection.Rules.final_allowed
  constructor
  · intro h
    split at h
    · exact .stopped ‹_› (ok_eq_ok.mp h).symm
    · rename_i hsp
      have hsp' : r.stop_processing = false := by simpa using hsp
      ok_simp h
      obtain ⟨o, ho, h⟩ := h
      cases o with
      | none => exact .noOldest hsp' ho (ok_eq_ok.mp h).symm
      | some info =>
        cases he : info.error with
        | some e =>
          simp [he, core.option.Option.is_some] at h
          exact .hasError hsp' info ho (by simp [he]) h
        | none =>
          simp [he, core.option.Option.is_some] at h
          ok_simp h
          obtain ⟨b1, hmay, h⟩ := h
          exact .checked hsp' info ho he b1 hmay h.symm
  · intro h
    cases h with
    | stopped hsp hb => simp [hsp, hb]
    | noOldest hsp ho hb => simp only [hsp, Bool.false_eq_true, ↓reduceIte]; rw [ho]; simp [hb]
    | hasError hsp info ho herr hb =>
      simp only [hsp, Bool.false_eq_true, ↓reduceIte]; rw [ho]; simp only [bind_ok]
      cases he : info.error <;> simp [he] at herr
      simp [core.option.Option.is_some, hb]
    | checked hsp info ho herr b1 hmay hb =>
      simp only [hsp, Bool.false_eq_true, ↓reduceIte]; rw [ho]; simp only [bind_ok]
      simp only [herr, core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
      rw [hmay]; simp [hb]

theorem final_allowed_ok (r : connection.Rules P) (closes : Bool)
    (h : connection.Rules.final_allowed r closes = ok true) :
    ∃ info, OldestOk r info ∧ (closes = true → r.errors.val = 0) := by
  cases (final_allowed_iff r closes true).mp h with
  | stopped _ hb | noOldest _ _ hb | hasError _ _ _ _ hb => cases hb
  | checked hsp info ho herr b1 hmay hb =>
    rcases oldest_ok r (some info) ho with ⟨hc, -⟩ | ⟨info', hold⟩
    · cases hc
    · have heq := Option.some.inj hold.eq_some; subst heq
      refine ⟨info, {
        open_ := hsp, row := hold.row, pend := hold.pend_ne, start := hold.start_lt, error := herr
      }, fun hcl => ?_⟩
      subst hcl
      have : b1 = true := by simpa using hb.symm
      exact (may_close_ok r b1 hmay).mp this

end Http1EngineRules
