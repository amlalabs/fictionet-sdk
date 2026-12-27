module
public import Http1Engine.Effect.Rules.Oldest
public import Http1Engine.Effect.Rules.MayClose
import all FictionetEngineHttp1.Groups.connection_Rules_interim_allowed
@[expose] public section

/-! # Effect lemma for `connection.Rules.interim_allowed` -/

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineLengthBody (bind_eq_ok bind_tc_eq_ok itree_bind_eq_ok ok_eq_ok)

namespace Http1EngineRules

set_option autoImplicit false

variable {P : Usize}

/-- Exact run relation of `connection.Rules.interim_allowed`. -/
inductive InterimAllowedRun (r : connection.Rules P) (closes b : Bool) : Prop where
  | stopped (hsp : r.stop_processing = true) (hb : b = false)
  | noOldest (hsp : r.stop_processing = false) (ho : connection.Rules.oldest r = ok none) (hb : b = false)
  | rejected (hsp : r.stop_processing = false) (info : connection.Info)
      (ho : connection.Rules.oldest r = ok (some info))
      (hbad : (core.option.Option.is_some info.error || !info.traits.modern) = true) (hb : b = false)
  | checked (hsp : r.stop_processing = false) (info : connection.Info)
      (ho : connection.Rules.oldest r = ok (some info))
      (herr : info.error = none) (hmod : info.traits.modern = true)
      (b1 : Bool) (hmay : connection.Rules.may_close r = ok b1)
      (hb : b = (!closes || b1))

/-- Two-way effect lemma for `connection.Rules.interim_allowed`. -/
theorem interim_allowed_iff (r : connection.Rules P) (closes b : Bool) :
    connection.Rules.interim_allowed r closes = ok b ↔ InterimAllowedRun r closes b := by
  unfold connection.Rules.interim_allowed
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
          exact .rejected hsp' info ho (by simp [he, core.option.Option.is_some]) h
        | none =>
          cases hm : info.traits.modern with
          | false =>
            simp [he, hm, core.option.Option.is_some] at h
            exact .rejected hsp' info ho (by simp [he, hm, core.option.Option.is_some]) h
          | true =>
            simp [he, hm, core.option.Option.is_some] at h
            ok_simp h
            obtain ⟨b1, hmay, h⟩ := h
            exact .checked hsp' info ho he hm b1 hmay h.symm
  · intro h
    cases h with
    | stopped hsp hb => simp [hsp, hb]
    | noOldest hsp ho hb => simp only [hsp, Bool.false_eq_true, ↓reduceIte]; rw [ho]; simp [hb]
    | rejected hsp info ho hbad hb =>
      simp only [hsp, Bool.false_eq_true, ↓reduceIte]; rw [ho]; simp only [bind_ok]
      cases he : info.error <;> cases hm : info.traits.modern <;>
        simp [he, hm, core.option.Option.is_some] at hbad ⊢ <;> simp [hb]
    | checked hsp info ho herr hmod b1 hmay hb =>
      simp only [hsp, Bool.false_eq_true, ↓reduceIte]; rw [ho]
      simp only [bind_ok, herr, core.option.Option.is_some, Option.isSome_none, hmod,
        not_true_eq_false, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
      rw [hmay]; simp [hb]

theorem interim_allowed_of_oldest (r : connection.Rules P) (closes : Bool) (info : connection.Info)
    (hold : OldestOk r info) (hmod : info.traits.modern = true)
    (hcl : closes = true → r.errors.val = 0) :
    connection.Rules.interim_allowed r closes = ok true := by
  apply (interim_allowed_iff r closes true).mpr
  refine .checked hold.open_ info (oldest_of_rowAt r info hold.pend hold.start hold.row)
    hold.error hmod (decide (r.errors = 0#usize)) (rules_may_close_eq r) ?_
  cases closes with
  | false => simp
  | true =>
    have herr_z : r.errors = 0#usize := UScalar.eq_of_val_eq (hcl rfl)
    simp [herr_z]

theorem interim_allowed_ok (r : connection.Rules P) (closes : Bool)
    (h : connection.Rules.interim_allowed r closes = ok true) :
    ∃ info, OldestOk r info ∧ info.traits.modern = true ∧ (closes = true → r.errors.val = 0) := by
  cases (interim_allowed_iff r closes true).mp h with
  | stopped _ hb | noOldest _ _ hb | rejected _ _ _ _ hb => cases hb
  | checked hsp info ho herr hmod b1 hmay hb =>
    rcases oldest_ok r (some info) ho with ⟨hc, -⟩ | ⟨info', hold⟩
    · cases hc
    · have heq := Option.some.inj hold.eq_some; subst heq
      refine ⟨info, {
        open_ := hsp, row := hold.row, pend := hold.pend_ne, start := hold.start_lt, error := herr
      }, hmod, fun hcl => ?_⟩
      subst hcl
      have : b1 = true := by simpa using hb.symm
      exact (may_close_ok r b1 hmay).mp this

end Http1EngineRules

namespace Http1EngineRuns

set_option autoImplicit false

theorem interim_allowed_false {P : Usize} (r : connection.Rules P) (closes : Bool)
    (h : connection.Rules.interim_allowed r closes = ok true) :
    connection.Rules.interim_allowed r false = ok true := by
  obtain ⟨info, hold, hmod0, -⟩ := Http1EngineRules.interim_allowed_ok r closes h
  exact Http1EngineRules.interim_allowed_of_oldest r false info hold hmod0 (by simp)

end Http1EngineRuns
