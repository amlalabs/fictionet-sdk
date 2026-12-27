module
public import Http1Engine.Effect.Rules.Oldest
public import Http1Engine.Effect.Rules.MayClose
import all FictionetEngineHttp1.Groups.connection_Rules_upgrade_allowed
@[expose] public section

/-! # Effect lemma for `connection.Rules.upgrade_allowed` -/

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineLengthBody (bind_eq_ok bind_tc_eq_ok itree_bind_eq_ok ok_eq_ok)

namespace Http1EngineRules

set_option autoImplicit false

variable {P : Usize}

/-- Exact run relation of `connection.Rules.upgrade_allowed`. -/
inductive UpgradeAllowedRun (r : connection.Rules P) (b : Bool) : Prop where
  | stopped (hsp : r.stop_processing = true) (hb : b = false)
  | noOldest (hsp : r.stop_processing = false) (ho : connection.Rules.oldest r = ok none) (hb : b = false)
  | badRow (hsp : r.stop_processing = false) (info : connection.Info)
      (ho : connection.Rules.oldest r = ok (some info))
      (hbad : (((core.option.Option.is_some info.error || !info.received) || !info.traits.modern) || !info.upgrade) = true)
      (hb : b = false)
  | needs100 (hsp : r.stop_processing = false) (info : connection.Info)
      (ho : connection.Rules.oldest r = ok (some info))
      (herr : info.error = none) (hrec : info.received = true)
      (hmod : info.traits.modern = true) (hup : info.upgrade = true)
      (hexp : info.expect.expects = true) (hns : info.expect.sent100 = false) (hb : b = false)
  | checked (hsp : r.stop_processing = false) (info : connection.Info)
      (ho : connection.Rules.oldest r = ok (some info))
      (herr : info.error = none) (hrec : info.received = true)
      (hmod : info.traits.modern = true) (hup : info.upgrade = true)
      (hsent : info.expect.expects = true → info.expect.sent100 = true)
      (hmay : connection.Rules.may_close r = ok b)

/-- Two-way effect lemma for `connection.Rules.upgrade_allowed`. -/
theorem upgrade_allowed_iff (r : connection.Rules P) (b : Bool) :
    connection.Rules.upgrade_allowed r = ok b ↔ UpgradeAllowedRun r b := by
  unfold connection.Rules.upgrade_allowed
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
          exact .badRow hsp' info ho (by simp [he, core.option.Option.is_some]) h
        | none =>
          cases hrec : info.received with
          | false =>
            simp [he, hrec, core.option.Option.is_some] at h
            exact .badRow hsp' info ho (by simp [he, hrec, core.option.Option.is_some]) h
          | true =>
            cases hm : info.traits.modern with
            | false =>
              simp [he, hrec, hm, core.option.Option.is_some] at h
              exact .badRow hsp' info ho (by simp [he, hrec, hm, core.option.Option.is_some]) h
            | true =>
              cases hu : info.upgrade with
              | false =>
                simp [he, hrec, hm, hu, core.option.Option.is_some] at h
                exact .badRow hsp' info ho (by simp [he, hrec, hm, hu, core.option.Option.is_some]) h
              | true =>
                cases hex : info.expect.expects with
                | false =>
                  simp [he, hrec, hm, hu, hex, core.option.Option.is_some] at h
                  exact .checked hsp' info ho he hrec hm hu (fun hc => by rw [hex] at hc; cases hc) h
                | true =>
                  cases h100 : info.expect.sent100 with
                  | false =>
                    simp [he, hrec, hm, hu, hex, h100, core.option.Option.is_some] at h
                    exact .needs100 hsp' info ho he hrec hm hu hex h100 h
                  | true =>
                    simp [he, hrec, hm, hu, hex, h100, core.option.Option.is_some] at h
                    exact .checked hsp' info ho he hrec hm hu (fun _ => h100) h
  · intro h
    cases h with
    | stopped hsp hb => simp [hsp, hb]
    | noOldest hsp ho hb => simp only [hsp, Bool.false_eq_true, ↓reduceIte]; rw [ho]; simp [hb]
    | badRow hsp info ho hbad hb =>
      simp only [hsp, Bool.false_eq_true, ↓reduceIte]; rw [ho]; simp only [bind_ok]
      cases he : info.error <;> cases hrec : info.received <;>
        cases hm : info.traits.modern <;> cases hu : info.upgrade <;>
        simp [he, hrec, hm, hu, core.option.Option.is_some] at hbad ⊢ <;> simp [hb]
    | needs100 hsp info ho herr hrec hmod hup hexp hns hb =>
      simp only [hsp, Bool.false_eq_true, ↓reduceIte]; rw [ho]
      simp [herr, core.option.Option.is_some, hrec, hmod, hup, hexp, hns, hb]
    | checked hsp info ho herr hrec hmod hup hsent hmay =>
      simp only [hsp, Bool.false_eq_true, ↓reduceIte]; rw [ho]
      cases hex : info.expect.expects with
      | false => simp [herr, core.option.Option.is_some, hrec, hmod, hup, hex, hmay]
      | true => simp [herr, core.option.Option.is_some, hrec, hmod, hup, hex, hsent hex, hmay]

/-- Postcondition of `connection.Rules.upgrade_allowed`. -/
structure UpgradeAllowedPost (r : connection.Rules P) (info : connection.Info) : Prop where
  oldest : OldestOk r info
  modern : info.traits.modern = true
  upgrade : info.upgrade = true
  sent100 : info.expect.expects = true → info.expect.sent100 = true
  no_errors : r.errors.val = 0

theorem upgrade_allowed_ok (r : connection.Rules P)
    (h : connection.Rules.upgrade_allowed r = ok true) :
    ∃ info, UpgradeAllowedPost r info := by
  cases (upgrade_allowed_iff r true).mp h with
  | stopped _ hb | noOldest _ _ hb | badRow _ _ _ _ hb | needs100 _ _ _ _ _ _ _ _ _ hb => cases hb
  | checked hsp info ho herr hrec hmod hup hsent hmay =>
    rcases oldest_ok r (some info) ho with ⟨hc, -⟩ | ⟨info', hold⟩
    · cases hc
    · have heq := Option.some.inj hold.eq_some; subst heq
      exact ⟨info, {
        oldest := {
          open_ := hsp, row := hold.row, pend := hold.pend_ne, start := hold.start_lt, error := herr
        }
        modern := hmod, upgrade := hup, sent100 := hsent
        no_errors := (may_close_ok r true hmay).mp rfl
      }⟩

end Http1EngineRules
