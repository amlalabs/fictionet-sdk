module
public import Http1Engine.Effect.Rules.Oldest
public import Http1Engine.Effect.Rules.MayClose
import all FictionetEngineHttp1.Groups.connection_Rules_tunnel_allowed
@[expose] public section

/-! # Effect lemma for `connection.Rules.tunnel_allowed` -/

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineLengthBody (bind_eq_ok bind_tc_eq_ok itree_bind_eq_ok ok_eq_ok)

namespace Http1EngineRules

set_option autoImplicit false

variable {P : Usize}

/-- Exact run relation of `connection.Rules.tunnel_allowed`. -/
inductive TunnelAllowedRun (r : connection.Rules P) (b : Bool) : Prop where
  | stopped (hsp : r.stop_processing = true) (hb : b = false)
  | noOldest (hsp : r.stop_processing = false) (ho : connection.Rules.oldest r = ok none) (hb : b = false)
  | notReady (hsp : r.stop_processing = false) (info : connection.Info)
      (ho : connection.Rules.oldest r = ok (some info))
      (hbad : (info.error.isSome || !info.received) = true) (hb : b = false)
  | checked (hsp : r.stop_processing = false) (info : connection.Info)
      (ho : connection.Rules.oldest r = ok (some info))
      (herr : info.error = none) (hrec : info.received = true)
      (hmay : connection.Rules.may_close r = ok b)

/-- Two-way effect lemma for `connection.Rules.tunnel_allowed`. -/
theorem tunnel_allowed_iff (r : connection.Rules P) (b : Bool) :
    connection.Rules.tunnel_allowed r = ok b ↔ TunnelAllowedRun r b := by
  unfold connection.Rules.tunnel_allowed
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
          exact .notReady hsp' info ho (by simp [he]) h
        | none =>
          cases hrec : info.received with
          | false =>
            simp [he, hrec, core.option.Option.is_some] at h
            exact .notReady hsp' info ho (by simp [hrec]) h
          | true =>
            simp [he, hrec, core.option.Option.is_some] at h
            exact .checked hsp' info ho he hrec h
  · intro h
    cases h with
    | stopped hsp hb => simp [hsp, hb]
    | noOldest hsp ho hb => simp only [hsp, Bool.false_eq_true, ↓reduceIte]; rw [ho]; simp [hb]
    | notReady hsp info ho hbad hb =>
      simp only [hsp, Bool.false_eq_true, ↓reduceIte]; rw [ho]; simp only [bind_ok]
      cases he : info.error <;> cases hrec : info.received <;> simp [he, hrec] at hbad
      all_goals simp [core.option.Option.is_some, hb]
    | checked hsp info ho herr hrec hmay =>
      simp only [hsp, Bool.false_eq_true, ↓reduceIte]; rw [ho]
      simp [herr, hrec, core.option.Option.is_some, hmay]

theorem tunnel_allowed_ok (r : connection.Rules P)
    (h : connection.Rules.tunnel_allowed r = ok true) :
    ∃ info, OldestOk r info ∧ r.errors.val = 0 := by
  cases (tunnel_allowed_iff r true).mp h with
  | stopped _ hb | noOldest _ _ hb | notReady _ _ _ _ hb => cases hb
  | checked hsp info ho herr hrec hmay =>
    rcases oldest_ok r (some info) ho with ⟨hc, -⟩ | ⟨info', hold⟩
    · cases hc
    · have heq := Option.some.inj hold.eq_some; subst heq
      exact ⟨info, {
        open_ := hsp, row := hold.row, pend := hold.pend_ne, start := hold.start_lt, error := herr
      }, (may_close_ok r true hmay).mp rfl⟩

end Http1EngineRules
