import SshRefines.Names
import SshRefines.Accounting

/-! # The clock

`tick_refines`: the `tick` input as a whole step. The clock moves on; an
unauthenticated connection past the authentication timeout is disconnected
(RFC 4252 section 4, reason 14); otherwise a key exchange starts when the
current keys are due for replacement (RFC 4253 section 9). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ssh

namespace SshRefines

open RingProofs View

variable {B N M A W : Type}

/-- The machine-integer bridge of a tick: the clock stays below 2^64. -/
def TickFits (a : SshSpec.State) (elapsed : Nat) : Prop := a.now + elapsed < 2 ^ 64

theorem no_more_auth_methods : u32 engine.NO_MORE_AUTH_METHODS = 14 := by
  simp only [engine.NO_MORE_AUTH_METHODS]; rfl

theorem tick_refines (bi : world.Bytes B) (wi : world.World W B N M)
    (ai : world.Accounts A B) (m : Model B N M A) (c : SshSpec.Config) (valid : c.Valid)
    (s : engine.Ssh B W A N M) (a : SshSpec.State) (r : Rel m c s a)
    (laws : Laws bi wi ai m c s.world) (draw : DrawFits a)
    (elapsed : Std.U64) (time : TickFits a elapsed.val) :
    StepRefines bi wi ai m c (.Tick elapsed) (.tick elapsed.val) s a := by
  have hv := r.view
  subst hv
  have wf := r.wf
  by_cases hc : s.closed
  · refine not_taken (by simp [step.Ssh.step, step.Ssh.on_tick, hc]) ?_
    rintro ⟨t, st⟩
    cases st
    simp_all [view]
  obtain ⟨i, hi, hiv⟩ := ok_of_spec (U64.add_spec (x := s.now) (y := elapsed)
    (by unfold TickFits at time; simp [view] at time; scalar_tac))
  let s1 := { s with now := i }
  have v1 : view m c s1 = { view m c s with now := (view m c s).now + elapsed.val } := by
    simp [s1, view, hiv]
  have wf1 : Wf s1 := { wf with caps := wf.caps.keep rfl rfl rfl rfl rfl rfl rfl rfl }
  have an := active_is_none_spec bi wi ai m c s1 laws
  have due := rekey_due_spec bi wi ai m c s1
  have draw1 : DrawFits (view m c s1) := by simpa [DrawFits, s1, view] using draw
  have teq : SshSpec.tick c (view m c s) elapsed.val =
      (if (SshSpec.activeService (view m c s1)).isNone &&
          decide (c.authTimeout ≤ (view m c s1).now) then
        SshSpec.disconnect (view m c s1) 14
      else if SshSpec.rekeyDue (view m c s1) && (view m c s1).exchange.isNone then
        SshSpec.beginExchange c (view m c s1) else view m c s1) := by
    rw [v1]; rfl
  have hnow : (view m c s1).now = i.val := rfl
  have spec_step : SshSpec.EngineStep c (view m c s) (.tick elapsed.val)
      (SshSpec.tick c (view m c s) elapsed.val) :=
    SshSpec.EngineStep.tick _ _ (live_of hc)
  have finish : ∀ s', engine.Ssh.tick bi wi ai s elapsed = ok s' → Wf s' →
      Keeps s s' → view m c s' = SshSpec.tick c (view m c s) elapsed.val →
      StepRefines bi wi ai m c (.Tick elapsed) (.tick elapsed.val) s (view m c s) := by
    intro s' h w k v
    refine taken (obs := .None) r (by simp [step.Ssh.step, step.Ssh.on_tick, hc, h]) w k.settings k.world ?_
    rw [v]
    simpa [observation, SshSpec.observe] using SshSpec.Transition.step _ _ _ valid spec_step
  have timeout : (s.settings.auth_timeout ≤ i) ↔ c.authTimeout ≤ i.val := by
    rw [r.agrees.authTimeout]; exact UScalar.le_equiv _ _
  -- The rekey branch, shared by both outcomes of the authentication test.
  have rest : ∃ s', (do
        let b1 ← engine.Ssh.rekey_due bi wi ai s1
        if b1 then
          if core.option.Option.is_none s.exchange then engine.Ssh.begin_exchange bi wi ai s1
          else ok s1
        else ok s1) = ok s' ∧ Wf s' ∧ Keeps s s' ∧
      view m c s' = (if SshSpec.rekeyDue (view m c s1) && (view m c s1).exchange.isNone then
        SshSpec.beginExchange c (view m c s1) else view m c s1) := by
    rw [due]
    by_cases hd : SshSpec.rekeyDue (view m c s1) = true ∧ s.exchange = none
    · obtain ⟨s', hb, w', k, v⟩ := begin_exchange_spec bi wi ai m c s1 wf1 laws draw1
        (by have := r.kexRoom (by simp [view]; exact hd.2); simpa [s1] using this)
      refine ⟨s', by simp [hd.1, hd.2, core.option.Option.is_none, hb], w',
        ⟨k.settings, k.world⟩, ?_⟩
      rw [v, ite_eq_left (by simp only [hd.1, Bool.true_and]; simp [s1, view, hd.2])]
    · refine ⟨s1, ?_, wf1, ⟨rfl, rfl⟩, ?_⟩
      · by_cases hr : SshSpec.rekeyDue (view m c s1) = true
        · have hx : s.exchange ≠ none := fun e => hd ⟨hr, e⟩
          cases hxs : s.exchange with
          | none => exact absurd hxs hx
          | some x => simp [hr, core.option.Option.is_none]
        · simp [hr]
      · by_cases hr : SshSpec.rekeyDue (view m c s1) = true
        · have hx : s.exchange ≠ none := fun e => hd ⟨hr, e⟩
          cases hxs : s.exchange with
          | none => exact absurd hxs hx
          | some x =>
            rw [ite_eq_right (by simp only [Bool.and_eq_true, not_and]; intro _; simp [s1, view, hxs])]
        · simp [hr]
  obtain ⟨sr, hr, wr, kr, vr⟩ := rest
  by_cases ha : (SshSpec.activeService (view m c s1)).isNone = true
  · by_cases ht : c.authTimeout ≤ i.val
    · obtain ⟨s', hd, w', k, v⟩ := disconnect_spec bi wi ai m c s1 wf1 laws
        (by have := (r.room (by simpa using hc)).output; simp [s1]; omega)
        (by have := (r.room (by simpa using hc)).notices; simpa [s1] using this)
        engine.NO_MORE_AUTH_METHODS
      apply finish s' ?_ w' ⟨k.settings, k.world⟩
      · rw [v, teq, no_more_auth_methods]; simp [ha, hnow, ht]
      · simp only [engine.Ssh.tick, hi, bind_ok]
        rw [show ({ s with now := i } : engine.Ssh B W A N M) = s1 from rfl, an]
        simp [ha, timeout.mpr ht, hd]
    · apply finish sr ?_ wr kr
      · rw [vr, teq]; simp [ha, hnow, ht]
      · simp only [engine.Ssh.tick, hi, bind_ok]
        rw [show ({ s with now := i } : engine.Ssh B W A N M) = s1 from rfl, an]
        have nt : ¬ (s.settings.auth_timeout ≤ i) := fun h => ht (timeout.mp h)
        simp only [ha, bind_ok, ↓reduceIte, nt]
        exact hr
  · have hf : (SshSpec.activeService (view m c s1)).isNone = false := by
      cases h : (SshSpec.activeService (view m c s1)).isNone <;> simp_all
    apply finish sr ?_ wr kr
    · rw [vr, teq]; simp [hf]
    · simp only [engine.Ssh.tick, hi, bind_ok]
      rw [show ({ s with now := i } : engine.Ssh B W A N M) = s1 from rfl, an]
      simp only [hf, bind_ok, Bool.false_eq_true, ↓reduceIte]
      exact hr

end SshRefines
