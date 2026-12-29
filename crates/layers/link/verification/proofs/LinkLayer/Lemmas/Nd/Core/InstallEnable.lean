import LinkLayer.Lemmas.Nd.Core.Lengths
import LinkLayer.Lemmas.Nd.Core.Schedule
import LinkLayer.Effect.Constants

/-! # `discovery.Link.install`: enabling IPv6 on the first address

`install_enable`: the enablement step of `install_spec` (RFC 4861 6.3.7: the
first Router Solicitation is delayed by a random 1 to 1000 ms).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_link
open LinkLayerState LinkLayerArp

set_option autoImplicit false

namespace LinkLayerNdCore

variable {lm : _root_.Link.Calls.LinkMemory}

attribute [local instance] LinkLayerNdCore.instDecidableEqOwnState_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqReach_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqSolicit_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqIsRouter_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqRouters_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqQueued_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqEnabled_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqConfirmed_linkLayer

theorem install_enable
    (s : lm.State)
    (s1 : lm.State)
    (hs1_due_b : dueBound s1)
    (hs1_med : s1.medium = .Ethernet)
    (hs1_rand : LinkEffect.Nd.StreamOk s1.nd.random) :
    ∃ s2 : lm.State,
          (∀ {α : Type} (K : Bool → lm.State → Result α),
            (do
              let (m_, ethernet) ← match s1.medium with | .Ethernet => ok (Medium.Ethernet, true) | .Ip => ok (Medium.Ip, false)
              let (e_, b1) ← match s1.nd.enabled with | .No => ok (nd.Enabled.No, true) | .Yes => ok (nd.Enabled.Yes, false)
              let self2 ← if ethernet && b1 then do
                  let i1 ← nd.MAX_RTR_SOLICITATION_DELAY_MS - 1#u64
                  let (i2, n) ← nd.Nd.draw lm.mem { s1.nd with enabled := .Yes, enabled_at := s.now } i1
                  let delay ← 1#u64 + i2
                  let i3 ← lift (core.num.U64.saturating_add s.now delay)
                  let i4 ← discovery.active_at i3
                  Link.schedule lm.mem { s1 with medium := m_, nd := { n with solicitations := 0#u8, solicit_at := i4, rs_delay := delay, last_rs := When.Never } } i4
                else ok { s1 with medium := m_, nd := { s1.nd with enabled := e_ } }
              K ethernet self2) = K true s2) ∧
          s2 = { s1 with
            nd := { s1.nd with
              enabled := .Yes, enabled_at := s2.nd.enabled_at, random := s2.nd.random,
              solicitations := s2.nd.solicitations, solicit_at := s2.nd.solicit_at,
              rs_delay := s2.nd.rs_delay, last_rs := s2.nd.last_rs }
            due := s2.due } ∧
          (match s1.nd.enabled with
           | .No => s2.nd.enabled_at = s.now ∧ s2.nd.solicitations = 0#u8 ∧
                    1 ≤ s2.nd.rs_delay.val ∧ s2.nd.rs_delay.val ≤ 1000 ∧ s2.nd.last_rs = .Never
           | .Yes => s2.nd.enabled_at = s1.nd.enabled_at ∧ s2.nd.solicitations = s1.nd.solicitations ∧
                     s2.nd.solicit_at = s1.nd.solicit_at ∧ s2.nd.rs_delay = s1.nd.rs_delay ∧ s2.nd.last_rs = s1.nd.last_rs) ∧
          s2.due.val ≤ s1.due.val ∧ s2.due.val ≤ s2.nd.solicit_at.val ∧
          (s1.nd.enabled = .No → s2.nd.solicit_at.val = activeAt (s2.nd.enabled_at.val + s2.nd.rs_delay.val)) ∧
          LinkEffect.Nd.StreamOk s2.nd.random := by
  cases hen : s1.nd.enabled with
  | No =>
    have h999 : nd.MAX_RTR_SOLICITATION_DELAY_MS - 1#u64 = ok 999#u64 := by
      simp [LinkEffect.max_rtr_solicitation_delay_ms_eq]; rfl
    obtain ⟨i2, random', hdraw, hrun⟩ := LinkEffect.Nd.draw_spec lm.mem
      { s1.nd with enabled := .Yes, enabled_at := s.now } 999#u64 hs1_rand
    have hi2le := hrun.le (by decide)
    have hdraw_nd : nd.Nd.draw lm.mem { s1.nd with enabled := .Yes, enabled_at := s.now } 999#u64 =
        ok (i2, { s1.nd with enabled := .Yes, enabled_at := s.now, random := random' }) := hdraw
    have hi2_le999 : i2.val ≤ 999 := by simpa using hi2le
    obtain ⟨delay, hdelay, hdelayv⟩ := LinkStationSend.ok_of_spec
      (U64.add_spec (x := 1#u64) (y := i2) (by have := u64_max_nat; have h1 : (1#u64).val = 1 := rfl; omega))
    have hdelay_val : delay.val = 1 + i2.val := by simpa using hdelayv
    obtain ⟨sol_at, hsol_at, hsol_atv, _⟩ := active_at_val (core.num.U64.saturating_add s.now delay)
    have hsol_act : sol_at.val = activeAt (s.now.val + delay.val) := by
      rw [hsol_atv, Library.u64_saturating_add_val]; unfold activeAt; have := u64_max_nat; omega
    let nd2 : lm.NdState := { s1.nd with
      enabled := .Yes, enabled_at := s.now, random := random',
      solicitations := 0#u8, solicit_at := sol_at, rs_delay := delay, last_rs := When.Never }
    let s2_pre : lm.State := { s1 with medium := .Ethernet, nd := nd2 }
    have hsch := schedule_spec s2_pre sol_at
    let s2 : lm.State := { s2_pre with due := if sol_at < s2_pre.due then sol_at else s2_pre.due }
    have hs2_due : s2.due.val = min s1.due.val sol_at.val := by
      change (if sol_at < s1.due then sol_at else s1.due).val = _
      by_cases h : sol_at < s1.due
      · rw [ite_eq_left_of_eq_true _ _ (eq_true h)]; have : sol_at.val < s1.due.val := h; omega
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h)]; have : s1.due.val ≤ sol_at.val := Nat.not_lt.mp h; omega
    refine ⟨s2, fun K => ?_, ?_, ⟨rfl, rfl, by dsimp only [s2, s2_pre, nd2]; omega, by dsimp only [s2, s2_pre, nd2]; omega, rfl⟩,
      by omega, by change s2.due.val ≤ sol_at.val; omega, fun _ => hsol_act, hrun.ok⟩
    · rw [hs1_med]; simp only [Std.bind_ok, uncurry_apply_pair, Bool.true_and, ↓reduceIte, h999, hdraw_nd, hdelay, lift, hsol_at]
      exact (congrArg (fun r => r >>= K true) hsch).trans (by simp [s2, s2_pre, nd2])
    · dsimp only [s2, s2_pre]; cases s1; simp at hs1_med; subst hs1_med; rfl
  | Yes =>
    have hs1_self : { s1 with medium := Medium.Ethernet, nd := { s1.nd with enabled := nd.Enabled.Yes } } = s1 := by
      rcases s1 with ⟨med, rl, dmtu, a, addrs, al, bc, bcc, bcl, nb, nbu, nbh, km, um, nds, ow, os, ol, ou, ous, oul, unot, nw, du, ad, dfr⟩
      simp only at hs1_med hen; subst hs1_med
      cases nds; simp only at hen; subst hen; rfl
    refine ⟨s1, fun K => ?_, ?_, ⟨rfl, rfl, rfl, rfl, rfl⟩, le_refl _, hs1_due_b.1, (fun h => by cases h), hs1_rand⟩
    · rw [hs1_med]; simp only [Std.bind_ok, uncurry_apply_pair, Bool.true_and, Bool.false_eq_true, ↓reduceIte, hs1_self]
    · rw [← hen]

end LinkLayerNdCore
