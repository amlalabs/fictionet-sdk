import StackProofs.Top.Glue.PollEntryIpNativeMinMtuRuns
import StackProofs.Top.Glue.PollEntryIpTimeoutRuns

/-! The open reassemblies through the events of the evolved IP rule, whatever their
timeouts: where each comes from, that an event keeps its lifetime, and that an event with no
time of its own leaves it open. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerTop
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace StackGlue.Poll

variable {c₀ : Config}

/-- A reassembly open after an event was open before it with the same first clock, or began
at the event's own time. -/
theorem ipEvolvedStep_opened {st st' : IpEvolvedState} {e : IpEvolvedEv}
    (hs : IpEvolvedStep c₀ st e st') {k : Key} {r : Reassembly} (hm : (k, r) ∈ st'.q.reasm) :
    (∃ old, (k, old) ∈ st.q.reasm ∧ old.first = r.first ∧ (old = r ∨ st.q.held = none)) ∨
      ipEvolvedTime c₀ e = some r.first := by
  have same (hre : st'.q.reasm = st.q.reasm) :
      (∃ old, (k, old) ∈ st.q.reasm ∧ old.first = r.first ∧ (old = r ∨ st.q.held = none)) ∨
        ipEvolvedTime c₀ e = some r.first := .inl ⟨r, hre ▸ hm, rfl, .inl rfl⟩
  cases e with
  | normal ev =>
    obtain ⟨q', hst, rfl⟩ := hs
    by_cases hr : ev.Reconfig
    · exact same (hst.reconfig_frame hr).1
    · exact step_opened ((Whole.hostStep_iff hr).1 hst) k r hm
  | routed ev _ _ _ => obtain ⟨_, _, _, _, q', hst, rfl⟩ := hs; exact step_opened hst k r hm
  | taken ev _ _ _ _ => obtain ⟨_, _, _, _, _, q', hst, rfl⟩ := hs; exact takenStep_opened hst k r hm
  | routedWrap4 _ _ _ _ _ => exact same (ipEvolvedStep_routedWrap4_frame_fields hs).2.2.2.2.1
  | routedWrap6 _ _ _ => exact same (ipEvolvedStep_routedWrap6_frame_fields hs).2.2.2.2.1
  | commit _ => obtain ⟨_, rfl⟩ := hs; exact same rfl
  | setting _ => exact same (IpSettingStep.kept hs).reasm
  | configuredOut _ _ => obtain ⟨_, _, _, _, _, rfl⟩ := hs; exact same rfl
  | configuredOutUnsent _ _ => obtain ⟨_, _, _, _, rfl⟩ := hs; exact same rfl
  | configuredExpire4 _ _ _ =>
    obtain ⟨_, _, _, _, _, _, rfl⟩ := hs
    exact .inl ⟨r, (List.mem_filter.mp hm).1, rfl, .inl rfl⟩
  | configuredReconfig6 _ _ _ _ _ =>
    obtain ⟨_, _, hc⟩ := hs
    rcases hc with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> exact same rfl

/-- An event with no time of its own keeps an open reassembly that is unfinished and sound. -/
theorem ipEvolvedStep_untimed_keeps {st st' : IpEvolvedState} {e : IpEvolvedEv}
    {k : Key} {r : Reassembly}
    (hinv : IpLayerRuns.SpecInv st.q) (hs : IpEvolvedStep c₀ st e st')
    (hmem : (k, r) ∈ st.q.reasm) (hun : ¬ ∃ n z, Finished r n z) (hsound : IpLayerRuns.Sound r)
    (untimed : ipEvolvedTime c₀ e = none) :
    (k, r) ∈ st'.q.reasm := by
  have step {cfg : HostConfig} {ev : Whole.Ev} {q' : Whole.State}
      (none : (Whole.whole (.fixed cfg) ipChoices).time ev = none)
      (hst : Whole.Step cfg ipChoices st.q ev q') : (k, r) ∈ q'.reasm :=
    IpLayerRuns.step_keeps_entry (t := r.first + FictionetSpec.Ip.Host.timeout cfg k + 1) hinv hst
      hmem hun hsound (Nat.lt_succ_self _) (fun _ some' => by rw [none] at some'; cases some')
      (fun _ some' => by rw [none] at some'; cases some')
  cases e with
  | normal ev =>
    obtain ⟨q', hst, rfl⟩ := hs
    by_cases hr : ev.Reconfig
    · rw [(hst.reconfig_frame hr).1]; exact hmem
    · exact step untimed ((Whole.hostStep_iff hr).1 hst)
  | routed ev _ _ _ => obtain ⟨_, _, _, _, q', hst, rfl⟩ := hs; exact step untimed hst
  | taken ev _ _ _ _ =>
    obtain ⟨_, _, _, _, _, q', hst, rfl⟩ := hs
    exact takenStep_untimed_keeps hinv hst hmem hun hsound untimed
  | routedWrap4 _ _ _ _ _ => rw [(ipEvolvedStep_routedWrap4_frame_fields hs).2.2.2.2.1]; exact hmem
  | routedWrap6 _ _ _ => rw [(ipEvolvedStep_routedWrap6_frame_fields hs).2.2.2.2.1]; exact hmem
  | commit _ => obtain ⟨_, rfl⟩ := hs; exact hmem
  | setting _ => rw [(IpSettingStep.kept hs).reasm]; exact hmem
  | configuredOut _ _ => obtain ⟨_, _, _, _, _, rfl⟩ := hs; exact hmem
  | configuredOutUnsent _ _ => obtain ⟨_, _, _, _, rfl⟩ := hs; exact hmem
  | configuredExpire4 _ _ _ => cases untimed
  | configuredReconfig6 _ _ _ _ _ =>
    obtain ⟨_, _, hc⟩ := hs
    rcases hc with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> exact hmem

/-- The same for the native rule. -/
theorem ipNativeEvolvedStep_opened {st st' : IpEvolvedState} {e : IpEvolvedEv}
    (hs : IpNativeEvolvedStep c₀ st e st') {k : Key} {r : Reassembly} (hm : (k, r) ∈ st'.q.reasm) :
    (∃ old, (k, old) ∈ st.q.reasm ∧ old.first = r.first ∧ (old = r ∨ st.q.held = none)) ∨
      ipEvolvedTime c₀ e = some r.first := by
  cases e with
  | configuredExpire4 _ _ _ =>
    obtain ⟨_, _, _, _, _, _, rfl⟩ := hs
    exact .inl ⟨r, (List.mem_filter.mp hm).1, rfl, .inl rfl⟩
  | normal _ | routed _ _ _ _ | taken _ _ _ _ _ | setting _ | routedWrap4 _ _ _ _ _ | routedWrap6 _ _ _ | commit _ | configuredOut _ _
  | configuredOutUnsent _ _ | configuredReconfig6 _ _ _ _ _ =>
    exact ipEvolvedStep_opened (native_step_to_evolved_of_non_expire4 (fun _ _ _ h => by cases h) hs) hm

theorem ipNativeEvolvedStep_untimed_keeps {st st' : IpEvolvedState} {e : IpEvolvedEv}
    {k : Key} {r : Reassembly}
    (hinv : IpLayerRuns.SpecInv st.q) (hs : IpNativeEvolvedStep c₀ st e st')
    (hmem : (k, r) ∈ st.q.reasm) (hun : ¬ ∃ n z, Finished r n z) (hsound : IpLayerRuns.Sound r)
    (untimed : ipEvolvedTime c₀ e = none) : (k, r) ∈ st'.q.reasm := by
  cases e with
  | configuredExpire4 _ _ _ => cases untimed
  | normal _ | routed _ _ _ _ | taken _ _ _ _ _ | setting _ | routedWrap4 _ _ _ _ _ | routedWrap6 _ _ _ | commit _ | configuredOut _ _
  | configuredOutUnsent _ _ | configuredReconfig6 _ _ _ _ _ =>
    exact ipEvolvedStep_untimed_keeps hinv
      (native_step_to_evolved_of_non_expire4 (fun _ _ _ h => by cases h) hs) hmem hun hsound untimed

/-- No event of the evolved rule sets a timeout, so each keeps the greatest. -/
theorem ipNativeEvolvedStep_greatest {st st' : IpEvolvedState} {e : IpEvolvedEv}
    (hs : IpNativeEvolvedStep c₀ st e st') : st'.greatestTimeout4 = st.greatestTimeout4 := by
  cases e with
  | normal _ => obtain ⟨_, _, rfl⟩ := hs; rfl
  | routed _ _ _ _ => obtain ⟨_, _, _, _, _, _, rfl⟩ := hs; rfl
  | taken _ _ _ _ _ => obtain ⟨_, _, _, _, _, _, _, rfl⟩ := hs; rfl
  | routedWrap4 _ _ _ _ _ _ =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hc⟩ := hs
    rcases hc with ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩ <;> rfl
  | routedWrap6 _ _ _ _ => obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := hs; rfl
  | commit _ => obtain ⟨_, rfl⟩ := hs; rfl
  | setting ev =>
    cases ev with
    | anyIp => obtain ⟨_, rfl⟩ := hs; rfl
    | group => obtain ⟨_, _, _, rfl⟩ := hs; rfl
  | configuredOut _ _ => obtain ⟨_, _, _, _, _, rfl⟩ := hs; rfl
  | configuredOutUnsent _ _ => obtain ⟨_, _, _, _, rfl⟩ := hs; rfl
  | configuredExpire4 _ _ _ => obtain ⟨_, _, _, _, _, _, rfl⟩ := hs; rfl
  | configuredReconfig6 _ _ _ _ _ =>
    obtain ⟨_, _, hc⟩ := hs
    rcases hc with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl

theorem ipNativeEvolvedStep_lifetime {st st' : IpEvolvedState} {e : IpEvolvedEv}
    (hs : IpNativeEvolvedStep c₀ st e st') (k : Key) (first : Nat) :
    st'.lifetime k first = st.lifetime k first := by
  obtain ⟨_, _, _, now, kept, _⟩ := ipNativeEvolvedStep_settings hs
  cases k <;> simp only [IpEvolvedState.lifetime, IpEvolvedState.timeoutOf, now, kept]

/-- A list that is not empty has an entry that is due first. -/
theorem min_deadline_entry (due : Key × Reassembly → Nat) :
    ∀ (l : List (Key × Reassembly)), l ≠ [] →
      ∃ e ∈ l, ∀ x ∈ l, due e ≤ due x
  | [], h => absurd rfl h
  | [a], _ => ⟨a, by simp, fun x hx => by simp at hx; subst hx; exact le_refl _⟩
  | a :: b :: rest, _ => by
    obtain ⟨m, hm, hmin⟩ := min_deadline_entry due (b :: rest) (by simp)
    by_cases hle : due a ≤ due m
    · refine ⟨a, by simp, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact le_refl _
      · exact le_trans hle (hmin x hx')
    · refine ⟨m, List.mem_cons_of_mem _ hm, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · omega
      · exact hmin x hx'

#print axioms ipNativeEvolvedStep_opened
#print axioms ipNativeEvolvedStep_untimed_keeps
#print axioms ipNativeEvolvedStep_lifetime

end StackGlue.Poll
