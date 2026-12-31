import StackProofs.Top.Glue.PollEntryIpConfiguredEvolvedSpec
import IpLayer.Top.Runs.EvolvedStep

/-! The runs of `ipEvolvedRfc` keep `SpecInv`, and what is overdue in them stays overdue. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerV6 IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host
open Machines Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

section EvolvedRunTheory

open scoped Classical

variable {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128} {six₀ : StartSix}

theorem ipEvolvedRuns_specInv {l : List IpEvolvedEv} {st : IpEvolvedState}
    (h : IpEvolvedRuns c₀ e4₀ g4 g6 six₀ l st) : IpLayerRuns.SpecInv st.q := by
  induction h with
  | nil hi => exact IpLayerRuns.specInv_init hi.2.2.2.2.2.2.1
  | snoc _ hs ih => exact ipEvolvedStep_specInv ih hs

/-- An event with a time of its own is no setting call, and leaves every setting as it was. -/
theorem ipEvolvedTime_not_setting {e : IpEvolvedEv} {t : Nat} (timed : ipEvolvedTime c₀ e = some t)
    (ev : IpSettingEv) : e ≠ .setting ev := fun same => by subst same; cases timed

theorem ipEvolved_overdue_mono {st st' : IpEvolvedState} {e : IpEvolvedEv} {t : Nat}
    (hs : IpEvolvedStep c₀ st e st')
    (ht : ipEvolvedTime c₀ e = none ∨ ipEvolvedTime c₀ e = some t) :
    st'.q.Overdue t → st.q.Overdue t := by
  intro hov
  cases e with
  | normal ev =>
    obtain ⟨⟨_, q', any, rfl⟩, -⟩ := hs
    by_cases hr : ev.Reconfig
    · exact ipEvolved_overdue_congr (s1 := { st with q := q' }) (s2 := st)
        (Whole.HostStepAnyIds4.reconfig_frame any hr).1 hov
    · obtain ⟨q₁, hst, rfl⟩ := any
      exact IpLayerRuns.overdue_mono (q := { st.q with sent4 := [] }) (q' := q₁) ((Whole.hostStep_iff hr).1 hst) ht hov
  | routed ev _ sg4 sg6 =>
    obtain ⟨_, _, _, _, _, _, ⟨q', hst, rfl⟩, rfl⟩ := hs
    exact IpLayerRuns.overdue_mono (q := { st.q with sent4 := [] }) (q' := q') hst ht hov
  | taken ev _ address sg4 sg6 =>
    obtain ⟨_, _, _, _, _, _, _, ⟨q', hst, rfl⟩, rfl⟩ := hs
    exact takenStep_overdue (q := { st.q with sent4 := [] }) (q' := q') hst ht hov
  | routedWrap4 _ _ _ _ _ =>
    exact ipEvolved_overdue_congr (ipEvolvedStep_routedWrap4_frame_fields hs).2.2.2.2.1 hov
  | routedWrap6 _ _ _ _ =>
    exact ipEvolved_overdue_congr (ipEvolvedStep_routedWrap6_frame_fields hs).2.2.2.2.1 hov
  | commit _ => obtain ⟨_, rfl⟩ := hs; exact ipEvolved_overdue_congr rfl hov
  | setting _ => exact ipEvolved_overdue_congr (IpSettingStep.kept hs).reasm hov
  | configuredOut _ _ => obtain ⟨_, _, _, _, _, _, rfl⟩ := hs; exact ipEvolved_overdue_congr rfl hov
  | configuredOutUnsent _ _ => obtain ⟨_, _, _, _, rfl⟩ := hs; exact ipEvolved_overdue_congr rfl hov
  | groupOut _ _ _ => obtain ⟨_, _, _, rfl⟩ := hs; exact ipEvolved_overdue_congr rfl hov
  | groupOutUnsent _ _ _ => obtain ⟨_, _, rfl⟩ := hs; exact ipEvolved_overdue_congr rfl hov
  | configuredExpire4 _ _ _ =>
    obtain ⟨_, _, _, _, _, _, rfl⟩ := hs
    obtain ⟨k, r, hm, hu, hl⟩ := hov
    exact ⟨k, r, (List.mem_filter.mp hm).1, hu, hl⟩
  | configuredReconfig6 _ _ _ _ _ =>
    obtain ⟨_, _, _, _, hc⟩ := hs
    rcases hc with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> exact ipEvolved_overdue_congr rfl hov

end EvolvedRunTheory

end StackGlue.Poll
