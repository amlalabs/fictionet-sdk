import StackProofs.Top.Glue.PollEntryIpNativeMinMtuRuns
import StackProofs.Top.Glue.PollEntryIpTimeoutRuns

/-! An event of the evolved IP rule with no time of its own leaves the open reassemblies open. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerTop
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace StackGlue.Poll

variable {c₀ : Config}

/-- An event with no time of its own keeps an open reassembly that is unfinished and sound. -/
theorem ipEvolvedStep_untimed_keeps {st st' : IpEvolvedState} {e : IpEvolvedEv}
    {k : Key} {r : Reassembly}
    (hinv : IpLayerRuns.SpecInv st.q) (hs : IpEvolvedStep c₀ st e st')
    (hmem : (k, r) ∈ st.q.reasm) (hun : ¬ ∃ n z, Finished r n z) (hsound : IpLayerRuns.Sound r)
    (untimed : ipEvolvedTime c₀ e = none) :
    (k, r) ∈ st'.q.reasm := by
  have step {cfg : HostConfig} {ev : Whole.Ev} {q' : Whole.State}
      (none : (Whole.wholeAnyIds4 (.fixed cfg) ipChoices).time ev = none)
      (hst : Whole.Step cfg ipChoices { st.q with sent4 := [] } ev q') : (k, r) ∈ q'.reasm :=
    IpLayerRuns.step_keeps_entry (q := { st.q with sent4 := [] }) (t := r.deadline + 1) hinv hst
      hmem hun hsound (Nat.lt_succ_self _) (fun _ some' => by rw [none] at some'; cases some')
      (fun _ some' => by rw [none] at some'; cases some')
  cases e with
  | normal ev =>
    obtain ⟨⟨_, _, any, rfl⟩, -⟩ := hs
    by_cases hr : ev.Reconfig
    · rw [(Whole.HostStepAnyIds4.reconfig_frame any hr).1]; exact hmem
    · exact IpLayerRuns.hostStepAnyIds4_keeps_entry (t := r.deadline + 1) hinv any hr hmem hun hsound (Nat.lt_succ_self _)
        (fun _ timed => by cases untimed.symm.trans timed) fun _ timed => by cases untimed.symm.trans timed
  | routed ev _ _ _ =>
    obtain ⟨_, _, _, _, _, _, ⟨q', hst, rfl⟩, rfl⟩ := hs
    exact (step untimed hst :)
  | taken ev _ _ _ _ =>
    obtain ⟨_, _, _, _, _, _, _, ⟨q', hst, rfl⟩, rfl⟩ := hs
    exact (takenStep_untimed_keeps (q := { st.q with sent4 := [] }) hinv hst hmem hun hsound untimed :)
  | routedWrap4 _ _ _ _ _ => rw [(ipEvolvedStep_routedWrap4_frame_fields hs).2.2.2.2.1]; exact hmem
  | routedWrap6 _ _ _ => rw [(ipEvolvedStep_routedWrap6_frame_fields hs).2.2.2.2.1]; exact hmem
  | commit _ => obtain ⟨_, rfl⟩ := hs; exact hmem
  | setting _ => rw [(IpSettingStep.kept hs).reasm]; exact hmem
  | configuredOut _ _ => obtain ⟨_, _, _, _, _, _, rfl⟩ := hs; exact hmem
  | configuredOutUnsent _ _ => obtain ⟨_, _, _, _, rfl⟩ := hs; exact hmem
  | groupOut _ _ _ => obtain ⟨_, _, _, rfl⟩ := hs; exact hmem
  | groupOutUnsent _ _ _ => obtain ⟨_, _, rfl⟩ := hs; exact hmem
  | configuredExpire4 _ _ _ => cases untimed
  | configuredReconfig6 _ _ _ _ _ =>
    obtain ⟨_, _, _, _, hc⟩ := hs
    rcases hc with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> exact hmem

end StackGlue.Poll
