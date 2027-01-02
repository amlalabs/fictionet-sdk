import IpLayer.Lemmas.StepCounts
import IpLayer.Top.Runs.Routed

/-! # The rules keep the number of places for owed messages

No event writes `ring`, so along a run it is the start's (`routedRuns_ring`). -/

open fictionet_layer_ip
open FictionetSpec.Ip FictionetSpec.Ip.Host
open IpLayerHost IpLayerRuns

set_option autoImplicit false

namespace IpLayerTop

variable {c₀ : Config} {st st' : IpEvolvedState}

private theorem takenStep_ring {wide cfg : HostConfig} {q q' : Whole.State} {ev : Whole.Ev}
    (hs : TakenStep wide cfg ipChoices q ev q') : q'.ring = q.ring := by
  cases ev with
  | reject6 _ _ _ _ owe => obtain ⟨_, rfl⟩ := hs; cases owe <;> rfl
  | handBack6 _ _ _ _ owe => obtain ⟨_, rfl⟩ := hs; cases owe <;> rfl
  | completeReasmReject6 _ _ _ _ _ owe =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := hs; cases owe <;> rfl
  | refused => rw [Whole.Loses.frame hs]
  | _ => exact (step_counts (takenStep_plain rfl hs)).2

private theorem evolvedStep_ring {e : IpEvolvedEv} (hs : IpEvolvedStep c₀ st e st') : st'.q.ring = st.q.ring := by
  cases e with
  | normal _ => obtain ⟨⟨_, _, ⟨_, step, rfl⟩, rfl⟩, -⟩ := hs; exact (hostStep_counts step).2
  | routed _ _ _ _ => obtain ⟨_, _, _, _, _, _, ⟨_, step, rfl⟩, rfl⟩ := hs; exact (step_counts step).2
  | taken _ _ _ _ _ => obtain ⟨_, _, _, _, _, _, _, ⟨_, step, rfl⟩, rfl⟩ := hs; exact (takenStep_ring step :)
  | routedWrap4 _ _ _ _ _ =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, ⟨_, ⟨_, step, rfl⟩, rfl⟩, rfl⟩ := hs; exact (step_counts step).2
  | routedWrap6 _ _ _ _ =>
    obtain ⟨_, _, _, _, _, _, _, _, ⟨_, step, rfl⟩, rfl⟩ := hs; exact (step_counts step).2
  | commit _ => obtain ⟨_, rfl⟩ := hs; rfl
  | setting ev =>
    cases ev with
    | anyIp => obtain ⟨_, rfl⟩ := hs; rfl
    | group => obtain ⟨_, rfl⟩ := hs; rfl
    | timeout _ _ => obtain ⟨_, step, rfl⟩ := hs; exact (hostStep_counts step).2
  | configuredOut _ _ => obtain ⟨_, _, _, _, _, _, rfl⟩ := hs; rfl
  | configuredOutUnsent _ _ => obtain ⟨_, _, _, _, rfl⟩ := hs; rfl
  | groupOut _ _ _ => obtain ⟨_, _, _, rfl⟩ := hs; rfl
  | groupOutUnsent _ _ _ => obtain ⟨_, _, rfl⟩ := hs; rfl
  | configuredExpire4 _ _ _ => obtain ⟨_, _, _, _, _, _, rfl⟩ := hs; rfl
  | configuredReconfig6 _ _ _ _ _ =>
    obtain ⟨_, _, _, _, hc⟩ := hs
    rcases hc with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl

private theorem routedStep_ring {e : IpNativeRoutedEv} (hs : IpNativeRoutedStep c₀ st e st') :
    st'.q.ring = st.q.ring := by
  cases e with
  | evolved ev => exact evolvedStep_ring hs.1
  | orderedExpire4 _ _ _ => obtain ⟨_, _, _, _, _, _, rfl⟩ := hs; rfl
  | inHost => obtain ⟨_, _, move, rfl⟩ := hs.inside; exact (takenStep_ring move.step :)
  | routedRedirect4 _ k =>
    cases k with
    | none => obtain ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩ := hs; rfl
    | some _ => obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := hs; rfl

/-- **A run keeps `ring`** from its start. -/
theorem routedRuns_ring {P : IpEvolvedState → Prop} {l : List IpNativeRoutedEv}
    (runs : Machines.Rfc.Runs P (IpNativeRoutedStep c₀) l st) : ∃ st₀, P st₀ ∧ st.q.ring = st₀.q.ring := by
  induction runs with
  | nil start => exact ⟨_, start, rfl⟩
  | snoc _ step ih =>
    obtain ⟨st₀, start, same⟩ := ih
    exact ⟨st₀, start, (routedStep_ring step).trans same⟩

#print axioms routedRuns_ring

end IpLayerTop
