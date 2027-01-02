import IpLayer.Top.Rfc.LossesRefused
import IpLayer.Top.Runs.Routed
import StackProofs.Acceptance.ControlArrivals

/-! # What a run of IP's rules adds to the refusals

Only the loss of a message adds one (`routedRuns_refused`). -/

open Aeneas Aeneas.Std
open fictionet_layer_ip IpLayerHost IpLayerTop
open FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace StackAccept

variable {c₀ : Config} {st st' : IpEvolvedState}

private theorem takenStep_refused {wide cfg : HostConfig} {q q' : State} {ev : Ev} (step : TakenStep wide cfg ipChoices q ev q') :
    q'.refused = q.refused ++ ev.refusal.toList := by
  cases ev with
  | reject6 _ _ _ _ owe => obtain ⟨_, rfl⟩ := step; cases owe <;> exact (List.append_nil _).symm
  | handBack6 _ _ _ _ owe => obtain ⟨_, rfl⟩ := step; cases owe <;> exact (List.append_nil _).symm
  | completeReasmReject6 _ _ _ _ _ owe =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := step; cases owe <;> exact (List.append_nil _).symm
  | refused => rw [Loses.frame step]; rfl
  | _ => exact (step_refused (takenStep_plain rfl step)).trans (List.append_nil _).symm

private theorem plainStep_refused {cfg : HostConfig} {q q' : State} {ev : Ev} (step : Step cfg ipChoices q ev q') :
    q'.refused = q.refused ++ ev.refusal.toList := by
  rw [step_refused step]
  cases ev <;> first | exact (List.append_nil _).symm | exact step.elim

private theorem evolvedStep_refused {e : IpEvolvedEv} (step : IpEvolvedStep c₀ st e st') :
    st'.q.refused = st.q.refused ++ (refusalOf (.evolved e)).toList := by
  cases e with
  | normal => obtain ⟨⟨_, _, ⟨_, step, rfl⟩, rfl⟩, -⟩ := step; exact (step.refused :)
  | routed => obtain ⟨_, _, _, _, _, _, ⟨_, step, rfl⟩, rfl⟩ := step; exact (plainStep_refused step :)
  | taken => obtain ⟨_, _, _, _, _, _, _, ⟨_, step, rfl⟩, rfl⟩ := step; exact (takenStep_refused step :)
  | routedWrap4 =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, ⟨_, ⟨_, step, rfl⟩, rfl⟩, rfl⟩ := step
    exact (plainStep_refused step :)
  | routedWrap6 => obtain ⟨_, _, _, _, _, _, _, _, ⟨_, step, rfl⟩, rfl⟩ := step; exact (plainStep_refused step :)
  | setting ev =>
    cases ev with
    | anyIp => obtain ⟨_, rfl⟩ := step; exact (List.append_nil _).symm
    | group => obtain ⟨_, rfl⟩ := step; exact (List.append_nil _).symm
    | timeout => obtain ⟨_, step, rfl⟩ := step; exact (step.refused :)
  | configuredReconfig6 =>
    obtain ⟨_, _, _, _, ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩⟩ := step <;> exact (List.append_nil _).symm
  | commit => obtain ⟨_, rfl⟩ := step; exact (List.append_nil _).symm
  | configuredOut => obtain ⟨_, _, _, _, _, _, rfl⟩ := step; exact (List.append_nil _).symm
  | configuredOutUnsent => obtain ⟨_, _, _, _, rfl⟩ := step; exact (List.append_nil _).symm
  | groupOut => obtain ⟨_, _, _, rfl⟩ := step; exact (List.append_nil _).symm
  | groupOutUnsent => obtain ⟨_, _, rfl⟩ := step; exact (List.append_nil _).symm
  | configuredExpire4 => obtain ⟨_, _, _, _, _, _, rfl⟩ := step; exact (List.append_nil _).symm

private theorem routedStep_refused {e : IpNativeRoutedEv} (step : IpNativeRoutedStep c₀ st e st') :
    st'.q.refused = st.q.refused ++ (refusalOf e).toList := by
  cases e with
  | evolved => exact evolvedStep_refused step.1
  | orderedExpire4 => obtain ⟨_, _, _, _, _, _, rfl⟩ := step; exact (List.append_nil _).symm
  | inHost => obtain ⟨_, _, move, rfl⟩ := step.inside; exact (takenStep_refused move.step :)
  | routedRedirect4 _ k =>
    cases k with
    | none => obtain ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩ := step; exact (List.append_nil _).symm
    | some =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := step
      exact (List.append_nil _).symm

/-- After a run the refusals are those of its start, and then those of the messages lost in it. -/
theorem routedRuns_refused {P : IpEvolvedState → Prop} {l : List IpNativeRoutedEv}
    (runs : Machines.Rfc.Runs P (IpNativeRoutedStep c₀) l st) :
    ∃ st₀, P st₀ ∧ st.q.refused = st₀.q.refused ++ l.filterMap refusalOf := by
  induction runs with
  | nil start => exact ⟨_, start, (List.append_nil _).symm⟩
  | @snoc _ _ _ e _ step ih =>
    obtain ⟨st₀, start, same⟩ := ih
    refine ⟨st₀, start, ?_⟩
    rw [routedStep_refused step, same, List.filterMap_append, List.append_assoc]
    cases kind : refusalOf e <;> simp [kind]

end StackAccept
