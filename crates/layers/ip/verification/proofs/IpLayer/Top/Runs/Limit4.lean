import IpLayer.Top.Runs.Routed
import IpLayer.Top.Runs.Setting
import IpLayer.Top.Runs.TakenStep

/-! # IP keeps the floor of an IPv4 path

A report of a smaller path is taken down to 552 octets, or to the MTU of the device if that is less, and no further
(`Whole.Pmtu4Cache.candidate`). So no run has an estimate below both (`ipNativeRoutedRuns_floor4`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip
open FictionetSpec.Ip FictionetSpec.Ip.Host
open Machines

set_option autoImplicit false

namespace IpLayerTop

/-- No estimate that `cache` holds of an IPv4 path is below 552 octets and the MTU `link` of the device. -/
def KeepsFloor4 (link : Nat) (cache : Whole.Pmtu4Cache) : Prop :=
  ∀ i tag mtu, cache.entry i = some (tag, mtu) → min link 552 ≤ mtu

section

variable {cache : Whole.Pmtu4Cache} {link : Nat} {destination : BitVec 32}

theorem KeepsFloor4.limit (held : KeepsFloor4 link cache) : min link 552 ≤ cache.limit link destination := by
  unfold Whole.Pmtu4Cache.limit
  split
  · exact Nat.min_le_left ..
  · split
    · rename_i tag mtu found
      have := held _ tag mtu found
      split <;> omega
    · exact Nat.min_le_left ..

private theorem KeepsFloor4.lower (held : KeepsFloor4 link cache) {mtu : Nat} :
    KeepsFloor4 link (cache.lower link destination mtu) := by
  have current := held.limit (destination := destination)
  unfold Whole.Pmtu4Cache.lower
  dsimp only
  split
  · intro i tag mtu' found
    dsimp only at found
    split at found
    · cases found
      unfold Whole.Pmtu4Cache.candidate
      split <;> omega
    · exact held i tag mtu' found
  · exact held

private theorem KeepsFloor4.learnAt (held : KeepsFloor4 link cache) {reported total header now : Nat} :
    KeepsFloor4 link (cache.learnAt link destination reported total header now) := by
  change KeepsFloor4 link (cache.learn link destination reported total header)
  unfold Whole.Pmtu4Cache.learn
  dsimp only
  split
  · exact held
  split
  · exact held.lower
  split
  · exact held.lower
  · exact held

end

private theorem wholeStep_floor4 {cfg : HostConfig} {q q' : Whole.State} {e : Whole.Ev}
    (step : Whole.Step cfg IpLayerHost.ipChoices q e q') (held : KeepsFloor4 cfg.mtu4 q.pmtu4) : KeepsFloor4 cfg.mtu4 q'.pmtu4 := by
  cases e with
  | pathTooBig =>
    obtain ⟨_, _, reported, rfl⟩ := step
    unfold Whole.PathReported at reported
    split at reported
    · exact reported.1 ▸ held
    · rw [reported.2]
      split
      · exact held.learnAt
      · exact held
  | age =>
    obtain ⟨-, -, rfl⟩ := step
    intro i tag mtu found
    dsimp only [Whole.Pmtu4Cache.keep] at found
    split at found
    · exact held i tag mtu found
    · cases found
  | releaseHeld => obtain ⟨-, _, _, _, _, _, -, -, -, same, rfl⟩ := step; exact same ▸ held
  | _ =>
    have same : q'.pmtu4 = q.pmtu4 := by
      simp only [Whole.Step, Whole.State.owe] at step
      repeat' (first | subst q' | (obtain ⟨_, step⟩ := step) | split at step | (rcases step with step | step))
      all_goals first | rfl | (rename_i branch; rw [branch.2])
    exact same ▸ held

private theorem takenStep_floor4 {wide cfg : HostConfig} {q q' : Whole.State} {e : Whole.Ev}
    (step : TakenStep wide cfg IpLayerHost.ipChoices q e q') (held : KeepsFloor4 wide.mtu4 q.pmtu4) :
    KeepsFloor4 wide.mtu4 q'.pmtu4 := by
  cases error : hasTakenRule e with
  | false => exact wholeStep_floor4 (takenStep_plain error step) held
  | true =>
    cases e with
    | reject6 _ _ _ _ owe | handBack6 _ _ _ _ owe => obtain ⟨_, rfl⟩ := step; cases owe <;> exact held
    | completeReasmReject6 => obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := step; exact held
    | refused => rw [Whole.Loses.frame step]; exact held
    | _ => cases error

theorem ipNativeRoutedStep_floor4 {c₀ : Config} {st st' : IpEvolvedState} {e : IpNativeRoutedEv}
    (step : IpNativeRoutedStep c₀ st e st') (held : KeepsFloor4 c₀.mtu.val st.q.pmtu4) :
    KeepsFloor4 c₀.mtu.val st'.q.pmtu4 := by
  cases e with
  | orderedExpire4 => obtain ⟨_, _, _, _, _, _, rfl⟩ := step; exact held
  | inHost _ ev =>
    obtain ⟨_, _, move, rfl⟩ := step.inside
    have step := move.step
    cases ev with
    | out | send4 | send4Refused | send6 | send6Refused => exact held
    | _ =>
      have same := congrArg Whole.State.pmtu4 move.first.1
      exact (takenStep_floor4 step (same.symm ▸ held :) :)
  | routedRedirect4 _ k =>
    cases k with
    | none => obtain ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩ := step; exact held
    | some _ =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := step
      exact held
  | evolved ev =>
    replace step := step.1
    cases ev with
    | normal ev =>
      obtain ⟨⟨_, q', host, rfl⟩, -⟩ := step
      by_cases settings : ev.Reconfig
      · have frame := Whole.HostStepAnyIds4.reconfig_frame host settings
        exact frame.2.2.2.2.2.2.2.2.2.2.2.1 ▸ held
      · obtain ⟨_, one, rfl⟩ := host
        exact (takenStep_floor4 (q := { st.q with sent4 := [] }) (one.taken settings) held :)
    | routed =>
      obtain ⟨_, _, _, _, _, _, ⟨_, one, rfl⟩, rfl⟩ := step
      exact (wholeStep_floor4 (q := { st.q with sent4 := [] }) one held :)
    | taken =>
      obtain ⟨_, _, _, _, _, _, _, ⟨_, one, rfl⟩, rfl⟩ := step
      exact (takenStep_floor4 (q := { st.q with sent4 := [] }) one held :)
    | routedWrap4 =>
      obtain ⟨_, _, _, _, _, _, _, rfl, _, _, _, _, ⟨_, ⟨_, one, rfl⟩, rfl⟩, rfl⟩ := step
      exact (wholeStep_floor4 (q := { st.q with sent4 := [], paths := _ }) one held :)
    | routedWrap6 =>
      obtain ⟨_, _, _, _, rfl, _, _, _, ⟨_, one, rfl⟩, rfl⟩ := step
      exact (wholeStep_floor4 (q := { st.q with paths := _ }) one held :)
    | commit => obtain ⟨_, rfl⟩ := step; exact held
    | setting ev =>
      cases ev with
      | anyIp => obtain ⟨_, rfl⟩ := step; exact held
      | group => obtain ⟨_, rfl⟩ := step; exact held
      | timeout => obtain ⟨_, rfl⟩ := IpSettingStep.timeout_iff.mp step; split <;> exact held
    | configuredOut => obtain ⟨_, _, _, _, _, _, rfl⟩ := step; exact held
    | configuredOutUnsent => obtain ⟨_, _, _, _, rfl⟩ := step; exact held
    | groupOut => obtain ⟨_, _, _, rfl⟩ := step; exact held
    | groupOutUnsent => obtain ⟨_, _, rfl⟩ := step; exact held
    | configuredExpire4 => obtain ⟨_, _, _, _, _, _, rfl⟩ := step; exact held
    | configuredReconfig6 =>
      obtain ⟨_, _, _, _, cases⟩ := step
      rcases cases with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> exact held

/-- **In every run** no estimate of an IPv4 path is below the floor. -/
theorem ipNativeRoutedRuns_floor4 {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128} {six₀ : StartSix}
    {log : List IpNativeRoutedEv} {st : IpEvolvedState}
    (runs : IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ log st) : KeepsFloor4 c₀.mtu.val st.q.pmtu4 := by
  induction runs with
  | nil start => rw [start.2.2.2.2.2.2.1.fields.pmtu4_empty]; exact fun _ _ _ found => nomatch found
  | snoc _ step ih => exact ipNativeRoutedStep_floor4 step ih

end IpLayerTop
