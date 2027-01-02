import IpLayer.Lemmas.Runs
import IpLayer.Top.Form.InsideMove
import IpLayer.Top.Form.Rfc
import IpLayer.Top.Runs.Setting
import IpLayer.Top.Runs.TakenState

/-! # IP goes by the last MTU that the link gave

The IPv6 packets that IP sends on the link are no longer than the link's MTU as IP was last told of it (`linkMtu6_told`). -/

open fictionet_layer_ip IpLayerHost
open FictionetSpec.Ip.Host Machines

set_option autoImplicit false

namespace IpLayerTop

variable {c₀ : Config} {st st' : IpEvolvedState}

/-- The link's parameters, where they come up. -/
def parametersIn : Whole.Below → Option StackBoundary.LinkParameters
  | .linkParameters l => some l
  | _ => none

/-- The MTU of the link after `told`, if it was `mtu`: that of the last parameters that IPv6 can use. -/
def linkMtuTold (mtu : Nat) (told : List Whole.Below) : Nat :=
  (told.filterMap parametersIn).foldl (fun mtu l => if 1280 ≤ l.linkMtu then l.linkMtu else mtu) mtu

theorem linkMtuTold_append (mtu : Nat) (told more : List Whole.Below) :
    linkMtuTold mtu (told ++ more) = linkMtuTold (linkMtuTold mtu told) more := by
  rw [linkMtuTold, List.filterMap_append, List.foldl_append]; rfl

/-- Parameters that all give the MTU it has leave it. -/
theorem linkMtuTold_same {mtu : Nat} {told : List Whole.Below} (same : ∀ l, .linkParameters l ∈ told → l.linkMtu = mtu) :
    linkMtuTold mtu told = mtu := by
  have same : ∀ l ∈ told.filterMap parametersIn, l.linkMtu = mtu := by
    intro l here
    obtain ⟨b, there, is⟩ := List.mem_filterMap.mp here
    cases b <;> cases is
    exact same _ there
  rw [linkMtuTold]
  generalize told.filterMap parametersIn = parts at same ⊢
  induction parts with
  | nil => rfl
  | cons l told ih => rw [List.foldl_cons, same l (.head _), ite_self]; exact ih fun l here => same l (.tail _ here)

/-- No message that the host loses answers the link's parameters. -/
theorem _root_.FictionetSpec.Ip.Host.Whole.Loses.no_parameters {cfg : HostConfig} {ch : Whole.Choices} {q q' : Whole.State}
    {lost : Whole.Lost} {no : Machines.Storage.Refusal} (loses : Whole.Loses cfg ch q no lost q') :
    (ipEvolvedBelow c₀ (.normal (.refused lost no))).filterMap parametersIn = [] := by
  cases lost with
  | answer b => cases b <;> first | rfl | exact loses.1.elim
  | _ => rfl

private theorem taken_linkMtu6 {wide cfg : HostConfig} {ch : Whole.Choices} {q q' : Whole.State} {ev : Whole.Ev}
    (quiet : ¬ ev.Reconfig) (step : TakenStep wide cfg ch q ev q') :
    q'.linkMtu6 = ((ipEvolvedBelow c₀ (.normal ev)).filterMap parametersIn).foldl (linkMtuAfter cfg.mtu6) q.linkMtu6 := by
  cases ev with
  | linkMtu | linkAddress | setGateway4 => exact (quiet trivial).elim
  | reject6 _ _ _ _ owe | handBack6 _ _ _ _ owe => obtain ⟨-, rfl⟩ := step; cases owe <;> rfl
  | completeReasmReject6 _ _ _ _ _ owe =>
    obtain ⟨_, _, _, _, _, -, -, -, -, -, -, -, -, -, -, rfl⟩ := step
    cases owe <;> rfl
  | refused => rw [Whole.Loses.no_parameters step, Whole.Loses.frame step]; rfl
  | _ => simp only [TakenStep] at step; exact IpLayerRuns.step_linkMtu_frame step fun _ => (nomatch ·)

private theorem hostStep_linkMtu6 {H : Whole.Hosts} {ch : Whole.Choices} {q q' : Whole.State} {ev : Whole.Ev}
    (quiet : ¬ ev.SetsHost) (step : Whole.HostStep H ch q ev q') :
    q'.linkMtu6 =
      ((ipEvolvedBelow c₀ (.normal ev)).filterMap parametersIn).foldl (linkMtuAfter (H.now q).mtu6) q.linkMtu6 := by
  by_cases reports : ev.Reconfig
  · cases ev with
    | linkMtu l => rcases step with ⟨-, rfl⟩ | ⟨-, _, _, rfl⟩ <;> rfl
    | linkAddress r => rcases step with ⟨-, rfl⟩ | ⟨-, _, _, rfl⟩ <;> rfl
    | setGateway4 => exact (quiet trivial).elim
    | _ => exact reports.elim
  · exact taken_linkMtu6 reports (step.taken reports)

/-- **Only the link's parameters change it.** -/
theorem IpNativeRoutedStep.linkMtu6 {e : IpNativeRoutedEv} (step : IpNativeRoutedStep c₀ st e st') :
    st'.q.linkMtu6 =
      ((ipNativeRoutedBelow c₀ e).filterMap parametersIn).foldl (linkMtuAfter (st.hostConfig c₀).mtu6) st.q.linkMtu6 := by
  cases e with
  | evolved e =>
    obtain ⟨step, -⟩ := step
    cases e with
    | normal e =>
      obtain ⟨⟨quiet, _, ⟨_, ran, rfl⟩, rfl⟩, -⟩ := step
      exact (hostStep_linkMtu6 (quiet ·.ownArm) ran :)
    | routed e =>
      obtain ⟨-, quiet, -, -, -, _, ⟨_, ran, rfl⟩, rfl⟩ := step
      exact (taken_linkMtu6 quiet (takenStep_of_step ran) :)
    | taken e =>
      obtain ⟨-, quiet, -, -, -, -, _, ⟨_, ran, rfl⟩, rfl⟩ := step
      exact (taken_linkMtu6 quiet ran :)
    | routedWrap4 =>
      obtain ⟨_, _, _, _, _, _, _, rfl, -, -, -, -, ⟨_, ⟨_, ran, rfl⟩, rfl⟩, rfl⟩ := step
      exact (IpLayerRuns.step_linkMtu_frame ran fun _ => (nomatch ·) :)
    | routedWrap6 =>
      obtain ⟨_, _, _, _, rfl, -, -, -, ⟨_, ran, rfl⟩, rfl⟩ := step
      exact (IpLayerRuns.step_linkMtu_frame ran fun _ => (nomatch ·) :)
    | configuredReconfig6 => obtain ⟨-, -, -, -, ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩⟩ := step <;> rfl
    | commit => obtain ⟨-, rfl⟩ := step; rfl
    | setting e => exact (IpSettingStep.kept step).linkMtu6
    | configuredOut => obtain ⟨_, -, -, -, -, -, rfl⟩ := step; rfl
    | configuredOutUnsent => obtain ⟨_, -, -, -, rfl⟩ := step; rfl
    | groupOut => obtain ⟨_, _, _, _, _, rfl⟩ := step; rfl
    | groupOutUnsent => obtain ⟨_, _, rfl⟩ := step; rfl
    | configuredExpire4 => obtain ⟨_, -, -, -, -, -, rfl⟩ := step; rfl
  | orderedExpire4 => obtain ⟨_, -, -, -, -, -, rfl⟩ := step; rfl
  | routedRedirect4 _ k => cases k with
    | none => obtain ⟨-, -, -, -, -, _, _, -, -, -, rfl⟩ := step; rfl
    | some => obtain ⟨_, _, _, _, _, _, _, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, rfl⟩ := step; rfl
  | inHost => obtain ⟨_, _, -, rfl⟩ := step.inside; rfl

private theorem told_capped (cap : Nat) : ∀ (told : List StackBoundary.LinkParameters) (known : Option Nat) (mtu : Nat),
    known.getD cap = min mtu cap →
      (told.foldl (linkMtuAfter cap) known).getD cap =
        min (told.foldl (fun mtu l => if 1280 ≤ l.linkMtu then l.linkMtu else mtu) mtu) cap
  | [], _, _, same => same
  | l :: told, _, _, same => told_capped cap told _ _ (by simp only [linkMtuAfter]; split <;> [rfl; exact same])

/-- **The link's MTU that IP goes by** is the last one it was told of, or its own if that is smaller. -/
theorem linkMtu6_told {e4₀ : List Cidr4} {g4 : List Aeneas.Std.U32} {g6 : List Aeneas.Std.U128} {six₀ : StartSix}
    {l : List IpNativeRoutedEv} (runs : IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ l st) :
    (st.q.cfg6 (st.hostConfig c₀)).mtu6 = min (linkMtuTold c₀.mtu.val (l.flatMap (ipNativeRoutedBelow c₀))) c₀.mtu.val := by
  have folded : st.q.linkMtu6 =
      ((l.flatMap (ipNativeRoutedBelow c₀)).filterMap parametersIn).foldl (linkMtuAfter c₀.mtu.val) none := by
    induction runs with
    | nil start => exact start.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2
    | snoc _ step ih => rw [step.linkMtu6, ih]; simp [IpEvolvedState.hostConfig]; rfl
  change st.q.linkMtu6.getD c₀.mtu.val = _
  rw [folded]
  exact told_capped _ _ _ _ (Nat.min_self _).symm

#print axioms IpNativeRoutedStep.linkMtu6
#print axioms linkMtu6_told

end IpLayerTop
