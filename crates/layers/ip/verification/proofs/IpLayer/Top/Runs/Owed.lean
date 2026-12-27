import IpLayer.Lemmas.Revalidate
import IpLayer.Top.Runs.Routed
import IpLayer.Top.Runs.Setting
import IpLayer.Top.Runs.TakenStep

/-! The owed messages a log makes and the ones it sends. One event sends only the head of the
owed queue, and what stays owed is what was owed or is made by this event. -/

open Aeneas.Std
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open fictionet_layer_ip

set_option autoImplicit false

namespace IpLayerTop

/-- The messages a host event adds to the owed queue. -/
def owedMadeBy : Whole.Ev → List StackBoundary.Frame
  | .icmp4 _ _ _ _ _ owe | .icmp6 _ _ _ _ _ owe | .handBack4 _ _ _ _ owe
  | .completeReasmIcmp4 _ _ _ _ _ _ owe | .completeReasmIcmp6 _ _ _ _ _ _ owe
  | .expireReasm4 _ _ owe => owe
  | .reject6 _ _ _ _ owe | .handBack6 _ _ _ _ owe | .completeReasmReject6 _ _ _ _ _ owe
  | .expireReasm6 _ _ owe => owe.toList
  | _ => []

/-- The owed messages a host event sends. -/
def owedSentBy : Whole.Ev → List StackBoundary.Frame
  | .out _ f => [f]
  | _ => []

/-- The messages a native event adds to the owed queue. -/
def owedMade : IpNativeRoutedEv → List StackBoundary.Frame
  | .evolved (.normal ev) | .evolved (.routed ev _ _ _) | .evolved (.routedWrap4 ev _ _ _ _)
  | .evolved (.routedWrap6 ev _ _ _) | .evolved (.taken ev _ _ _ _) => owedMadeBy ev
  | .evolved (.setting (.group change)) => change.born.toList
  | .evolved (.configuredExpire4 _ _ owe) | .orderedExpire4 _ _ owe => owe
  | _ => []

/-- The owed messages a native event sends. -/
def owedSent : IpNativeRoutedEv → List StackBoundary.Frame
  | .evolved (.normal ev) | .evolved (.routed ev _ _ _) | .evolved (.routedWrap4 ev _ _ _ _)
  | .evolved (.routedWrap6 ev _ _ _) | .evolved (.taken ev _ _ _ _) => owedSentBy ev
  | .evolved (.configuredOut _ f) => [f]
  | _ => []

/-- What a message keeps from when it is made until it leaves: its octets and
its Type of Service. A Redirect or a new IPv6 router can give it a new hop
while it waits. -/
def owedWire (f : StackBoundary.Frame) : List UInt8 × Nat := (f.bytes, f.tos)

theorem forall2_owedWire {P : StackBoundary.Frame → StackBoundary.Frame → Prop}
    {owed owed' : List StackBoundary.Frame}
    (same : List.Forall₂ (fun f f' => f'.bytes = f.bytes ∧ f'.tos = f.tos ∧ P f f') owed owed') :
    owed'.map owedWire = owed.map owedWire := by
  induction same with
  | nil => rfl
  | cons head _ ih => simp [owedWire, head.1, head.2.1, ih]

theorem revalidated6_owedWire {cfg : HostConfig} {st : HostPaths} {owed owed' : List StackBoundary.Frame}
    (kept : Whole.Revalidated6 cfg st owed owed') :
    (owed'.map owedWire).Sublist (owed.map owedWire) := by
  induction kept with
  | nil => exact .slnil
  | keep4 _ _ ih => exact ih.cons_cons _
  | keep6 _ _ _ _ _ ih => exact ih.cons_cons _
  | drop6 _ _ _ ih => exact ih.cons _

theorem revalidated4_owedWire {cfg : HostConfig} {st : HostPaths} {owed owed' : List StackBoundary.Frame}
    (kept : Whole.Revalidated4 cfg st owed owed') :
    (owed'.map owedWire).Sublist (owed.map owedWire) := by
  induction kept with
  | nil => exact .slnil
  | keep6 _ _ ih => exact ih.cons_cons _
  | keep4 _ _ _ _ ih => exact ih.cons_cons _
  | drop4 _ _ _ ih => exact ih.cons _

theorem filterMap_owedWire {keep : StackBoundary.Frame → Option StackBoundary.Frame}
    (same : ∀ f f', keep f = some f' → owedWire f' = owedWire f) (owed : List StackBoundary.Frame) :
    ((owed.filterMap keep).map owedWire).Sublist (owed.map owedWire) := by
  induction owed with
  | nil => exact .slnil
  | cons f rest ih =>
    cases kept : keep f with
    | none => rw [List.filterMap_cons_none kept]; exact ih.cons _
    | some f' =>
      rw [List.filterMap_cons_some kept, List.map_cons, List.map_cons, same f f' kept]
      exact ih.cons_cons _

theorem IpGroupCall.state_owed (change : IpGroupCall) (st : IpEvolvedState) :
    (change.state st).q.owed = st.q.owed ++ (change.bornIn st).toList := by
  simp only [IpGroupCall.state, IpGroupCall.bornIn]
  split <;> rfl

theorem wholeStep_owed {cfg : HostConfig} {ch : Choices} {q q' : Whole.State} {ev : Whole.Ev}
    (step : Whole.Step cfg ch q ev q') :
    ((owedSentBy ev ++ q'.owed).map owedWire).Sublist ((q.owed ++ owedMadeBy ev).map owedWire) := by
  cases ev with
  | icmp4 =>
    obtain ⟨_, _, _, _, owed', _, moved, rfl⟩ := step
    simp [owedSentBy, owedMadeBy, forall2_owedWire moved]
  | completeReasmIcmp4 =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, owed', _, moved, rfl⟩ := step
    simp [owedSentBy, owedMadeBy, forall2_owedWire moved]
  | out =>
    obtain ⟨rest, _, queue, _, _, _, _, after⟩ := step
    simp only [owedSentBy, owedMadeBy, queue]
    split at after
    · subst after; simp
    · obtain ⟨_, _, _, rfl⟩ := after; simp
  | outUnsent =>
    obtain ⟨rest, queue, _, rfl⟩ := step
    simp [owedSentBy, owedMadeBy, queue]
  | outTooBig =>
    obtain ⟨rest, queue, _, _, rfl⟩ := step
    simp [owedSentBy, owedMadeBy, queue]
  | linkUnreachable =>
    obtain ⟨_, _, rfl⟩ := step
    simp only [owedSentBy, owedMadeBy, List.nil_append, List.append_nil]
    exact List.filter_sublist.map _
  | _ =>
    simp only [Whole.Step, Whole.Aged, Whole.Queued6] at step
    grind [owedSentBy, owedMadeBy, Whole.State.owe]

theorem hostStep_owed {H : Whole.Hosts} {ch : Choices} {q q' : Whole.State} {ev : Whole.Ev}
    (step : Whole.HostStepAnyIds4 H ch q ev q') :
    ((owedSentBy ev ++ q'.owed).map owedWire).Sublist ((q.owed ++ owedMadeBy ev).map owedWire) := by
  obtain ⟨q₁, step, rfl⟩ := step
  have kept : ((owedSentBy ev ++ q₁.owed).map owedWire).Sublist
      ((({ q with sent4 := [] } : Whole.State).owed ++ owedMadeBy ev).map owedWire) := by
    by_cases settings : ev.Reconfig
    · cases ev with
      | linkMtu =>
        rcases step with ⟨_, rfl⟩ | ⟨_, owed', kept, rfl⟩
        · simp [owedSentBy, owedMadeBy]
        · simpa [owedSentBy, owedMadeBy] using revalidated6_owedWire kept
      | linkAddress =>
        rcases step with ⟨_, rfl⟩ | ⟨_, owed', kept, rfl⟩
        · simp [owedSentBy, owedMadeBy]
        · simpa [owedSentBy, owedMadeBy] using revalidated6_owedWire kept
      | setGateway4 =>
        obtain ⟨_, owed', _, kept, rfl⟩ := step
        simpa [owedSentBy, owedMadeBy] using revalidated4_owedWire kept
      | _ => simp [Whole.Ev.Reconfig] at settings
    · exact wholeStep_owed ((Whole.hostStep_iff settings).1 step)
  exact kept

/-- The check of a configuration keeps the octets and the service type of an owed message. -/
theorem recheckBoth_owedWire {view : IpAdmissionView} {clock : U64} {f f' : StackBoundary.Frame}
    (kept : view.recheckBoth clock f = some f') : owedWire f' = owedWire f := by
  grind [IpAdmissionView.recheckBoth, IpAdmissionView.recheck4, IpAdmissionView.recheck6, owedWire,
    Option.map_eq_some_iff]

theorem recheck_six_owedWire {view : IpAdmissionView} {now : U64} {f f' : StackBoundary.Frame}
    (kept : view.recheck .V6 now f = some f') : owedWire f' = owedWire f := by
  grind [IpAdmissionView.recheck, IpAdmissionView.recheck6, owedWire, Option.map_eq_some_iff]

/-- A step for an address only taken in sends and makes what the same host event does. -/
theorem takenStep_owed {wide cfg : HostConfig} {ch : Choices} {q q' : Whole.State} {ev : Whole.Ev}
    (step : TakenStep wide cfg ch q ev q') :
    ((owedSentBy ev ++ q'.owed).map owedWire).Sublist ((q.owed ++ owedMadeBy ev).map owedWire) := by
  cases ev with
  | reject6 _ _ _ _ owe => obtain ⟨_, rfl⟩ := step; cases owe <;> simp [owedSentBy, owedMadeBy, Whole.State.owe]
  | handBack6 _ _ _ _ owe => obtain ⟨_, rfl⟩ := step; cases owe <;> simp [owedSentBy, owedMadeBy, Whole.State.owe]
  | completeReasmReject6 _ _ _ _ _ owe =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := step
    cases owe <;> simp [owedSentBy, owedMadeBy, Whole.State.owe]
  | _ => exact wholeStep_owed (takenStep_plain rfl step)

theorem ipEvolvedStep_owed {c₀ : Config}
    {st st' : IpEvolvedState} {ev : IpEvolvedEv}
    (step : IpEvolvedStep c₀ st ev st') :
    ((owedSent (.evolved ev) ++ st'.q.owed).map owedWire).Sublist
      ((st.q.owed ++ owedMade (.evolved ev)).map owedWire) := by
  cases ev with
  | normal ev =>
    obtain ⟨⟨_, _, host, rfl⟩, -⟩ := step
    exact hostStep_owed host.1
  | routed ev =>
    obtain ⟨_, _, _, _, _, _, ⟨⟨_, whole, rfl⟩, -⟩, rfl⟩ := step
    have kept := wholeStep_owed whole; exact kept
  | taken ev =>
    obtain ⟨_, _, _, _, _, _, _, ⟨⟨_, taken, rfl⟩, -⟩, rfl⟩ := step
    have kept := takenStep_owed taken; exact kept
  | setting ev =>
    cases ev with
    | anyIp on reading =>
      obtain ⟨_, rfl⟩ := step
      simpa [owedSent, owedMade, IpAnyIpReading.state] using
        filterMap_owedWire (fun _ _ => recheckBoth_owedWire) st.q.owed
    | group change =>
      obtain ⟨_, _, born, rfl⟩ := step
      rw [IpGroupCall.state_owed, ← born]
      exact .refl _
    | timeout ms ok =>
      obtain ⟨_, rfl⟩ := IpSettingStep.timeout_iff.1 step
      cases ok <;> simp [owedSent, owedMade]
  | routedWrap4 ev =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, ⟨_, ⟨⟨_, whole, rfl⟩, -⟩, rfl⟩, rfl⟩ := step
    have kept := wholeStep_owed whole; exact kept
  | routedWrap6 ev =>
    obtain ⟨_, _, _, _, _, _, _, _, ⟨_, whole, rfl⟩, rfl⟩ := step
    have kept := wholeStep_owed whole; exact kept
  | commit =>
    obtain ⟨_, _, rfl⟩ := step
    simpa [owedSent, owedMade, IpCommit.state] using
      filterMap_owedWire (fun _ _ => recheckBoth_owedWire) st.q.owed
  | configuredOut =>
    obtain ⟨rest, queue, _, _, _, rfl⟩ := step
    simp [owedSent, owedMade, queue]
  | configuredOutUnsent =>
    obtain ⟨rest, queue, _, _, rfl⟩ := step
    simp [owedSent, owedMade, queue]
  | configuredExpire4 =>
    obtain ⟨_, _, _, _, _, _, rfl⟩ := step
    simp [owedSent, owedMade]
  | configuredReconfig6 =>
    obtain ⟨_, _, _, _, cases⟩ := step
    rcases cases with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;>
      simpa [owedSent, owedMade] using
        filterMap_owedWire (fun _ _ => recheck_six_owedWire) st.q.owed

theorem ipNativeRoutedStep_owed {c₀ : Config}
    {st st' : IpEvolvedState} {ev : IpNativeRoutedEv}
    (step : IpNativeRoutedStep c₀ st ev st') :
    ((owedSent ev ++ st'.q.owed).map owedWire).Sublist ((st.q.owed ++ owedMade ev).map owedWire) := by
  cases ev with
  | evolved ev => exact ipEvolvedStep_owed step.1
  | orderedExpire4 =>
    obtain ⟨_, _, _, _, _, _, rfl⟩ := step
    simp [owedSent, owedMade]
  | routedRedirect4 _ k =>
    cases k with
    | none =>
      obtain ⟨_, _, _, _, _, _, _, _, moved, _, rfl⟩ := step
      simp [owedSent, owedMade, forall2_owedWire moved]
    | some _ =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, moved, _, rfl⟩ := step
      simp [owedSent, owedMade, forall2_owedWire moved]

/-- Over a whole log: the messages sent, then the ones still owed, are among
the messages made, in the order they were made. So each one made leaves at
most once, with its own octets, and nothing leaves that was not made. -/
theorem ipNativeRoutedRuns_owed
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128} {six₀ : StartSix}
    {log : List IpNativeRoutedEv} {st : IpEvolvedState}
    (runs : IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ log st) :
    ((log.flatMap owedSent ++ st.q.owed).map owedWire).Sublist
      ((log.flatMap owedMade).map owedWire) := by
  induction runs with
  | nil start => simp [start.2.2.2.2.2.2.1.2.1]
  | snoc _ step ih =>
    have now := ipNativeRoutedStep_owed step
    simp only [List.flatMap_append, List.flatMap_singleton, List.map_append, List.append_assoc] at ih now ⊢
    exact ((List.Sublist.refl _).append now).trans (by
      rw [← List.append_assoc]; exact ih.append (.refl _))

end IpLayerTop
