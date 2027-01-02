import IpLayer.Lemmas.Queue.EachOwed
import IpLayer.Lemmas.Revalidate
import IpLayer.Top.Form.InsideMove
import IpLayer.Top.Runs.Routed
import IpLayer.Top.Runs.Setting
import IpLayer.Top.Runs.TakenStep
import RfcFormIpHostDraws4Places

/-! The owed messages a log makes and the ones it sends. One event sends at most one message
owed, and what stays owed is what was owed or is made by this event. -/

open Aeneas.Std
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open fictionet_layer_ip
open scoped List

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
  | .evolved (.routedWrap6 ev _ _ _) | .evolved (.taken ev _ _ _ _) | .inHost _ ev _ => owedMadeBy ev
  | .evolved (.configuredExpire4 _ _ owe) | .orderedExpire4 _ _ owe => owe
  | _ => []

/-- The owed messages a native event sends. -/
def owedSent : IpNativeRoutedEv → List StackBoundary.Frame
  | .evolved (.normal ev) | .evolved (.routed ev _ _ _) | .evolved (.routedWrap4 ev _ _ _ _)
  | .evolved (.routedWrap6 ev _ _ _) | .evolved (.taken ev _ _ _ _) | .inHost _ ev _ => owedSentBy ev
  | .evolved (.configuredOut _ f) => [f]
  | _ => []

/-- What a message keeps from when it is made until it leaves: its octets and
its Type of Service. A Redirect or a new IPv6 router can give it a new hop
while it waits. -/
def owedWire (f : StackBoundary.Frame) : List UInt8 × Nat := (f.bytes, f.tos)

/-- A frame is a later fragment by its octets. -/
theorem laterFragment_bytes {f f' : StackBoundary.Frame} (bytes : f'.bytes = f.bytes) :
    laterFragment f' = laterFragment f := by
  unfold laterFragment frameKey
  rw [bytes]

theorem moved_owedWire {P : StackBoundary.Frame → StackBoundary.Frame → Prop} {owed owed' : List StackBoundary.Frame}
    (moved : ∃ others, owed' = owed.takeWhile laterFragment ++ others ∧
      List.Forall₂ (fun f f' => f'.bytes = f.bytes ∧ f'.tos = f.tos ∧ P f f') (owed.dropWhile laterFragment) others) :
    owed'.map owedWire = owed.map owedWire := by
  obtain ⟨others, rfl, each⟩ := moved
  have same : others.map owedWire = (owed.dropWhile laterFragment).map owedWire := by
    generalize owed.dropWhile laterFragment = behind at each ⊢
    induction each with
    | nil => rfl
    | cons head _ ih => simp [owedWire, head.1, head.2.1, ih]
  rw [List.map_append, same, ← List.map_append, List.takeWhile_append_dropWhile]

theorem revalidated6_owedWire {cfg : HostConfig} {st : HostPaths} {begun : Bool} {owed owed' : List StackBoundary.Frame}
    (kept : Whole.Revalidated6 cfg st begun owed owed') :
    (owed'.map owedWire).Sublist (owed.map owedWire) := by
  induction kept with
  | nil => exact .slnil
  | keep4 _ _ ih => exact ih.cons_cons _
  | keep6 _ _ _ _ _ ih => exact ih.cons_cons _
  | drop6 _ _ _ ih => exact ih.cons _

theorem revalidated4_owedWire {cfg : HostConfig} {st : HostPaths} {begun : Bool} {owed owed' : List StackBoundary.Frame}
    (kept : Whole.Revalidated4 cfg st begun owed owed') :
    (owed'.map owedWire).Sublist (owed.map owedWire) := by
  induction kept with
  | nil => exact .slnil
  | keep6 _ _ ih => exact ih.cons_cons _
  | keep4 _ _ _ _ ih => exact ih.cons_cons _
  | drop4 _ _ _ ih => exact ih.cons _

theorem eachOwed_owedWire {check : Bool → List StackBoundary.Frame → List StackBoundary.Frame → Prop}
    {owed owed' : List StackBoundary.Frame}
    (one : ∀ {begun o o'}, check begun o o' → (o'.map owedWire).Sublist (o.map owedWire)) (kept : EachOwed check owed owed') :
    (owed'.map owedWire).Sublist (owed.map owedWire) :=
  eachOwed_elim (R := fun o o' => (o'.map owedWire).Sublist (o.map owedWire)) kept
    (fun front back => by rw [List.map_append, List.map_append]; exact front.append back) fun _ => one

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

theorem recheckAll_owedWire {check : Bool → StackBoundary.Frame → Option StackBoundary.Frame}
    (same : ∀ begun f f', check begun f = some f' → owedWire f' = owedWire f) (owed : List StackBoundary.Frame) :
    ((recheckAll check owed).map owedWire).Sublist (owed.map owedWire) := by
  have all := (filterMap_owedWire (same true) (owed.takeWhile laterFragment)).append
    (filterMap_owedWire (same false) (owed.dropWhile laterFragment))
  rw [← List.map_append, ← List.map_append, List.takeWhile_append_dropWhile] at all
  exact all

theorem wholeStep_owed {cfg : HostConfig} {ch : Choices} {q q' : Whole.State} {ev : Whole.Ev}
    (step : Whole.Step cfg ch q ev q') :
    ((owedSentBy ev ++ q'.owed).map owedWire).Sublist ((q.owed ++ owedMadeBy ev).map owedWire) := by
  cases ev with
  | icmp4 =>
    obtain ⟨_, _, _, _, owed', _, moved, rfl⟩ := step
    simp [owedSentBy, owedMadeBy, moved_owedWire moved]
  | completeReasmIcmp4 =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, owed', _, moved, rfl⟩ := step
    simp [owedSentBy, owedMadeBy, moved_owedWire moved]
  | out =>
    obtain ⟨rest, _, queue, _, _, _, _, _, after⟩ := step
    simp only [owedSentBy, owedMadeBy, queue]
    split at after
    · subst after; simp
    · obtain ⟨_, _, _, rfl⟩ := after; simp
  | outUnsent =>
    obtain ⟨rest, queue, _, rfl⟩ := step
    simp only [owedSentBy, owedMadeBy, queue, List.nil_append, List.append_nil]
    exact ((List.dropWhile_sublist _).cons _).map _
  | outTooBig =>
    obtain ⟨rest, queue, _, _, rfl⟩ := step
    simp only [owedSentBy, owedMadeBy, queue, List.nil_append, List.append_nil]
    exact ((List.dropWhile_sublist _).cons _).map _
  | linkUnreachable =>
    obtain ⟨-, _, -, rfl⟩ := step
    simp only [owedSentBy, owedMadeBy, List.nil_append, List.append_nil]
    exact List.filter_sublist.map _
  | refused => exact step.elim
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
        · simpa [owedSentBy, owedMadeBy] using eachOwed_owedWire revalidated6_owedWire kept
      | linkAddress =>
        rcases step with ⟨_, rfl⟩ | ⟨_, owed', kept, rfl⟩
        · simp [owedSentBy, owedMadeBy]
        · simpa [owedSentBy, owedMadeBy] using eachOwed_owedWire revalidated6_owedWire kept
      | setGateway4 =>
        obtain ⟨_, owed', _, kept, rfl⟩ := step
        simpa [owedSentBy, owedMadeBy] using eachOwed_owedWire revalidated4_owedWire kept
      | _ => simp [Whole.Ev.Reconfig] at settings
    · obtain step | ⟨_, _, rfl, lost⟩ := step.step_or_loses settings
      · exact wholeStep_owed step
      · rw [lost.frame]; simp [owedSentBy, owedMadeBy]
  exact kept

/-- The check of a configuration keeps the octets and the service type of an owed message. -/
theorem recheckBoth_owedWire {view : IpAdmissionView} {clock : U64} {begun : Bool} {f f' : StackBoundary.Frame}
    (kept : view.recheckBoth clock begun f = some f') : owedWire f' = owedWire f := by
  grind [IpAdmissionView.recheckBoth, IpAdmissionView.recheck4, IpAdmissionView.recheck6, owedWire,
    Option.map_eq_some_iff]

theorem recheck_six_owedWire {view : IpAdmissionView} {now : U64} {begun : Bool} {f f' : StackBoundary.Frame}
    (kept : view.recheck .V6 now begun f = some f') : owedWire f' = owedWire f := by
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
  | refused => rw [Whole.Loses.frame step]; simp [owedSentBy, owedMadeBy]
  | _ => exact wholeStep_owed (takenStep_plain rfl step)

theorem ipEvolvedStep_owed {c₀ : Config}
    {st st' : IpEvolvedState} {ev : IpEvolvedEv}
    (step : IpEvolvedStep c₀ st ev st') :
    ((owedSent (.evolved ev) ++ st'.q.owed).map owedWire).Sublist
      ((st.q.owed ++ owedMade (.evolved ev)).map owedWire) := by
  cases ev with
  | normal ev =>
    obtain ⟨⟨_, _, host, rfl⟩, -⟩ := step
    exact hostStep_owed host
  | routed ev =>
    obtain ⟨_, _, _, _, _, _, ⟨_, whole, rfl⟩, rfl⟩ := step
    have kept := wholeStep_owed whole; exact kept
  | taken ev =>
    obtain ⟨_, _, _, _, _, _, _, ⟨_, taken, rfl⟩, rfl⟩ := step
    have kept := takenStep_owed taken; exact kept
  | setting ev =>
    cases ev with
    | anyIp on reading =>
      obtain ⟨_, rfl⟩ := step
      simpa [owedSent, owedMade, IpAnyIpReading.state] using
        recheckAll_owedWire (fun _ _ _ => recheckBoth_owedWire) st.q.owed
    | group =>
      obtain ⟨_, rfl⟩ := step
      simp [owedSent, owedMade, IpGroupCall.state]
    | timeout ms ok =>
      obtain ⟨_, rfl⟩ := IpSettingStep.timeout_iff.1 step
      cases ok <;> simp [owedSent, owedMade]
  | routedWrap4 ev =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, ⟨_, ⟨_, whole, rfl⟩, rfl⟩, rfl⟩ := step
    have kept := wholeStep_owed whole; exact kept
  | routedWrap6 ev =>
    obtain ⟨_, _, _, _, _, _, _, _, ⟨_, whole, rfl⟩, rfl⟩ := step
    have kept := wholeStep_owed whole; exact kept
  | commit =>
    obtain ⟨_, _, rfl⟩ := step
    simpa [owedSent, owedMade, IpCommit.state] using
      recheckAll_owedWire (fun _ _ _ => recheckBoth_owedWire) st.q.owed
  | configuredOut =>
    obtain ⟨rest, queue, _, _, _, _, rfl⟩ := step
    simp [owedSent, owedMade, queue]
  | configuredOutUnsent =>
    obtain ⟨rest, queue, _, _, rfl⟩ := step
    simp only [owedSent, owedMade, queue, List.nil_append, List.append_nil]
    exact ((List.dropWhile_sublist _).cons _).map _
  | groupOut =>
    obtain ⟨_, _, _, rfl⟩ := step
    simp [owedSent, owedMade]
  | groupOutUnsent =>
    obtain ⟨_, _, rfl⟩ := step
    simp [owedSent, owedMade]
  | configuredExpire4 =>
    obtain ⟨_, _, _, _, _, _, rfl⟩ := step
    simp [owedSent, owedMade]
  | configuredReconfig6 =>
    obtain ⟨_, _, _, _, cases⟩ := step
    rcases cases with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;>
      simpa [owedSent, owedMade] using
        recheckAll_owedWire (fun _ _ _ => recheck_six_owedWire) st.q.owed

/-- The event takes `frames` from the messages owed: the one it sends, or all of a datagram that leaves inside the host. This one
goes whole, whatever fragments it was cut into. -/
def TakesOwed : IpNativeRoutedEv → List StackBoundary.Frame → Prop
  | .inHost _ (.out _ f) _, frames => ∃ cfg hop, IsDatagram cfg { f with nextHop := hop } frames
  | ev, frames => frames = owedSent ev

/-- What one event takes from the messages owed and what stays are among those owed before and those it makes. -/
theorem ipNativeRoutedStep_owed {c₀ : Config}
    {st st' : IpEvolvedState} {ev : IpNativeRoutedEv}
    (step : IpNativeRoutedStep c₀ st ev st') :
    ∃ frames, TakesOwed ev frames ∧ (frames ++ st'.q.owed).map owedWire <+~ (st.q.owed ++ owedMade ev).map owedWire := by
  have sent {ev} (plain : ∀ now t f taken, ev ≠ .inHost now (.out t f) taken) : TakesOwed ev (owedSent ev) := by
    cases ev with
    | inHost _ ev => cases ev <;> first | rfl | exact absurd rfl (plain _ _ _ _)
    | _ => rfl
  cases ev with
  | evolved ev => exact ⟨_, sent nofun, (ipEvolvedStep_owed step.1).subperm⟩
  | orderedExpire4 =>
    refine ⟨_, sent nofun, ?_⟩
    obtain ⟨_, _, _, _, _, _, rfl⟩ := step
    simp [owedSent, owedMade, List.Subperm.refl]
  | inHost _ ev =>
    obtain ⟨start, _, move, rfl⟩ := step.inside
    by_cases out : ∃ t f, ev = .out t f
    · obtain ⟨t, f, rfl⟩ := out
      obtain ⟨older, f, frames, newer, queue, datagram, -, is, behind⟩ := move.first
      have goes := takenStep_out_owed move.step
      obtain ⟨rfl, stay⟩ := List.cons.inj ((congrArg State.owed is).symm.trans goes)
      refine ⟨frames, ⟨_, f.nextHop, datagram⟩, List.Perm.subperm ?_⟩
      simp only [queue, ← stay, behind, List.nil_append, owedMade, owedMadeBy, List.append_nil]
      exact .map _ (by rw [← List.append_assoc]; exact .append_right _ List.perm_append_comm)
    · have other := fun t f is => out ⟨t, f, is⟩
      have one := (takenStep_owed move.step).subperm
      obtain ⟨same, none_⟩ := move.stays other
      rw [show ({ start.state st.q with sent4 := [] } : Whole.State).owed = st.q.owed from same] at one
      exact ⟨_, sent fun _ t f _ is => other t f (IpNativeRoutedEv.inHost.inj is).2.1, by
        rw [none_, List.append_nil]; exact one⟩
  | routedRedirect4 _ k =>
    refine ⟨_, sent nofun, ?_⟩
    cases k with
    | none =>
      obtain ⟨_, _, _, _, _, _, _, _, moved, _, rfl⟩ := step
      simp [owedSent, owedMade, moved_owedWire moved, List.Subperm.refl]
    | some _ =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, moved, _, rfl⟩ := step
      simp [owedSent, owedMade, moved_owedWire moved, List.Subperm.refl]

/-- The messages that stay owed are among those owed before and those the event makes. -/
theorem ipNativeRoutedStep_stays {c₀ : Config} {st st' : IpEvolvedState} {ev : IpNativeRoutedEv}
    (step : IpNativeRoutedStep c₀ st ev st') : st'.q.owed.map owedWire <+~ (st.q.owed ++ owedMade ev).map owedWire :=
  let ⟨_, _, among⟩ := ipNativeRoutedStep_owed step
  ((List.sublist_append_right ..).map _).subperm.trans among

/-- Over a whole log: the messages the events take to send, then the ones still owed, are among
the messages made. So each one made leaves at most once,
with its own octets, and nothing leaves that was not made. -/
theorem ipNativeRoutedRuns_owed
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128} {six₀ : StartSix}
    {log : List IpNativeRoutedEv} {st : IpEvolvedState}
    (runs : IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ log st) :
    ∃ taken, List.Forall₂ TakesOwed log taken ∧
      (taken.flatten ++ st.q.owed).map owedWire <+~ (log.flatMap owedMade).map owedWire := by
  induction runs with
  | nil start => exact ⟨[], .nil, by simp [start.2.2.2.2.2.2.1.2.1]⟩
  | snoc _ step ih =>
    obtain ⟨taken, each, ih⟩ := ih
    obtain ⟨frames, takes, now⟩ := ipNativeRoutedStep_owed step
    refine ⟨taken ++ [frames], forall₂_append' each (.cons takes .nil), ?_⟩
    simp only [List.flatten_append, List.flatten_singleton, List.flatMap_append, List.flatMap_singleton, List.map_append,
      List.append_assoc] at ih now ⊢
    exact ((List.subperm_append_left _).mpr now).trans (by
      rw [← List.append_assoc]; exact (List.subperm_append_right _).mpr ih)

end IpLayerTop
