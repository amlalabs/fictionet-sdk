import StackProofs.Top.Glue.PollNativeOwedOutputCallbackLedger
import StackProofs.Top.Glue.PollEntryIpTakenRuns

/-! One event sends only the head of the owed queue, and what stays owed is
what was owed or is made by this event. -/

open Aeneas.Std
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open fictionet_layer_ip

set_option autoImplicit false

namespace StackGlue.Poll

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
    obtain rfl := step
    simp only [owedSentBy, owedMadeBy, List.nil_append, List.append_nil]
    exact List.filter_sublist.map _
  | _ =>
    simp only [Whole.Step, Whole.Aged] at step
    grind [owedSentBy, owedMadeBy, Whole.State.owe]

theorem hostStep_owed {H : Whole.Hosts} {ch : Choices} {q q' : Whole.State} {ev : Whole.Ev}
    (step : Whole.HostStep H ch q ev q') :
    ((owedSentBy ev ++ q'.owed).map owedWire).Sublist ((q.owed ++ owedMadeBy ev).map owedWire) := by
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
    | _ => simp [Whole.Ev.Reconfig] at settings
  · exact wholeStep_owed ((Whole.hostStep_iff settings).1 step)

/-- The check of a configuration keeps the octets and the service type of an owed message. -/
theorem recheckBoth_owedWire {view : IpAdmissionView} {clock : U64} {f f' : StackBoundary.Frame}
    (kept : view.recheckBoth clock f = some f') : owedWire f' = owedWire f := by
  grind [IpAdmissionView.recheckBoth, IpAdmissionView.recheck4, IpAdmissionView.recheck6, owedWire,
    Option.map_eq_some_iff]

theorem recheck_six_owedWire {view : IpAdmissionView} {now : U64} {f f' : StackBoundary.Frame}
    (kept : view.recheck .V6 now f = some f') : owedWire f' = owedWire f := by
  obtain ⟨bytes, tos⟩ := IpAdmissionView.recheck_six_keeps kept
  simp only [owedWire, bytes, tos]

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
    (step : IpNativeEvolvedStep c₀ st ev st') :
    ((owedSent (.evolved ev) ++ st'.q.owed).map owedWire).Sublist
      ((st.q.owed ++ owedMade (.evolved ev)).map owedWire) := by
  cases ev with
  | normal ev =>
    obtain ⟨_, host, rfl⟩ := step
    exact hostStep_owed host
  | routed ev =>
    obtain ⟨_, _, _, _, _, whole, rfl⟩ := step
    exact wholeStep_owed whole
  | taken ev =>
    obtain ⟨_, _, _, _, _, _, taken, rfl⟩ := step
    exact takenStep_owed taken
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
  | routedWrap4 ev =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, cases⟩ := step
    rcases cases with ⟨_, ⟨_, whole, rfl⟩, rfl⟩ | ⟨_, _, _, _, _, _, _, ⟨_, whole, rfl⟩, _, _, rfl⟩
    · have kept := wholeStep_owed whole; exact kept
    · have kept := wholeStep_owed whole; exact kept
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
    obtain ⟨_, _, cases⟩ := step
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
  | timed ev =>
    cases ev with
    | set _ => cases step; simp [owedSent, owedMade, IpEvolvedState.setTimeout]
    | closed _ => obtain ⟨_, rfl⟩ := step; simp [owedSent, owedMade, IpEvolvedState.forgetTimeout]
    | own ev _ _ _ _ => obtain ⟨_, _, _, _, _, _, taken, rfl⟩ := step; exact takenStep_owed taken

/-- Over a whole log: the messages sent, then the ones still owed, are among
the messages made, in the order they were made. So each one made leaves at
most once, with its own octets, and nothing leaves that was not made. -/
theorem ipNativeRoutedRuns_owed
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128} {six₀ : Whole.Six}
    {log : List IpNativeRoutedEv} {st : IpEvolvedState}
    (runs : IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ log st) :
    ((log.flatMap owedSent ++ st.q.owed).map owedWire).Sublist
      ((log.flatMap owedMade).map owedWire) := by
  induction runs with
  | nil start => simp [start.2.2.2.2.1.2.1]
  | snoc _ step ih =>
    have now := ipNativeRoutedStep_owed step
    simp only [List.flatMap_append, List.flatMap_singleton, List.map_append, List.append_assoc] at ih now ⊢
    exact ((List.Sublist.refl _).append now).trans (by
      rw [← List.append_assoc]; exact ih.append (.refl _))

#print axioms ipNativeRoutedRuns_owed

end StackGlue.Poll
