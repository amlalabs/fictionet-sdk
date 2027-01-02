import IpLayer.Top.Form.InsideMove
import StackProofs.Acceptance.ControlOwed
import StackProofs.Top.Glue.PollNativeArrivalKinds4

/-! # The answer to an ICMPv4 message goes by its own path

A step of the rules may give its answer any next hop, so `RoutedOwn` needs `AnswerRule4`, which the
native run gives of each event an IPv4 packet makes.

Not here: a datagram the transport refused, and a reassembly whose time is over. -/

open Aeneas.Std
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open fictionet_layer_ip IpLayerHost
open IpLayerTop StackAccept

set_option autoImplicit false

namespace StackGlue.Poll

variable {c₀ : Config} {st st' : IpEvolvedState} {e : IpNativeRoutedEv}

private theorem same_answer {before kept owe more after : List StackBoundary.Frame}
    (size : kept.length = before.length) (made : after = kept ++ owe) (added : after = before ++ more) : more = owe :=
  ((List.append_inj (made.symm.trans added) size).2).symm

private theorem rerouted_length {cfg : HostConfig} {paths : HostPaths} {owed kept : List StackBoundary.Frame}
    (moved : Rerouted cfg paths owed kept) : kept.length = owed.length := by
  obtain ⟨_, rfl, others⟩ := moved
  rw [List.length_append, ← others.length_eq, ← List.length_append, List.takeWhile_append_dropWhile]

/-- What a step of the rules adds behind the owed messages is the answer its event carries. -/
private theorem wholeStep_answer {cfg : HostConfig} {ch : Choices} {q q' : Whole.State} {ev : Whole.Ev}
    (answers : answer4 ev ≠ []) (step : Whole.Step cfg ch q ev q') {more : List StackBoundary.Frame}
    (added : q'.owed = q.owed ++ more) : more = answer4 ev := by
  cases ev with
  | icmp4 =>
    obtain ⟨_, _, _, _, _, _, rerouted, rfl⟩ := step
    exact same_answer (rerouted_length rerouted) rfl added
  | completeReasmIcmp4 =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rerouted, rfl⟩ := step
    exact same_answer (rerouted_length rerouted) rfl added
  | _ => exact absurd rfl answers

private theorem step_answer {ev : Whole.Ev} (step : IpNativeRoutedStep c₀ st e st') (is_ : wholeEvent e = some ev)
    (answers : answer4 ev ≠ []) {more : List StackBoundary.Frame} (added : st'.q.owed = st.q.owed ++ more) :
    more = answer4 ev := by
  have ordinary : ¬ ev.Reconfig := by
    cases ev <;> first | exact absurd rfl answers | simp [Whole.Ev.Reconfig]
  have silent : ev.readsIds4 = false := by cases ev <;> first | exact absurd rfl answers | rfl
  cases e with
  | evolved e =>
    obtain ⟨moved, -⟩ := step
    cases e with
    | normal => cases is_; obtain ⟨⟨_, _, host, rfl⟩, -⟩ := moved
                exact wholeStep_answer answers ((Whole.hostStep_iff ordinary (by
                  cases ‹Whole.Ev› <;> first | exact absurd rfl answers | keeps_message)).1 (host.silentHost silent)) added
    | routed => cases is_; obtain ⟨_, _, _, _, _, _, whole, rfl⟩ := moved
                exact wholeStep_answer answers (whole.silentStep ordinary silent) added
    | taken =>
      cases is_; obtain ⟨_, _, _, _, _, _, _, taken, rfl⟩ := moved
      refine wholeStep_answer answers ((taken.plain ?_).silentStep ordinary silent) added
      cases ev <;> first | exact absurd rfl answers | rfl
    | routedWrap4 =>
      cases is_; obtain ⟨_, _, _, _, _, _, _, same, _⟩ := moved
      subst same; exact absurd rfl answers
    | routedWrap6 => cases is_; obtain ⟨_, _, _, _, same, _⟩ := moved; subst same; exact absurd rfl answers
    | configuredReconfig6 =>
      cases is_; obtain ⟨-, -, -, -, reports⟩ := moved
      rcases reports with ⟨_, report, -⟩ | ⟨_, report, -⟩ <;> (subst report; exact absurd rfl answers)
    | _ => cases is_
  | inHost =>
    cases is_
    obtain ⟨start, q, move, rfl⟩ := step.inside
    obtain ⟨same, none_⟩ := move.stays (by rintro _ _ rfl; exact answers rfl)
    rw [none_, List.append_nil] at added
    exact wholeStep_answer answers (takenStep_plain (by cases ev <;> first | rfl | exact absurd rfl answers) move.step)
      (added.trans (congrArg (· ++ _) same.symm))
  | _ => cases is_

/-- An ICMPv4 message makes no more owed than its answer. -/
theorem icmp4_owes {now : Nat} {p : List UInt8} {link : StackBoundary.LinkCast} {out : Upward} {act : Icmp4Action}
    {owe : List StackBoundary.Frame} (step : IpNativeRoutedStep c₀ st (.evolved (.normal (.icmp4 now p link out act owe))) st') :
    st'.q.owed.length = st.q.owed.length + owe.length := by
  obtain ⟨⟨⟨_, _, host, rfl⟩, -⟩, -⟩ := step
  have step : Whole.Step _ _ _ _ _ := (Whole.hostStep_iff (by simp [Whole.Ev.Reconfig])).1 (host.silentHost rfl)
  obtain ⟨_, _, _, _, _, _, rerouted, rfl⟩ := step
  exact List.length_append.trans (congrArg (· + _) (rerouted_length rerouted))

/-- An event of these kinds is accounted for once its answer goes by its own path. -/
theorem arrival4_explained (log : List IpNativeRoutedEv) {ev : Whole.Ev} (step : IpNativeRoutedStep c₀ st e st')
    (is_ : wholeEvent e = some ev) (answers : answer4 ev ≠ []) (rule : AnswerRule4 c₀ st e st') :
    Accounted c₀ log st e st' := by
  obtain ⟨-, block, timed, kept, -⟩ := rule.2 ev _ (rule_of_wholeEvent is_)
  obtain ⟨now, clock, routed⟩ := timed answers
  have sees := seenBy_of_outside rule.1.1
  refine ⟨?_, fun _ more added f inside => ?_, ?_, ⟨fun _ _ known => ?_, fun ev' known => ?_, fun _ known _ f inside _ => ?_⟩,
    fun _ _ _ _ _ _ known => absurd rfl (Option.some.inj (is_.symm.trans known) ▸ answers), .of_whole is_ ?_
      (whole_of_outside rule.1.1)⟩
  · cases ev <;> first | exact absurd rfl answers | simp only [Explained, is_]
  · rw [step_answer step is_ answers added] at inside
    obtain ⟨four, -, first⟩ := routed f inside
    refine ⟨now, .inr clock, ?_⟩
    rw [ite_eq_right (by unfold version; omega)]
    exact ⟨_, .inl (sees _).symm, orderedFirstHop_tried6.mp first⟩
  · cases ev <;> first | exact absurd rfl answers | simp only [Arrived, is_, IpLayerAcceptance.Runs.Told6]
  · cases (rule_of_wholeEvent is_).symm.trans known; exact block
  · cases is_.symm.trans known; exact kept
  · cases is_.symm.trans known
    have made : owedMadeBy ev = answer4 ev := by cases ev <;> first | rfl | exact absurd rfl answers
    exact ⟨now, clock, by rw [sees]; exact (routed f (made ▸ inside)).2⟩
  · cases ev <;> first | rfl | exact absurd rfl answers

end StackGlue.Poll
