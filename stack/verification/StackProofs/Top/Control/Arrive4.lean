import StackProofs.Top.Control.Answered4
import StackProofs.Top.Control.Judged6
import StackProofs.Top.Control.Quiet4

/-! # Every event of a native IPv4 arrival

`RunsAnswered4.control`: the call puts events in IP's record, one behind the other, and each is explained,
its message goes by its own path, and what is said of a packet that arrived holds of it. The ends of
the reassemblies whose time is over, of either version, are among them.

A datagram the transport refused comes back by a later call (`Refused4`). -/

open Aeneas Aeneas.Std Result
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open fictionet_core fictionet_stack fictionet_layer_ip IpLayerWire IpLayerHost
open IpLayerTop IpLayerV4 StackAccept

set_option autoImplicit false

namespace StackGlue.Poll

variable {c₀ : Config}

/-- One event of an IPv4 arrival, or of the end of its delivery, that hands no datagram back. -/
theorem answerRule4_explained {st st' : IpEvolvedState} {e : IpNativeRoutedEv} (log : List IpNativeRoutedEv)
    (step : IpNativeRoutedStep c₀ st e st') (rule : AnswerRule4 c₀ st e st') (none_ : HandsNoneBack c₀ e) :
    Accounted c₀ log st e st' := by
  cases is_ : wholeEvent e with
  | none =>
    exact ⟨by simp only [Explained, is_], fun some_ => absurd is_ some_, by simp only [Arrived, is_],
      .other (fun _ known => nomatch is_.symm.trans known), fun _ _ _ _ _ known => nomatch is_.symm.trans known⟩
  | some ev =>
    by_cases answers : answer4 ev = []
    swap
    · exact arrival4_explained log step is_ answers rule
    have kind : ev.AtArrival4 := (rule.2 ev _ (rule_of_wholeEvent is_)).1
    have silent : owedMadeBy ev = [] := by
      cases ev <;> first | exact kind.elim | exact absurd (hand_back_shown step is_) (none_ _ _ _) | exact answers
    refine ⟨?_, routed_of_none step is_ silent, ?_, ⟨fun ev address known => (rule.2 ev address known).2.1,
      fun ev known => (rule.2 ev _ (rule_of_wholeEvent known)).2.2.2,
      fun _ known _ f inside _ => ?_⟩, .none step none_⟩
    · cases ev <;> first
        | exact kind.elim | exact absurd (hand_back_shown step is_) (none_ _ _ _) | simp only [Explained, is_]
    · cases ev <;> first | exact kind.elim | simp only [Arrived, is_, IpLayerAcceptance.Runs.Told6]
    · cases is_.symm.trans known; rw [silent] at inside; cases inside

<<<<<<< HEAD
private theorem answerRule4_with_six {st st' : IpEvolvedState} {e : IpNativeRoutedEv} (rule : AnswerRule4 c₀ st e st')
    (real : Whole.Six) (held : real.held = st.q.six.held) (router : real.defaultRouter = st.q.six.defaultRouter) :
    AnswerRule4 c₀ { st with q := { st.q with six := real } } e { st' with q := { st'.q with six := real } } := by
  have host := IpEvolvedState.hostConfig_withSix c₀ st real held router
  refine ⟨rule.1, fun ev address is_ => ?_⟩
  rw [host]
  exact rule.2 ev address is_

||||||| parent of 8b682e04a77 (ip: a neighbour on the network of a configured IPv6 address gets its first hop (#1397))
private theorem answerRule4_with_six {st : IpEvolvedState} {e : IpNativeRoutedEv} (rule : AnswerRule4 c₀ st e)
    (real : Whole.Six) (held : real.held = st.q.six.held) (router : real.defaultRouter = st.q.six.defaultRouter) :
    AnswerRule4 c₀ { st with q := { st.q with six := real } } e := by
  have host := IpEvolvedState.hostConfig_withSix c₀ st real held router
  intro ev address is_
  rw [host]
  exact rule ev address is_

=======
>>>>>>> 8b682e04a77 (ip: a neighbour on the network of a configured IPv6 address gets its first hop (#1397))
variable {start : IpEvolvedState → Prop} {l0 es : List IpNativeRoutedEv} {st last : IpEvolvedState}

/-- A record in which every event is explained stays one behind such events. -/
theorem RunsAnswered4.control (run : RunsAnswered4 c₀ st es last) (none_ : ∀ e ∈ es, HandsNoneBack c₀ e)
    (before : AccountedLog c₀ start l0 st) : AccountedLog c₀ start (l0 ++ es) last := by
  induction run with
  | nil same => subst same; rw [List.append_nil]; exact before
  | @snoc log a b e _ one ih =>
<<<<<<< HEAD
    have here := List.mem_append_right log (List.mem_singleton_self e)
    obtain ⟨same, runs⟩ := ih (fun x inside => keeps x (List.mem_append_left _ inside))
      (fun x inside => none_ x (List.mem_append_left _ inside))
    have held' := held.trans (congrArg Whole.Six.held same.symm)
    have router' := router.trans (congrArg Whole.Six.defaultRouter same.symm)
    obtain ⟨next, step⟩ := ipNativeRoutedStep_lift_six (keeps e here) held' router' one.1
    have accounted := one.2.elim
      (fun ends => (ends.2 (l0 ++ log)).withSix real held' router')
      fun rule => answerRule4_explained _ step (answerRule4_with_six rule real held' router') (none_ e here)
||||||| parent of 8b682e04a77 (ip: a neighbour on the network of a configured IPv6 address gets its first hop (#1397))
    have here := List.mem_append_right log (List.mem_singleton_self e)
    obtain ⟨same, runs⟩ := ih (fun x inside => keeps x (List.mem_append_left _ inside))
      (fun x inside => none_ x (List.mem_append_left _ inside))
    have held' := held.trans (congrArg Whole.Six.held same.symm)
    have router' := router.trans (congrArg Whole.Six.defaultRouter same.symm)
    obtain ⟨next, step⟩ := ipNativeRoutedStep_lift_six (keeps e here) held' router' one.1
    obtain ⟨explained, routed, arrived⟩ := one.2.elim
      (fun all => (all (errors4 (l0 ++ log))).withSix real held' router')
      fun rule => answerRule4_explained _ step (answerRule4_with_six rule real held' router') (none_ e here)
=======
    obtain ⟨explained, routed, arrived⟩ := one.2.elim (fun all => all (errors4 (l0 ++ log)))
      fun rule => answerRule4_explained _ one.1 rule (none_ e (List.mem_append_right log (List.mem_singleton_self e)))
>>>>>>> 8b682e04a77 (ip: a neighbour on the network of a configured IPv6 address gets its first hop (#1397))
    rw [← List.append_assoc]
<<<<<<< HEAD
    exact ⟨next.trans same, .next runs step accounted⟩
||||||| parent of 8b682e04a77 (ip: a neighbour on the network of a configured IPv6 address gets its first hop (#1397))
    exact ⟨next.trans same, .next runs step explained routed arrived⟩

#print axioms answerRule4_explained
#print axioms RunsAnswered4.control
=======
    exact .next (ih fun x inside => none_ x (List.mem_append_left _ inside)) one.1 explained routed arrived

#print axioms answerRule4_explained
#print axioms RunsAnswered4.control
>>>>>>> 8b682e04a77 (ip: a neighbour on the network of a configured IPv6 address gets its first hop (#1397))

end StackGlue.Poll
