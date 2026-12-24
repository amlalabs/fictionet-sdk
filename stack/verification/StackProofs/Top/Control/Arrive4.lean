import StackProofs.Top.Control.Answered4
import StackProofs.Top.Control.End4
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

private theorem hand_back_shown {st st' : IpEvolvedState} {e : IpNativeRoutedEv} {t : Nat} {p : List UInt8}
    {link : StackBoundary.LinkCast} {why : HandBack} {owe : List StackBoundary.Frame}
    (step : IpNativeRoutedStep c₀ st e st') (is_ : wholeEvent e = some (.handBack4 t p link why owe)) :
    ¬ HandsNoneBack c₀ e := by
  intro none_
  cases e with
  | evolved e =>
    cases e with
    | normal | routed | taken => cases is_; exact none_ _ _ _ (List.mem_singleton.mpr rfl)
    | routedWrap4 => obtain ⟨_, _, _, _, _, _, _, same, _⟩ := step.1; subst same; cases is_
    | routedWrap6 => obtain ⟨_, _, _, _, same, _⟩ := step.1; subst same; cases is_
    | configuredReconfig6 =>
      obtain ⟨-, -, -, reports⟩ := step.1
      rcases reports with ⟨_, report, -⟩ | ⟨_, report, -⟩ <;> (subst report; cases is_)
    | _ => cases is_
  | _ => cases is_

/-- One event of an IPv4 arrival, or of the end of its delivery, that hands no datagram back. -/
theorem arrivalRule4_explained {st st' : IpEvolvedState} {e : IpNativeRoutedEv} (past : List Nat)
    (step : IpNativeRoutedStep c₀ st e st') (rule : ArrivalRule4 c₀ st e) (none_ : HandsNoneBack c₀ e) :
    Accounted c₀ past st e st' := by
  rcases rule with ⟨works, timer⟩ | rule
  · exact timer.accounted works step
  cases is_ : wholeEvent e with
  | none => exact ⟨by simp only [Explained, is_], fun some_ => absurd is_ some_, by simp only [Arrived, is_]⟩
  | some ev =>
    by_cases answers : answer4 ev = []
    swap
    · exact arrival4_explained past step is_ answers rule
    have kind : ev.AtArrival4 := by
      have named : e.rule = some (ev, takenIn e) := by
        cases e with
        | evolved e => cases e <;> first | cases is_; rfl | cases is_
        | _ => cases is_
      exact (rule ev _ named).1
    have silent : owedMadeBy ev = [] := by
      cases ev <;> first | exact kind.elim | exact absurd none_ (hand_back_shown step is_) | exact answers
    refine ⟨?_, routed_of_none step is_ silent, ?_⟩
    · cases ev <;> first
        | exact kind.elim | exact absurd none_ (hand_back_shown step is_) | simp only [Explained, is_]
    · cases ev <;> first | exact kind.elim | simp only [Arrived, is_, IpLayerAcceptance.Runs.Told6]

private theorem arrivalRule4_with_six {st : IpEvolvedState} {e : IpNativeRoutedEv} (rule : ArrivalRule4 c₀ st e)
    (real : Whole.Six) (held : real.held = st.q.six.held) (router : real.defaultRouter = st.q.six.defaultRouter) :
    ArrivalRule4 c₀ { st with q := { st.q with six := real } } e := by
  have host := IpEvolvedState.hostConfig_withSix c₀ st real held router
  rcases rule with ⟨works, timer⟩ | rule
  · refine .inl ⟨works, ?_⟩
    cases timer with
    | clock => exact .clock _ _ _
    | tooBig => exact .tooBig _ _
    | end4 ends four => exact .end4 ends four
    | end6 reason => exact .end6 (by rw [host]; exact reason)
    | end6Over clock gateway reason => exact .end6Over clock gateway (by rw [host]; exact reason)
  · refine .inr ?_
    intro ev address is_
    rw [host]
    exact rule ev address is_

variable {start : IpEvolvedState → Prop} {l0 es : List IpNativeRoutedEv} {st last : IpEvolvedState}

/-- A record in which every event is explained stays one behind such events, over the IPv6 table the
host really has. -/
theorem RunsAnswered4.control (run : RunsAnswered4 c₀ st es last) (keeps : ∀ e ∈ es, e.PreservesSix)
    (none_ : ∀ e ∈ es, HandsNoneBack c₀ e) (real : Whole.Six)
    (held : real.held = st.q.six.held) (router : real.defaultRouter = st.q.six.defaultRouter)
    (before : ControlRun c₀ start l0 { st with q := { st.q with six := real } }) :
    last.q.six = st.q.six ∧ ControlRun c₀ start (l0 ++ es) { last with q := { last.q with six := real } } := by
  induction run with
  | nil same => subst same; exact ⟨rfl, by rw [List.append_nil]; exact before⟩
  | @snoc log a b e _ one ih =>
    have here := List.mem_append_right log (List.mem_singleton_self e)
    obtain ⟨same, runs⟩ := ih (fun x inside => keeps x (List.mem_append_left _ inside))
      (fun x inside => none_ x (List.mem_append_left _ inside))
    have held' := held.trans (congrArg Whole.Six.held same.symm)
    have router' := router.trans (congrArg Whole.Six.defaultRouter same.symm)
    obtain ⟨next, step⟩ := ipNativeRoutedStep_lift_six (keeps e here) held' router' one.1
    obtain ⟨explained, routed, arrived⟩ := arrivalRule4_explained (errors4 (l0 ++ log)) step
      (arrivalRule4_with_six one.2 real held' router') (none_ e here)
    rw [← List.append_assoc]
    exact ⟨next.trans same, .next runs step explained routed arrived⟩

#print axioms arrivalRule4_explained
#print axioms RunsAnswered4.control

end StackGlue.Poll
