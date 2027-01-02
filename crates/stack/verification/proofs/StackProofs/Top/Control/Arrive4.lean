import StackProofs.Acceptance.LostStep
import StackProofs.Top.Control.Answered4
import StackProofs.Top.Control.Judged6
import StackProofs.Top.Control.Quiet4

/-! # Every event of a native IPv4 arrival

`RunsAnswered4.more`: the call puts events in IP's log, one behind the other, and each is explained,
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

/-- A message that the memory refused at an IPv4 arrival was due. -/
private theorem LostDue4.lossDue {st st' : IpEvolvedState} {e : IpNativeRoutedEv} {lost : Lost} {no : Machines.Storage.Refusal}
    {cfg4 : List UInt8 → U64 → HostConfig} {cfg6 : HostConfig} (due : LostDue4 st.q (.refused lost no))
    (step : IpNativeRoutedStep c₀ st e st') (is_ : wholeEvent e = some (.refused lost no)) (none_ : HandsNoneBack c₀ e) :
    LossDue c₀ cfg4 cfg6 st lost := by
  obtain ⟨_, _, loses⟩ := IpNativeRoutedStep.loses step is_
  cases lost with
  | answer b =>
    cases b with
    | input packet =>
      cases packet with
      | ipv4 => exact loses.1.2.2.2.2.1
      | ipv6 => exact due.elim
      | failure => exact loses.1.elim
    | _ => exact loses.1.elim
  | handedBack now p link why =>
    refine absurd ?_ (none_ p link why)
    cases e with
    | evolved e =>
      cases e with
      | configuredReconfig6 => cases is_; obtain ⟨_, _, _, _, ⟨_, no, _⟩ | ⟨_, no, _⟩⟩ := step.1 <;> cases no
      | _ =>
        cases is_
        all_goals exact List.mem_singleton.mpr rfl
    | inHost => cases is_; exact List.mem_singleton.mpr rfl
    | _ => cases is_
  | completed k =>
    cases k with
    | v4 => exact due.2
    | v6 => cases due.1
  | ended => exact due.elim

/-- A Redirect changes no settings. -/
private theorem settingClock_of_redirect {e : IpNativeRoutedEv} (redirect : e.redirect4 ≠ none) : e.settingClock = none := by
  cases e <;> first | rfl | exact absurd rfl redirect

/-- One event of an IPv4 arrival, or of the end of its delivery, that hands no datagram back. -/
theorem answerRule4_explained {st st' : IpEvolvedState} {e : IpNativeRoutedEv} (log : List IpNativeRoutedEv)
    (step : IpNativeRoutedStep c₀ st e st') (rule : AnswerRule4 c₀ st e st') (none_ : HandsNoneBack c₀ e) :
    Accounted c₀ log st e st' := by
  cases is_ : wholeEvent e with
  | none =>
    exact ⟨by simp only [Explained, is_], fun some_ => absurd is_ some_, by simp only [Arrived, is_],
      .other (fun _ known => nomatch is_.symm.trans known), (fun _ _ _ _ _ _ known => nomatch is_.symm.trans known),
      .of_none is_ (whole_of_outside rule.1.1) (fun _ set_ =>
        nomatch (settingClock_of_redirect (rule.1.2 (rule_of_none is_)).1).symm.trans set_) (rule.1.2 (rule_of_none is_)).2⟩
  | some ev =>
    by_cases answers : answer4 ev = []
    swap
    · exact arrival4_explained log step is_ answers rule
    have kind : ev.AtArrival4 := (rule.2 ev _ (rule_of_wholeEvent is_)).1
    have silent : owedMadeBy ev = [] := by
      cases ev <;> first | exact kind.elim | exact absurd (hand_back_shown step is_) (none_ _ _ _) | exact answers
    refine ⟨?_, routed_of_none step is_ silent, ?_, ⟨fun ev address known => (rule.2 ev address known).2.1,
      fun ev known => (rule.2 ev _ (rule_of_wholeEvent known)).2.2.2.1,
      fun _ known _ f inside _ => ?_⟩, .none step none_, .of_whole is_ ?_ (whole_of_outside rule.1.1)⟩
    · unfold Explained
      rw [is_]
      cases ev <;> first
        | exact kind.elim | exact absurd (hand_back_shown step is_) (none_ _ _ _)
        | exact (rule.2 _ _ (rule_of_wholeEvent is_)).2.2.2.2.lossDue step is_ none_ | trivial
    · cases ev <;> first | exact kind.elim | simp only [Arrived, is_, IpLayerAcceptance.Runs.Told6]
    · cases is_.symm.trans known; rw [silent] at inside; cases inside
    · cases ev <;> first | rfl | exact kind.elim

variable {l0 es : List IpNativeRoutedEv} {st last : IpEvolvedState}

/-- No event of such a run changes the settings. -/
theorem RunsAnswered4.unset (run : RunsAnswered4 c₀ st es last) : ∀ e ∈ es, e.settingClock = none := by
  induction run with
  | nil => exact List.forall_mem_nil _
  | @snoc _ a b e _ one ih =>
    refine List.forall_mem_append.mpr ⟨ih, List.forall_mem_singleton.mpr ?_⟩
    rcases one.2 with ⟨⟨_, ends⟩, -⟩ | rule
    · cases e with
      | evolved e => cases e <;> first | rfl | cases ends
      | _ => rfl
    · cases is_ : wholeEvent e with
      | some => exact Option.eq_none_iff_forall_ne_some.mpr fun _ => settingClock_of_whole is_
      | none => exact settingClock_of_redirect (rule.1.2 (rule_of_none is_)).1

/-- Behind any log, every event of such a run is explained. -/
theorem RunsAnswered4.more (run : RunsAnswered4 c₀ st es last) (none_ : ∀ e ∈ es, HandsNoneBack c₀ e) :
    AccountedMore c₀ l0 st es last := by
  induction run with
  | nil same => subst same; exact .nil
  | @snoc log a b e _ one ih =>
    exact .next (ih fun x inside => none_ x (List.mem_append_left _ inside)) one.1 (one.2.elim (fun ends => ends.2 _)
      fun rule => answerRule4_explained _ one.1 rule (none_ e (List.mem_append_right log (List.mem_singleton_self e))))

end StackGlue.Poll
