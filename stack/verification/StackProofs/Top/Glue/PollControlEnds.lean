import IpLayer.Top.Routed.Reasons6
import StackProofs.Top.Glue.PollControlRunSteps

/-! # The reasons IP gives for its errors are those of the text

A reassembly whose time is over ends with a Time Exceeded to a first hop of its path. For the end of an IPv6
reassembly with none the host has one of the reasons of `StackAccept.QuietEnd6`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerTop
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open StackAccept

set_option autoImplicit false

namespace StackGlue.Poll

variable {c₀ : Config}

/-- The five reasons read off the native report are those of the text. -/
theorem quietError6_reasons {st : IpEvolvedState} {now : Nat} {p : List UInt8} {group : Bool}
    (quiet : IpLayerTop.QuietError6 (st.hostConfig c₀) st.routes4 st.routes6 st.q now p group) :
    StackAccept.QuietError6 c₀ st now p group := by
  rcases quiet with forbidden | limit | ring | noHop | noAddress
  · exact .forbidden forbidden
  · exact .limit limit
  · exact .ring ring
  · exact .noHop noHop
  · exact .noAddress noAddress

/-- The reasons for a silent end read off the native record are those of the text. -/
theorem quietEnd6_reasons {st : IpEvolvedState} {now : Nat} {r : FictionetSpec.Ip.Host.Reassembly}
    (quiet : IpLayerTop.QuietEnd6 (st.hostConfig c₀) st.routes4 st.routes6 st.q now r) :
    StackAccept.QuietEnd6 c₀ st now r := by
  rcases quiet with first | overlap | ⟨z, first, quiet⟩
  · exact .noFirst first
  · exact .overlap overlap
  · exact .noError z first (quietError6_reasons quiet)

/-- A step with the reason IP gives, about no refused datagram, is explained, and its message goes by its route. -/
theorem explained_of_reasoned {st st' : IpEvolvedState} {e : IpNativeRoutedEv} (past : List Nat)
    (one : ReasonedStep c₀ st e st') (untold : ipNativeRoutedAbove c₀ e = []) :
    Explained c₀ past st e ∧ RoutedOwn c₀ st st' e := by
  obtain ⟨step, reason, routed⟩ := one
  cases is_ : wholeEvent e with
  | none => exact ⟨by simp only [Explained, is_], fun known => absurd is_ known⟩
  | some ev =>
    have rule := rule_of_wholeEvent is_
    refine ⟨?_, fun _ => routed _ _ rule⟩
    unfold Reasoned6 at reason
    rw [rule] at reason
    unfold Explained
    rw [is_]
    cases ev with
    | handBack4 | handBack6 =>
      cases e with
      | evolved e => cases e <;> cases is_ <;> first | exact absurd rfl step.1.1.1 | cases untold
      | _ => cases is_
    | expireReasm6 _ _ owe =>
      cases owe with
      | some _ => trivial
      | none =>
        obtain ⟨r, member, quiet⟩ := reason
        exact ⟨r, member, quietEnd6_reasons quiet⟩
    | reject6 _ _ _ _ owe | completeReasmReject6 _ _ _ _ _ owe =>
      cases owe with
      | some _ => trivial
      | none => exact fun unknown => quietError6_reasons (reason.2 unknown)
    | _ => trivial

/-- A step with the reason IP gives answers nothing over IPv4. -/
theorem answered4_of_reasoned {st st' : IpEvolvedState} {e : IpNativeRoutedEv} (one : ReasonedStep c₀ st e st') :
    Answered4 c₀ st e st' :=
  .other fun ev is_ asks => by
    have reason := one.2.1
    unfold Reasoned6 at reason
    rw [rule_of_wholeEvent is_] at reason
    cases ev <;> first | exact asks | exact reason

/-- The end of a reassembly of either version, with the reason IP gives, is accounted for. -/
theorem accountedStep_of_reasoned {st st' : IpEvolvedState} {e : IpNativeRoutedEv} {x : Nat × Key}
    (one : ReasonedStep c₀ st e st') (ends : e.reasmEnd = some x) : AccountedStep c₀ st e st' := by
  have rest : ipNativeRoutedAbove c₀ e = [] ∧ Arrived c₀ st e := by
    cases e with
    | evolved e => cases e <;> (try cases ‹Whole.Ev›) <;> cases ends <;> exact ⟨rfl, trivial⟩
    | orderedExpire4 => exact ⟨rfl, trivial⟩
    | routedRedirect4 => cases ends
  exact ⟨one.1, fun past =>
    ⟨(explained_of_reasoned past one rest.1).1, (explained_of_reasoned past one rest.1).2, rest.2, answered4_of_reasoned one⟩⟩

end StackGlue.Poll
