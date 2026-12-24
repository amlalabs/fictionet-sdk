import StackProofs.Top.Glue.PollControlRunSteps
import StackProofs.Top.Glue.PollNativeQuietError6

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
    (quiet : QuietError6 (st.hostConfig c₀) st.routes4 st.routes6 st.q now p group) :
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

/-- The end of a reassembly of either version, with the reason IP gives, has all three. -/
theorem accountedStep_of_reasoned {st st' : IpEvolvedState} {e : IpNativeRoutedEv} {x : Nat × Key}
    (one : ReasonedStep c₀ st e st') (ends : e.reasmEnd = some x) : AccountedStep c₀ st e st' := by
  obtain ⟨step, reason, routed⟩ := one
  refine ⟨step, fun _ => ?_⟩
  cases is_ : wholeEvent e with
  | none => exact ⟨by simp only [Explained, is_], fun known => absurd is_ known, by simp only [Arrived, is_]⟩
  | some ev =>
    have own : RoutedOwn c₀ st st' e := fun _ => routed _ _ (rule_of_wholeEvent is_)
    have kind : (∃ now k owe, ev = .expireReasm4 now k owe) ∨ ∃ now k owe, ev = .expireReasm6 now k owe := by
      cases e with
      | evolved e =>
        cases e <;> cases is_ <;> cases ev <;>
          first | exact .inl ⟨_, _, _, rfl⟩ | exact .inr ⟨_, _, _, rfl⟩ | cases ends
      | _ => cases is_
    rcases kind with ⟨_, _, _, rfl⟩ | ⟨_, _, owe, rfl⟩
    · exact ⟨by simp only [Explained, is_], own, by simp only [Arrived, is_, IpLayerAcceptance.Runs.Told6]⟩
    refine ⟨?_, own, by simp only [Arrived, is_, IpLayerAcceptance.Runs.Told6]⟩
    cases owe with
    | some _ => simp only [Explained, is_]
    | none =>
      unfold Reasoned6 at reason
      rw [rule_of_wholeEvent is_] at reason
      obtain ⟨r, member, quiet⟩ := reason
      simp only [Explained, is_]
      exact ⟨r, member, quietEnd6_reasons quiet⟩

end StackGlue.Poll
