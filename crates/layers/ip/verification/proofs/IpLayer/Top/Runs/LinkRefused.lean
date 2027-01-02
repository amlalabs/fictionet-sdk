import IpLayer.Top.Form.Rfc

/-! # A SEND that the link refused IP

IP has no error of the local network of its own, and no unreachable neighbor: its other refusals are `arguments`,
`noRoute` and `tooLarge` (`SendResultUp4`, `SendResultUp6`). So a SEND refused for one of those two went down as a
request, and the link refused it (`IpNativeRoutedStep.link_refused`). -/

open Machines FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerTop

/-- The reasons to refuse a SEND that only the link has. -/
def OfLink (why : StackBoundary.SendRefusal) : Prop := why = .localNetwork ∨ why = .addressUnreachable6

/-- The events of a SEND, which no step reads by the addresses held alone. -/
def OfSend : Whole.Ev → Prop
  | .send4 .. | .send4Unsent .. | .send4Refused .. | .send6 .. | .send6Unsent .. | .send6Refused .. => True
  | _ => False

/-- What asks the link for a next hop for a transport is one of two events. -/
theorem unsent_event {H : Whole.Hosts} {ch : Whole.Choices} {e : Whole.Ev} {req : Whole.SendRequest}
    {hop : List UInt8} {bytes tos : Nat} (asked : .request req ∈ (Whole.whole H ch).above e)
    (gave : .request hop bytes tos ∈ (Whole.whole H ch).down e) :
    (∃ now clock why, e = .send4Unsent now clock req why hop bytes tos) ∨
      ∃ now why, e = .send6Unsent now req why hop bytes tos := by
  cases e
  case refused lost _ => cases lost <;> rcases gave with _ | ⟨_, ⟨⟩⟩
  all_goals rcases asked with _ | ⟨_, ⟨⟩⟩
  all_goals rcases gave with _ | ⟨_, ⟨⟩⟩
  · exact .inl ⟨_, _, _, rfl⟩
  · exact .inr ⟨_, _, rfl⟩

/-- Only a SEND is refused. -/
theorem of_refused {H : Whole.Hosts} {ch : Whole.Choices} {e : Whole.Ev} {why : StackBoundary.SendRefusal}
    (up : .refused why ∈ (Whole.whole H ch).up e) : OfSend e := by
  cases e <;> first
    | trivial
    | (simp only [Whole.whole, Rfc.ofSteps] at up; split at up <;> cases up; contradiction)
    | (rename_i ok; cases ok <;> cases up; contradiction)

private theorem whole_link_refused {cfg : HostConfig} {ch : Whole.Choices} {q q' : Whole.State} {e : Whole.Ev}
    {H : Whole.Hosts} {why : StackBoundary.SendRefusal} (link : OfLink why) (step : Whole.Step cfg ch q e q')
    (up : .refused why ∈ (Whole.whole H ch).up e) :
    ∃ req hop bytes tos, (Whole.whole H ch).above e = [.request req] ∧
      (Whole.whole H ch).down e = [.request hop bytes tos] ∧ (Whole.whole H ch).below e = [.unsent why] := by
  have some_ := of_refused up
  cases e <;> try exact some_.elim
  case send4 r _ u =>
    cases u with
    | sent => cases up
    | refused why' =>
      obtain rfl : why = why' := by simpa [Whole.whole, Rfc.ofSteps] using up
      obtain ⟨other, _, -, -, result, -⟩ := step
      cases r with
      | localError => exact absurd rfl other
      | sent => cases result
      | refused => rcases link with rfl | rfl <;> simp [SendResultUp4] at result
  case send4Refused req why' =>
    obtain rfl : why = why' := by simpa [Whole.whole, Rfc.ofSteps] using up
    have result := (step.1 (List.replicate req.length 0) List.length_replicate).2
    rcases link with rfl | rfl <;> simp [SendResultUp4] at result
  case send6 u =>
    cases u with
    | sent => cases up
    | refused why' =>
      obtain rfl : why = why' := by simpa [Whole.whole, Rfc.ofSteps] using up
      have result := step.2.2.1
      rcases link with rfl | rfl
      · exact absurd rfl step.2.1
      · simp [SendResultUp6] at result
  case send6Refused req why' =>
    obtain rfl : why = why' := by simpa [Whole.whole, Rfc.ofSteps] using up
    rcases step.1 with ⟨-, -, rfl⟩ | result
    · rcases link with link | link <;> cases link
    have result := result (List.replicate req.length 0) List.length_replicate
    rcases link with rfl | rfl
    · exact absurd rfl result.2.1
    · simp [SendResultUp6] at result
  all_goals
    rename_i why' _ _ _
    obtain rfl : why = why' := by simpa [Whole.whole, Rfc.ofSteps] using up
    exact ⟨_, _, _, _, rfl, rfl, rfl⟩

/-- **It went down as a request for a next hop, and the link's error came up for it.** -/
theorem IpNativeRoutedStep.link_refused {c : fictionet_layer_ip.Config} {st st' : IpEvolvedState} {e : IpNativeRoutedEv}
    {why : StackBoundary.SendRefusal} (link : OfLink why) (step : IpNativeRoutedStep c st e st')
    (up : .refused why ∈ ipNativeRoutedUp c e) :
    ∃ req hop bytes tos, ipNativeRoutedAbove c e = [.request req] ∧ ipNativeRoutedDown c e = [.request hop bytes tos] ∧
      ipNativeRoutedBelow c e = [.unsent why] := by
  cases e with
  | evolved e =>
    obtain ⟨step, -⟩ := step
    cases e with
    | normal e =>
      obtain ⟨⟨-, _, ⟨_, step, -⟩, -⟩, -⟩ := step
      have some_ := of_refused up
      cases e <;> first | exact some_.elim | exact whole_link_refused link step up
    | routed e =>
      obtain ⟨-, -, -, -, -, _, ⟨_, step, -⟩, -⟩ := step
      exact whole_link_refused link step up
    | taken e =>
      obtain ⟨-, -, -, -, -, -, _, ⟨_, step, -⟩, -⟩ := step
      have some_ := of_refused up
      cases e <;> first | exact some_.elim | exact whole_link_refused link step up
    | routedWrap4 e =>
      obtain ⟨_, _, _, _, _, _, _, rfl, -⟩ := step
      cases up
    | routedWrap6 e =>
      obtain ⟨_, _, _, _, rfl, -⟩ := step
      cases up
    | setting e => cases e with
      | timeout ms ok => cases ok <;> simp [ipNativeRoutedUp, ipEvolvedUp, Whole.whole, Rfc.ofSteps] at up
      | _ => cases up
    | _ => cases up
  | inHost _ e =>
    obtain ⟨-, -, -, ⟨_, -, about⟩, _, _, _, -, ⟨_, step, -⟩, -⟩ := step
    have some_ := of_refused up
    obtain ⟨req, hop, bytes, tos, asked, gave, -⟩ : ∃ req hop bytes tos, ipEvolvedAbove c (.normal e) = [.request req] ∧
        ipEvolvedDown c (.normal e) = [.request hop bytes tos] ∧ ipEvolvedBelow c (.normal e) = [.unsent why] := by
      cases e <;> first | exact some_.elim | exact whole_link_refused link step up
    have asked : .request req ∈ ipEvolvedAbove c (.normal e) := by rw [asked]; exact .head _
    have gave : .request hop bytes tos ∈ ipEvolvedDown c (.normal e) := by rw [gave]; exact .head _
    rcases unsent_event asked gave with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp [sentTo, cameTo] at about
  | _ => cases up

#print axioms IpNativeRoutedStep.link_refused

end IpLayerTop
