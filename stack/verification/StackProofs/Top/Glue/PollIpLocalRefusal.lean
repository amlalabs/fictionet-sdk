import IpLayer.Top.Form.Rfc

/-! # A SEND that IP refuses for a local network error is one that the link refused

IP has no such error of its own: its other refusals are `arguments`, `noRoute` and `tooLarge` (`SendResultUp4`,
`SendResultUp6`). -/

open Machines FictionetSpec.Ip FictionetSpec.Ip.Host IpLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

/-- The events of a SEND. -/
private def OfSend : Whole.Ev → Prop
  | .send4 .. | .send4Unsent .. | .send4Refused .. | .send6 .. | .send6Unsent .. | .send6Refused .. => True
  | _ => False

private theorem of_send {H : Whole.Hosts} {ch : Whole.Choices} {e : Whole.Ev} {why : StackBoundary.SendRefusal}
    (up : .refused why ∈ (Whole.whole H ch).up e) : OfSend e := by
  cases e <;> first
    | trivial
    | (simp only [Whole.whole, Rfc.ofSteps] at up; split at up <;> cases up; contradiction)
    | (rename_i ok; cases ok <;> cases up; contradiction)

private theorem link_refused {cfg : HostConfig} {ch : Whole.Choices} {q q' : Whole.State} {e : Whole.Ev}
    {H : Whole.Hosts} (step : Whole.Step cfg ch q e q') (up : .refused .localNetwork ∈ (Whole.whole H ch).up e) :
    ∃ req hop bytes tos, (Whole.whole H ch).above e = [.request req] ∧
      (Whole.whole H ch).down e = [.request hop bytes tos] ∧ (Whole.whole H ch).below e = [.unsent .localNetwork] := by
  have some_ := of_send up
  cases e <;> try exact some_.elim
  case send4 r _ u =>
    cases u with
    | sent => cases up
    | refused why =>
      obtain rfl : StackBoundary.SendRefusal.localNetwork = why := by simpa [Whole.whole, Rfc.ofSteps] using up
      obtain ⟨other, _, -, -, result, -⟩ := step
      cases r with
      | localError => exact absurd rfl other
      | sent => cases result
      | refused => simp [SendResultUp4] at result
  case send4Refused req why =>
    obtain rfl : StackBoundary.SendRefusal.localNetwork = why := by simpa [Whole.whole, Rfc.ofSteps] using up
    have result := (step.1 (List.replicate req.length 0) List.length_replicate).2
    simp [SendResultUp4] at result
  case send6 u =>
    cases u with
    | sent => cases up
    | refused why =>
      obtain rfl : StackBoundary.SendRefusal.localNetwork = why := by simpa [Whole.whole, Rfc.ofSteps] using up
      exact absurd rfl step.2.1
  case send6Refused req why =>
    obtain rfl : StackBoundary.SendRefusal.localNetwork = why := by simpa [Whole.whole, Rfc.ofSteps] using up
    exact absurd rfl (step.1 (List.replicate req.length 0) List.length_replicate).2.1
  all_goals
    rename_i why _ _ _
    obtain rfl : StackBoundary.SendRefusal.localNetwork = why := by simpa [Whole.whole, Rfc.ofSteps] using up
    exact ⟨_, _, _, _, rfl, rfl, rfl⟩

/-- **It went down as a request for a next hop, and the link's error came up for it.** -/
theorem ip_local_refusal {c : fictionet_layer_ip.Config} {st st' : IpEvolvedState} {e : IpNativeRoutedEv}
    (step : IpNativeRoutedStep c st e st') (up : .refused .localNetwork ∈ ipNativeRoutedUp c e) :
    ∃ req hop bytes tos, ipNativeRoutedAbove c e = [.request req] ∧ ipNativeRoutedDown c e = [.request hop bytes tos] ∧
      ipNativeRoutedBelow c e = [.unsent .localNetwork] := by
  cases e with
  | evolved e =>
    obtain ⟨step, -⟩ := step
    cases e with
    | normal e =>
      obtain ⟨⟨-, _, ⟨⟨_, step, -⟩, -⟩, -⟩, -⟩ := step
      have some_ := of_send up
      cases e <;> first | exact some_.elim | exact link_refused step up
    | routed e =>
      obtain ⟨-, -, -, -, -, _, ⟨⟨_, step, -⟩, -⟩, -⟩ := step
      exact link_refused step up
    | taken e =>
      obtain ⟨-, -, -, -, -, -, _, ⟨⟨_, step, -⟩, -⟩, -⟩ := step
      have some_ := of_send up
      cases e <;> first | exact some_.elim | exact link_refused step up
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
  | _ => cases up

end StackGlue.Poll
