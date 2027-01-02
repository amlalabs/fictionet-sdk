import IpLayer.Top.Form.InsideMove
import IpLayer.Top.Inside.Arrive
import IpLayer.Top.Runs.OwnClock
import StackProofs.Top.Control.Reasoned6

/-! # What arrives inside the host is a judged step

The arrival of a packet the host sent to itself leaves the rules' state as it was, so it makes no message owed. -/

open Aeneas.Std
open fictionet_layer_ip IpLayerHost IpLayerTop
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open StackAccept

set_option autoImplicit false

namespace StackGlue.Poll

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {c₀ : Config} {h : Hosted} {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {st : IpEvolvedState} {now : U64}
  {came : Whole.Below} {a : ArrivalAnswer} {host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {ev : Whole.Ev}
  {taken : TakenAddress}

/-- An event about a datagram to the host itself that takes one from below takes nothing from above. -/
theorem above_of_below (about : sentTo ev ≠ none ∨ cameTo ev ≠ none)
    (below : ipEvolvedBelow c₀ (.normal ev) = [came]) : ipEvolvedAbove c₀ (.normal ev) = [] := by
  cases ev with
  | refused lost => cases lost <;> first | rfl | cases below
  | _ => first | rfl | exact absurd rfl (about.resolve_left (· rfl)) | cases below

/-- What arrives inside the host is not refused there. -/
theorem _root_.IpLayerTop.CameInside.accepted (inside : CameInside mem c₀ h s st now came a host ev taken) :
    (IpNativeRoutedEv.inHost now.val ev taken).refusedInside = false := by
  have below := inside.below
  cases ev with
  | refused lost => cases lost <;> rfl
  | _ => first | rfl | cases below

/-- **The arrival is a judged step.** -/
theorem _root_.IpLayerTop.CameInside.judged (inside : CameInside mem c₀ h s st now came a host ev taken) :
    JudgedStep c₀ st (.inHost now.val ev taken) st := by
  have untold : ipNativeRoutedAbove c₀ (.inHost now.val ev taken) = [] := by
    obtain ⟨_, _, move, -⟩ := inside.step.inside
    exact above_of_below move.about inside.below
  rcases inside.reason with reasoned | ⟨_, _, _, _, _, rfl⟩
  · refine .of_reasoned ⟨inside.step, reasoned, fun _ _ _ more same f member => ?_⟩ untold inside.whole rfl trivial
    rw [List.self_eq_append_right.mp same] at member
    cases member
  · refine ⟨inside.step, rfl, fun _ _ => ⟨trivial, routedOwn_of_none inside.step rfl, trivial, ⟨?_, ?_, ?_⟩,
      .none inside.step (by simp [untold]), rfl, inside.whole, nofun, nofun, trivial⟩⟩
    · intro _ _ is_; cases is_; trivial
    · intro _ is_ _; cases is_; exact ⟨(List.append_nil _).symm, rfl⟩
    · intro _ is_ _ f member; cases is_; cases member

end StackGlue.Poll
