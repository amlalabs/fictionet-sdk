import IpLayer.Top.Admission.Accept6
import StackProofs.Top.Control.Judged6
import StackProofs.Top.Glue.PollControlEnds

/-! # A step with IP's reason is a judged step

IP gives each step the reason the text asks for, and one more for silence: a slot smaller than 1500 octets on a link
with an MTU below 1280 (`SmallSlot6`). A covered packet lost for that has a reason of the text too. -/

open Aeneas.Std
open fictionet_layer_ip IpLayerHost IpLayerTop IpLayerAcceptance.Runs
open FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open StackAccept

set_option autoImplicit false

namespace StackGlue.Poll

variable {c₀ : Config} {st st' : IpEvolvedState} {e : IpNativeRoutedEv}

/-- Silence about a covered packet for a small slot has a reason of the text. -/
theorem Covered6.silent {ev : Whole.Ev} {p : List UInt8} {q : Whole.State} {address : TakenAddress}
    (covered : Covered6 c₀ ev p)
    (lost : ∃ group, ev = .recv6 p group .none ∨ ∃ k, ev = .completeReasm6 k p group .none)
    (small : SmallSlot6 (e.seen (hostConfigTaking (st.hostConfig c₀) address)) q p) :
    Silent6 (e.seen (hostConfigTaking (st.hostConfig c₀) address)) q p := by
  obtain ⟨narrow, group, position, field, walk, queueable, long⟩ := small
  have same : walked (e.seen (hostConfigTaking (st.hostConfig c₀) address)) p =
      walked (Hosted.host ⟨c₀, [], ⟨[], [], []⟩, [], [], [], []⟩) p := by
    rw [walked, walked, walkFrom_same (cfg := e.seen (hostConfigTaking (st.hostConfig c₀) address))
      (other := Hosted.host ⟨c₀, [], ⟨[], [], []⟩, [], [], [], []⟩) (by cases e <;> rfl) (by cases e <;> rfl)]
  refine .inr (.inr ⟨position, field, walk, queueable, ?_⟩)
  rcases covered lost (by cases e <;> exact narrow) group position field (same.symm.trans walk) with empty | far | past
  · exact .inl empty
  · exact .inr (.inl far)
  · exact .inr (.inr (.inl ⟨long, past⟩))

/-- What IP does before a packet, or when time passes, changes no settings. -/
theorem settingClock_of_between {now : Nat} (between : Between now e) : e.settingClock = none := by
  cases e with
  | evolved e => cases e <;> first | rfl | exact between.elim
  | _ => rfl

/-- Nor does IP take a Redirect then. -/
theorem inOrder4_of_between {now : Nat} (between : Between now e) : e.InOrder4 st := by
  cases e <;> trivial

/-- **A step with IP's reason, about no refused datagram, is a judged step.** -/
theorem JudgedStep.of_reasoned (one : ReasonedStep c₀ st e st') (untold : ipNativeRoutedAbove c₀ e = [])
    (whole : e.partInside = false) (unset : e.settingClock = none) (joined : e.InOrder4 st) :
    JudgedStep c₀ st e st' := by
  refine ⟨one.1, unset, fun known log =>
    have told := explained_of_reasoned (errors4 log) one untold
    ⟨told.1, told.2, ?_, answered4_of_reasoned one, .none one.1 (by simp [untold]), ?_⟩⟩
  swap
  · cases is_ : wholeEvent e with
    | none => exact .of_none is_ whole (fun _ set_ => nomatch unset.symm.trans set_) joined
    | some ev =>
      refine .of_whole is_ ?_ whole
      have reason := one.2.1
      unfold Reasoned6 at reason
      rw [rule_of_wholeEvent is_] at reason
      cases ev <;> first | rfl | exact reason.elim
  obtain ⟨-, reason, -⟩ := one
  unfold Arrived
  rw [← seen_eq_seenBy]
  rw [answerable6_tried]
  cases is_ : wholeEvent e with
  | none => trivial
  | some ev =>
    unfold Reasoned6 at reason
    rw [rule_of_wholeEvent is_] at reason
    cases ev with
    | recv6 p group out =>
      cases out with
      | none => exact reason.elim id ((known _ p is_ rfl).silent ⟨group, .inl rfl⟩)
      | _ => exact reason
    | completeReasm6 k p group out =>
      cases out with
      | none => exact reason.elim id ((known _ p is_ rfl).silent ⟨group, .inr ⟨k, rfl⟩⟩)
      | _ => exact reason
    | expireReasm4 | expireReasm6 | refused => trivial
    | reject6 _ _ _ _ owe | completeReasmReject6 _ _ _ _ _ owe =>
      cases owe with
      | none => exact reason.1
      | some _ => exact reason
    | icmp4 | completeReasmIcmp4 | handBack4 | send4 | send6 | out | advice => exact reason.elim
    | _ => exact reason

end StackGlue.Poll
