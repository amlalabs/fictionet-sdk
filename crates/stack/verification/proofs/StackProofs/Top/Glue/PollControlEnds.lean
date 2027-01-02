import IpLayer.Top.Admission.Accept6
import IpLayer.Top.Error4.Refusal
import IpLayer.Top.Form.InsideMove
import IpLayer.Top.Routed.Reasons6
import IpLayer.Top.Routes.SameRows
import StackProofs.Acceptance.LostStep
import StackProofs.Top.Glue.PollControlRunSteps

/-! # The reasons IP gives for its errors are those of the text

A reassembly whose time is over ends with a Time Exceeded to a first hop of its path. For the end of an IPv6
reassembly with none the host has one of the reasons of `StackAccept.QuietEnd6`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerTop
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open StackAccept
open IpLayerAcceptance.Runs (walked)

set_option autoImplicit false

namespace StackGlue.Poll

variable {c₀ : Config}

/-- The path of the answer to an IPv6 packet has the same first hops with the routes in the order tried. -/
theorem answerable6_tried (st : IpEvolvedState) : Answerable6 st = fun cfg p =>
    ∃ hop, OrderedFirstHopWithStatic cfg st.tried4 st.tried6 st.q.paths st.q.aged (answerTo6 p) hop := by
  funext cfg p
  exact propext (exists_congr fun _ =>
    ⟨.same_rows nofun fun _ => mem_triedOrder.symm, .same_rows nofun fun _ => mem_triedOrder⟩)

/-- The reasons for which none may go, read off the native report, are those of the text. -/
theorem noError6_reasons {cfg : HostConfig} {st : IpEvolvedState} {now : Nat} {p : List UInt8} {group : Bool} :
    IpLayerTop.NoError6 cfg st.tried4 st.tried6 st.q now p group ↔ StackAccept.NoError6 cfg st now p group := by
  constructor
  · rintro (forbidden | limit | noHop | noAddress)
    · exact .forbidden forbidden
    · exact .limit limit
    · exact .noHop fun ⟨hop, first⟩ => noHop ⟨hop, first.same_rows nofun fun _ => mem_triedOrder.symm⟩
    · exact .noAddress noAddress
  · rintro (forbidden | limit | noHop | noAddress)
    · exact .inl forbidden
    · exact .inr (.inl limit)
    · exact .inr (.inr (.inl fun ⟨hop, first⟩ => noHop ⟨hop, first.same_rows nofun fun _ => mem_triedOrder⟩))
    · exact .inr (.inr (.inr noAddress))

/-- So are the reasons for silence about a refused datagram. -/
theorem quietError6_reasons {cfg : HostConfig} {st : IpEvolvedState} {now : Nat} {p : List UInt8} {group : Bool} :
    IpLayerTop.QuietError6 cfg st.tried4 st.tried6 st.q now p group ↔ StackAccept.QuietError6 cfg st now p group :=
  ⟨(·.elim (.noError <| noError6_reasons.mp ·) .ring), fun quiet => by
    cases quiet with
    | noError none_ => exact .inl (noError6_reasons.mpr none_)
    | ring full => exact .inr full⟩

/-- The reasons for a silent end read off the native record are those of the text. -/
theorem quietEnd6_reasons {st : IpEvolvedState} {now : Nat} {r : FictionetSpec.Ip.Host.Reassembly}
    (quiet : IpLayerTop.QuietEnd6 (st.hostConfig c₀) st.tried4 st.tried6 st.q now r) :
    StackAccept.QuietEnd6 c₀ st now r := by
  rcases quiet with first | overlap | ⟨z, first, quiet⟩
  · exact .noFirst first
  · exact .overlap overlap
  · exact .noError z first (noError6_reasons.mp quiet)

/-- With no error before it and the longest MTU, only IP's own reasons are left for none about a refused IPv4 datagram. -/
theorem noErrorBack4_of_quiet {cfg : HostConfig} {st : IpEvolvedState} {at_ : U64} {p : List UInt8} {link : StackBoundary.LinkCast}
    {own : Bool} (quiet : QuietRefusal4 { c₀ with mtu := 65535#usize } cfg st [] at_ p link) :
    NoErrorBack4 cfg st.tried4 st.tried6 st.q at_.val p link own [] := by
  cases quiet with
  | forbidden h => exact .inl h
  | gone h => exact .inr (.inl h)
  | groupFrame h => exact .inr (.inr (.inl h))
  | limit h => exact absurd (fun _ _ => (List.length_filter_le _ _).trans (Nat.le_add_right_of_le
      (show 1 ≤ ipChoices.burst by simp [ipChoices, RfcFormIpReading.ipHostChoices]))) h
  | ring h => exact .inr (.inr (.inr (.inr (.inl h))))
  | noHop h => exact .inr (.inr (.inr (.inr (.inr fun ⟨hop, first⟩ => h ⟨hop, orderedFirstHop_tried6.mp first⟩))))
  | tooLong h =>
    have h : 65535 < 28 + min (datagram4 p).length (v4HeaderLen p + 8) := h
    unfold v4HeaderLen v4Ihl at h
    omega

/-- What the message asks for does not depend on the address the host takes in for it. -/
theorem _root_.IpLayerTop.Asks6.bare {host : HostConfig} {taken : TakenAddress} {p : List UInt8} (group : Bool)
    (asks : Asks6 (hostConfigTaking host taken) p) : AsksForMessage host (.input (.ipv6 p group)) := by
  rcases asks with ⟨-, position, walk, asks⟩ | stops
  · rw [walked, walkFrom_taking] at walk
    exact .inl ⟨position, walk, asks⟩
  · exact .inr stops

/-- A message that IP lost, about no refused datagram, was due for the reason IP gives. -/
theorem lossDue_of_reasoned {st st' : IpEvolvedState} {e : IpNativeRoutedEv} {lost : Lost} {no : Machines.Storage.Refusal}
    (one : ReasonedStep c₀ st e st') (is_ : wholeEvent e = some (.refused lost no)) (untold : ipNativeRoutedAbove c₀ e = [])
    {cfg4 : List UInt8 → U64 → HostConfig} : LossDue c₀ cfg4 (seenBy e (st.hostConfig c₀)) st lost := by
  obtain ⟨step, reason, -⟩ := one
  obtain ⟨_, _, loses⟩ := IpNativeRoutedStep.loses step is_
  have seen : (∀ t p link why, lost ≠ .handedBack t p link why) → ∀ cfg, seenBy e cfg = cfg := fun other cfg => by
    cases e with
    | inHost =>
      obtain rfl := Option.some.inj is_
      obtain ⟨-, -, -, ⟨_, _, about⟩, -⟩ := step
      cases lost <;> first | exact absurd rfl (other _ _ _ _) | simp [sentTo, cameTo] at about
    | _ => rfl
  unfold Reasoned6 at reason
  rw [rule_of_wholeEvent is_] at reason
  simp only [seen_eq_seenBy] at reason ⊢
  cases lost with
  | answer b =>
    rw [seen nofun] at reason ⊢
    cases b with
    | input packet =>
      cases packet with
      | ipv4 => exact loses.1.2.2.2.2.1
      | ipv6 _ group => exact reason.bare group
      | failure => exact loses.1.elim
    | _ => exact loses.1.elim
  | handedBack =>
    cases e with
    | evolved e => cases e <;> cases is_ <;> first | exact absurd rfl step.1.1.1 | cases untold
    | inHost => cases is_; cases untold
    | _ => cases is_
  | completed k =>
    rw [seen nofun] at reason ⊢
    obtain ⟨r, n, z, body, code, there, finished, bytes, ecn, asks⟩ := reason
    refine ⟨r, n, z, body, code, there, finished, bytes, ecn, ?_⟩
    cases k with
    | v4 => exact asks
    | v6 => exact asks.bare z.linkGroup
  | ended now k =>
    rw [seen nofun] at reason ⊢
    intro r z there first
    have due := reason r z there first
    cases k with
    | v4 => exact due
    | v6 => exact mt noError6_reasons.mpr due

/-- A step with the reason IP gives, about no refused datagram, is explained, and its message goes by its route. -/
theorem explained_of_reasoned {st st' : IpEvolvedState} {e : IpNativeRoutedEv} (past : List Nat)
    (one : ReasonedStep c₀ st e st') (untold : ipNativeRoutedAbove c₀ e = []) :
    Explained c₀ past st e ∧ RoutedOwn c₀ st st' e := by
  obtain ⟨step, reason, routed⟩ := one
  cases is_ : wholeEvent e with
  | none => exact ⟨by simp only [Explained, is_], fun known => absurd is_ known⟩
  | some ev =>
    have rule := rule_of_wholeEvent is_
    refine ⟨?_, fun _ more added f inside =>
      (routed _ _ rule more added f inside).imp fun _ goes =>
        ⟨goes.1.imp_left And.left, _, .inl (seen_eq_seenBy ..), orderedFirstHop_tried6.mp goes.2⟩⟩
    unfold Reasoned6 at reason
    rw [rule] at reason
    unfold Explained
    rw [is_]
    cases ev with
    | handBack4 | handBack6 =>
      cases e with
      | evolved e => cases e <;> cases is_ <;> first | exact absurd rfl step.1.1.1 | cases untold
      | inHost => cases is_; cases untold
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
      | none => exact fun unknown => seen_eq_seenBy e _ ▸ quietError6_reasons.mp (reason.2 unknown)
    | refused => exact lossDue_of_reasoned ⟨step, by unfold Reasoned6; rw [rule]; exact reason, routed⟩ is_ untold
    | _ => trivial

/-- A step with the reason IP gives makes no IPv4 message but the error for a reassembly it ends. -/
theorem answered4_of_reasoned {st st' : IpEvolvedState} {e : IpNativeRoutedEv} (one : ReasonedStep c₀ st e st') :
    Answered4 c₀ st e st' := by
  obtain ⟨step, reason, routed⟩ := one
  by_cases ends : ∃ now k owe, wholeEvent e = some (.expireReasm4 now k owe)
  · obtain ⟨now, k, owe, is_⟩ := ends
    have kept : Adds4 st.q (.expireReasm4 now k owe) st'.q := by
      cases e with
      | evolved e =>
        obtain ⟨step, evolved, -⟩ := step
        cases e <;> cases is_ <;> first
          | exact (Bool.false_ne_true evolved.symm).elim
          | (obtain ⟨-, -, -, -, -, -, _, ⟨_, ended, rfl⟩, rfl⟩ := step
             obtain ⟨_, facts⟩ := step_expire_reasm4_facts (takenStep_plain rfl ended)
             rw [facts.state_eq]; exact ⟨rfl, rfl⟩)
      | inHost =>
        cases is_
        obtain ⟨_, _, move, -⟩ := step.inside
        exact move.about.elim (absurd rfl) (absurd rfl)
      | _ => cases is_
    refine ⟨fun _ _ rule => ?_, fun _ known _ => ?_, fun _ known _ f inside four => ?_⟩
    · cases (rule_of_wholeEvent is_).symm.trans rule; trivial
    · cases is_.symm.trans known; exact kept
    · cases is_.symm.trans known
      obtain ⟨at_, ⟨_, no⟩ | time, first⟩ := routed _ _ (rule_of_wholeEvent is_) _ kept.owed f inside
      · cases no
      · rw [ite_eq_right (by omega)] at first
        unfold Reasoned6 at reason
        rw [rule_of_wholeEvent is_] at reason
        exact ⟨at_, time, reason f inside, seen_eq_seenBy e _ ▸ first⟩
  · refine .other fun ev is_ asks => ?_
    unfold Reasoned6 at reason
    rw [rule_of_wholeEvent is_] at reason
    cases ev <;> first | exact asks | exact reason | exact ends ⟨_, _, _, is_⟩

/-- An event without a packet, with the reason IP gives, is accounted for. -/
theorem accountedStep_of_reasoned {st st' : IpEvolvedState} {e : IpNativeRoutedEv} {t : Nat}
    (one : ReasonedStep c₀ st e st') (between : Between t e) : AccountedStep c₀ st e st' := by
  have rest : ipNativeRoutedAbove c₀ e = [] ∧ Arrived c₀ st e ∧ Orderly c₀ st e := by
    cases e with
    | evolved e => cases e <;> (try cases ‹Whole.Ev›) <;> (try cases ‹Lost›) <;>
        first | exact False.elim between | exact ⟨rfl, trivial, rfl, rfl, nofun, nofun, trivial⟩
    | orderedExpire4 => exact ⟨rfl, trivial, rfl, rfl, nofun, nofun, trivial⟩
    | routedRedirect4 | inHost => exact False.elim between
  exact ⟨one.1, fun log =>
    have told := explained_of_reasoned (errors4 log) one rest.1
    ⟨told.1, told.2, rest.2.1, answered4_of_reasoned one, .none one.1 (by simp [rest.1]), rest.2.2⟩⟩

end StackGlue.Poll
