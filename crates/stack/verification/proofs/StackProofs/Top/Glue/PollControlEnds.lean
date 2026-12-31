import IpLayer.Top.Form.InsideMove
import IpLayer.Top.Routed.Reasons6
import IpLayer.Top.Routes.SameRows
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

/-- The path of the answer to an IPv6 packet has the same first hops with the routes in the order tried. -/
theorem answerable6_tried (st : IpEvolvedState) : Answerable6 st = fun cfg p =>
    ∃ hop, OrderedFirstHopWithStatic cfg st.tried4 st.tried6 st.q.paths st.q.aged (answerTo6 p) hop := by
  funext cfg p
  exact propext (exists_congr fun _ =>
    ⟨.same_rows nofun fun _ => mem_triedOrder.symm, .same_rows nofun fun _ => mem_triedOrder⟩)

/-- The reasons for which none may go, read off the native report, are those of the text. -/
theorem noError6_reasons {cfg : HostConfig} {st : IpEvolvedState} {now : Nat} {p : List UInt8} {group : Bool}
    (none_ : IpLayerTop.NoError6 cfg st.tried4 st.tried6 st.q now p group) :
    StackAccept.NoError6 cfg st now p group := by
  rcases none_ with forbidden | limit | noHop | noAddress
  · exact .forbidden forbidden
  · exact .limit limit
  · exact .noHop fun ⟨hop, first⟩ => noHop ⟨hop, first.same_rows nofun fun _ => mem_triedOrder.symm⟩
  · exact .noAddress noAddress

/-- So are the reasons for silence about a refused datagram. -/
theorem quietError6_reasons {cfg : HostConfig} {st : IpEvolvedState} {now : Nat} {p : List UInt8} {group : Bool}
    (quiet : IpLayerTop.QuietError6 cfg st.tried4 st.tried6 st.q now p group) :
    StackAccept.QuietError6 cfg st now p group :=
  quiet.elim (fun none_ => .noError (noError6_reasons none_)) .ring

/-- The reasons for a silent end read off the native record are those of the text. -/
theorem quietEnd6_reasons {st : IpEvolvedState} {now : Nat} {r : FictionetSpec.Ip.Host.Reassembly}
    (quiet : IpLayerTop.QuietEnd6 (st.hostConfig c₀) st.tried4 st.tried6 st.q now r) :
    StackAccept.QuietEnd6 c₀ st now r := by
  rcases quiet with first | overlap | ⟨z, first, quiet⟩
  · exact .noFirst first
  · exact .overlap overlap
  · exact .noError z first (noError6_reasons quiet)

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
      | none => exact fun unknown => seen_eq_seenBy e _ ▸ quietError6_reasons (reason.2 unknown)
    | _ => trivial

/-- A step with the reason IP gives makes no IPv4 message but the error for a reassembly it ends. -/
theorem answered4_of_reasoned {st st' : IpEvolvedState} {e : IpNativeRoutedEv} (one : ReasonedStep c₀ st e st') :
    Answered4 c₀ st e st' := by
  obtain ⟨step, reason, routed⟩ := one
  by_cases ends : ∃ now k owe, wholeEvent e = some (.expireReasm4 now k owe)
  · obtain ⟨now, k, owe, is_⟩ := ends
    have kept : st'.q.owed = st.q.owed ++ owe := by
      cases e with
      | evolved e =>
        obtain ⟨step, evolved, -⟩ := step
        cases e <;> cases is_ <;> first
          | exact (Bool.false_ne_true evolved.symm).elim
          | (obtain ⟨-, -, -, -, -, -, _, ⟨_, ended, rfl⟩, rfl⟩ := step
             obtain ⟨_, facts⟩ := step_expire_reasm4_facts (takenStep_plain rfl ended)
             rw [facts.state_eq])
      | inHost =>
        cases is_
        obtain ⟨_, _, move, -⟩ := step.inside
        exact move.about.elim (absurd rfl) (absurd rfl)
      | _ => cases is_
    refine ⟨fun _ _ rule => ?_, fun _ known _ => ?_, fun _ known _ f inside four => ?_⟩
    · cases (rule_of_wholeEvent is_).symm.trans rule; trivial
    · cases is_.symm.trans known; exact kept
    · cases is_.symm.trans known
      obtain ⟨at_, ⟨_, no⟩ | time, first⟩ := routed _ _ (rule_of_wholeEvent is_) _ kept f inside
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
    | evolved e => cases e <;> (try cases ‹Whole.Ev›) <;> first | exact False.elim between |
        exact ⟨rfl, trivial, rfl, rfl, nofun, nofun⟩
    | orderedExpire4 => exact ⟨rfl, trivial, rfl, rfl, nofun, nofun⟩
    | routedRedirect4 | inHost => exact False.elim between
  exact ⟨one.1, fun log =>
    have told := explained_of_reasoned (errors4 log) one rest.1
    ⟨told.1, told.2, rest.2.1, answered4_of_reasoned one, .none one.1 (by simp [rest.1]), rest.2.2⟩⟩

end StackGlue.Poll
