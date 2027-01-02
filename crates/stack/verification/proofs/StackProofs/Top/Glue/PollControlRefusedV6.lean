import IpLayer.Top.Routed.Event6
import StackProofs.Top.Control.Judged6
import StackProofs.Top.Glue.PollControlEnds

/-! # A refused IPv6 datagram is explained

A transport refuses a datagram of an IPv6 packet, whole or put together from fragments. The host
owes a Destination Unreachable about it to a first hop of its path, has one of the five reasons
of `StackAccept.QuietError6` for none, or loses it because its memory refused the octets. -/

open Aeneas.Std
open fictionet_layer_ip IpLayerTop
open FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open StackAccept

set_option autoImplicit false

namespace StackGlue.Poll

variable {c₀ : Config} {st st' : IpEvolvedState} {t : U64} {p : List UInt8} {link : StackBoundary.LinkCast}
  {why : HandBack} {ev : Whole.Ev} {address : TakenAddress}

/-- The event of a refused IPv6 datagram is a judged step: with IP's reason when nothing is owed for it, or the message was due when
the memory refused its octets. -/
theorem judged_back6 (one : ReasonedStep c₀ st (routedEv ev t address none) st') (six : version p = 6)
    (back : (∃ owe, ev = .handBack6 t.val p link why owe ∧ (owe = none →
        IpLayerTop.QuietError6 (st.hostConfig c₀) st.tried4 st.tried6 st.q t.val p (link != .unicast))) ∨
      ∃ no, ev = .refused (.handedBack t.val p link why) no ∧
        ¬ IpLayerTop.QuietError6 (st.hostConfig c₀) st.tried4 st.tried6 { st.q with errors6 := [] } t.val p (link != .unicast)) :
    JudgedStep c₀ st (routedEv ev t address none) st' := by
  have is_ : wholeEvent (routedEv ev t address none) = some ev := by unfold routedEv; split <;> rfl
  have explained : ∀ log, Explained c₀ log st (routedEv ev t address none) := fun _ => by
    unfold Explained
    rw [is_, ← seen_eq_seenBy, routedEv_seen]
    rcases back with ⟨_, rfl, quiet⟩ | ⟨_, rfl, due⟩
    · exact ⟨six, fun none_ => quietError6_reasons.mp (quiet none_)⟩
    · dsimp only [LossDue]
      rw [ite_eq_left six]
      exact mt quietError6_reasons.mpr due
  rcases back with ⟨_, rfl, -⟩ | ⟨_, rfl, -⟩ <;> (
    refine ⟨one.1, by unfold routedEv; split <;> rfl, fun _ log => ⟨explained _, fun _ more is f inside => ?_, ?_,
      .other fun ev known => ?_,
      (fun _ _ _ _ _ _ known => nomatch is_.symm.trans known), .of_whole is_ rfl (by unfold routedEv; split <;> rfl)⟩⟩
    · obtain ⟨now, time, first⟩ := one.2.2 _ _ (rule_of_wholeEvent is_) more is f inside
      exact ⟨now, time.imp_left And.left, _, .inl rfl, by rw [← seen_eq_seenBy]; exact orderedFirstHop_tried6.mp first⟩
    · unfold Arrived
      rw [is_]
      trivial
    · cases is_.symm.trans known; exact id)

end StackGlue.Poll
