import IpLayer.Top.Routed.Event6
import StackProofs.Top.Control.Judged6
import StackProofs.Top.Glue.PollControlEnds

/-! # A refused IPv6 datagram is explained

A transport refuses a datagram of an IPv6 packet, whole or put together from fragments. The host
owes a Destination Unreachable about it to a first hop of its path, or has one of the five reasons
of `StackAccept.QuietError6` for none. -/

open Aeneas.Std
open fictionet_layer_ip IpLayerTop
open FictionetSpec.Ip.Host.Whole
open StackAccept

set_option autoImplicit false

namespace StackGlue.Poll

variable {c₀ : Config} {st st' : IpEvolvedState} {t : U64} {p : List UInt8} {link : StackBoundary.LinkCast}
  {why : HandBack} {owe : Option StackBoundary.Frame} {address : TakenAddress}

/-- The event of a refused IPv6 datagram, with IP's reason when nothing is owed for it, is a judged step. -/
theorem judged_handBack6
    (one : ReasonedStep c₀ st (routedEv (.handBack6 t.val p link why owe) t address none) st') (six : version p = 6)
    (quiet : owe = none →
      IpLayerTop.QuietError6 (st.hostConfig c₀) st.tried4 st.tried6 st.q t.val p (link != .unicast)) :
    JudgedStep c₀ st (routedEv (.handBack6 t.val p link why owe) t address none) st' := by
  have is_ : wholeEvent (routedEv (.handBack6 t.val p link why owe) t address none) =
      some (.handBack6 t.val p link why owe) := by unfold routedEv; split <;> rfl
  refine ⟨one.1, fun _ _ => ⟨?_, fun _ more is f inside => ?_, ?_, .other fun ev known => ?_,
    (fun _ _ _ _ _ _ known => nomatch is_.symm.trans known), leavesRoute_of_whole is_ rfl, by unfold routedEv; split <;> rfl,
    fun _ same => absurd same (settingClock_of_whole is_)⟩⟩
  · unfold Explained
    rw [is_]
    exact ⟨six, fun none_ => quietError6_reasons (by rw [← seen_eq_seenBy, routedEv_seen]; exact quiet none_)⟩
  · obtain ⟨now, time, first⟩ := one.2.2 _ _ (rule_of_wholeEvent is_) more is f inside
    exact ⟨now, time.imp_left And.left, _, .inl rfl, by rw [← seen_eq_seenBy]; exact orderedFirstHop_tried6.mp first⟩
  · unfold Arrived
    rw [is_]
    trivial
  · cases is_.symm.trans known; exact id

end StackGlue.Poll
