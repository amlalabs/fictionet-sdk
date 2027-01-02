import IpLayer.Top.Inside.Refused
import StackProofs.Top.Control.Judged6
import StackProofs.Top.Glue.PollControlEnds

/-! # A datagram handed back inside the host is a judged step

A transport hands back what the host sent to itself. The error owed goes to the host itself, or there is a reason for none;
no limit on the rate of IPv4 errors is one (`errors4`). Or it was due, and the memory refused its octets. -/

open Aeneas.Std
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerTop
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open StackAccept

set_option autoImplicit false

namespace StackGlue.Poll

variable {c₀ : Config} {st st' : IpEvolvedState} {taken : TakenAddress} {now : U64} {p : List UInt8} {why : HandBack}

/-- **Over IPv4.** -/
theorem judged_handBack4_inside {owe : List StackBoundary.Frame} {limit limit' : icmp.Limit} {past : List Nat}
    (step : IpNativeRoutedStep c₀ st (.inHost now.val (.handBack4 now.val p .unicast why owe) taken)
      { st with q := { st.q with owed := st.q.owed ++ owe } })
    (message : RefusedMessage4 (insideHost (hostConfigTaking (st.hostConfig c₀) taken)) st.tried4 st.tried6 st.q now.val p
      .unicast true limit limit' owe)
    (handed : Handed4 (insideHost (hostConfigTaking (st.hostConfig c₀) taken)) p) (counted : ErrorsCounted limit now.val past)
    (own : ∀ f ∈ owe, taken.OnlySelf4 f.bytes) :
    JudgedStep c₀ st (.inHost now.val (.handBack4 now.val p .unicast why owe) taken)
      { st with q := { st.q with owed := st.q.owed ++ owe } } := by
  refine ⟨step, rfl, fun _ _ => ⟨⟨handed.well_formed.2.1, fun none_ => ⟨now, rfl, ?_⟩⟩, fun _ more added f inside => ?_, trivial,
    ⟨?_, ?_, ?_⟩, nofun, rfl, rfl, nofun, nofun, trivial⟩⟩
  · rcases message.silent none_ handed past counted with forbidden | gone | group | ⟨no, -⟩ | ring | noHop
    · exact .forbidden forbidden
    · exact .gone gone
    · exact .groupFrame group
    · cases no
    · exact .ring ring
    · exact .noHop fun ⟨hop, first⟩ => noHop ⟨hop, orderedFirstHop_tried6.mpr first⟩
  · obtain rfl : owe = more := List.append_cancel_left added
    obtain ⟨four, first⟩ := message.routed f inside
    refine ⟨now.val, .inr rfl, _, .inl rfl, ?_⟩
    rw [ite_eq_right (by unfold version; omega)]
    exact orderedFirstHop_tried6.mp first
  · intro _ _ is_; cases is_; trivial
  · intro _ is_ _; cases is_; exact ⟨rfl, rfl⟩
  · intro _ is_ _ f inside _; cases is_; exact ⟨_, rfl, own f inside, (message.routed f inside).2⟩

/-- **Over IPv6.** -/
theorem judged_handBack6_inside {owe : Option StackBoundary.Frame} (six : version p = 6)
    (step : IpNativeRoutedStep c₀ st (.inHost now.val (.handBack6 now.val p .unicast why owe) taken) st')
    (owed : st'.q.owed = st.q.owed ++ owe.toList)
    (goes : ∀ f ∈ owe.toList, byteAt f.bytes 0 / 16 = 6 ∧ OrderedFirstHopWithStatic (hostConfigTaking (st.hostConfig c₀) taken)
      st.tried4 st.tried6 st.q.paths now.val (key6 f.bytes) f.nextHop)
    (quiet : owe = none → IpLayerTop.QuietError6 (insideHost (st.hostConfig c₀)) st.tried4 st.tried6 st.q now.val p false) :
    JudgedStep c₀ st (.inHost now.val (.handBack6 now.val p .unicast why owe) taken) st' := by
  refine ⟨step, rfl, fun _ _ => ⟨⟨six, fun none_ => quietError6_reasons.mp (quiet none_)⟩, fun _ more added f inside => ?_, trivial,
    .other fun _ is_ => ?_, nofun, rfl, rfl, nofun, nofun, trivial⟩⟩
  · obtain rfl : owe.toList = more := List.append_cancel_left (owed.symm.trans added)
    obtain ⟨is6, first⟩ := goes f inside
    refine ⟨now.val, .inr rfl, _, .inr ⟨is6, rfl⟩, ?_⟩
    rw [ite_eq_left (show version f.bytes = 6 from is6)]
    exact orderedFirstHop_tried6.mp first
  · cases is_; exact id

/-- **The error was due when the memory refused its octets**, over either version. -/
theorem judged_lost_inside {no : Machines.Storage.Refusal}
    (step : IpNativeRoutedStep c₀ st (.inHost now.val (.refused (.handedBack now.val p .unicast why) no) taken) st')
    (owed : st'.q.owed = st.q.owed) (due : LossDue c₀ (fun _ _ => insideHost (hostConfigTaking (st.hostConfig c₀) taken))
      (insideHost (st.hostConfig c₀)) st (.handedBack now.val p .unicast why)) :
    JudgedStep c₀ st (.inHost now.val (.refused (.handedBack now.val p .unicast why) no) taken) st' :=
  ⟨step, rfl, fun _ _ => ⟨due, fun _ more added f inside => (by
      rw [List.append_right_eq_self.mp (added.symm.trans owed)] at inside
      cases inside), trivial, .other fun _ is_ => by cases is_; exact id, nofun, rfl, rfl, nofun, nofun, trivial⟩⟩

end StackGlue.Poll
