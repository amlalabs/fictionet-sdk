import StackProofs.Top.Glue.PollControlRefusedV6
import StackProofs.Top.Glue.PollNativeEndReason6

/-! # The timer ends an IPv6 reassembly

The host owes a Time Exceeded to a first hop of its path, or has one of the reasons of
`StackAccept.QuietEnd6` for none. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip IpLayerWire IpLayerHost IpLayerTop
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackAccept

set_option autoImplicit false

namespace StackGlue.Poll

variable {c₀ : Config}

/-- The end of an IPv6 reassembly, with its reason or its route, has all three. -/
theorem controlled_expireReasm6 {past : List Nat} {st st' : IpEvolvedState} {now : Nat}
    {k : Key} {owe : Option StackBoundary.Frame} (clock : U64) (sg6 : Option U128)
    (step : IpNativeRoutedStep c₀ st (routedEv6 (.expireReasm6 now k owe) clock.val sg6) st')
    (reason : EndReason6 (st.hostConfig c₀) st.routes4 st.routes6 st.q now k owe) :
    Accounted c₀ past st (routedEv6 (.expireReasm6 now k owe) clock.val sg6) st' := by
  have event : wholeEvent (routedEv6 (.expireReasm6 now k owe) clock.val sg6) = some (.expireReasm6 now k owe) := by
    cases sg6 <;> rfl
  have address : takenIn (routedEv6 (.expireReasm6 now k owe) clock.val sg6) = {} := by cases sg6 <;> rfl
  have timed : ipNativeRoutedTime c₀ (routedEv6 (.expireReasm6 now k owe) clock.val sg6) = some now := by
    cases sg6 <;> rfl
  refine ⟨?_, ?_, by unfold Arrived; rw [event]; trivial⟩
  · unfold Explained
    rw [event]
    cases owe with
    | none =>
      obtain ⟨r, member, quiet⟩ := reason.1 rfl
      exact ⟨r, member, quietEnd6_reasons quiet⟩
    | some _ => trivial
  · intro _ more added f member
    have goes := owed_only (expireReasm6_owed step) reason.2 added f member
    refine ⟨now, .inr timed, ?_⟩
    rw [show version f.bytes = 6 from goes.1, ite_eq_left rfl, address, hostConfigTaking_none]
    exact goes.2

#print axioms controlled_expireReasm6

end StackGlue.Poll
