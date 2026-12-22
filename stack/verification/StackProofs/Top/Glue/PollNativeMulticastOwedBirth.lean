import StackProofs.Top.Glue.PollNativeMulticastOwedReadback
import StackProofs.Top.Glue.PollPublicMulticastApplication

/-! Exact native group-call provenance for the optional newly owed frame. -/

open Aeneas.Std Result fictionet_stack
open FictionetSpec.Ip IpLayerQueue
open StackEffect.Tx (ipMem)
open IpLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- Read the one possible new frame at the native append position. The packet
body witness describes the actual encoded control message. -/
theorem MulticastReceipt.birth_readback
    {call : MulticastCall} {before after : Stack R MB}
    {prior owed : List StackBoundary.Frame} {answer : Bool}
    (receipt : MulticastReceipt call before prior answer after owed)
    (cfg : Ipv6Config) :
    prior <+: owed ∧
      ((owed[prior.length]? = none ∧ owed = prior) ∨
       (owed[prior.length]? = some (call.frame before.ip) ∧
        owed = prior ++ [call.frame before.ip] ∧
        MulticastMessage cfg before.ip call (call.octets before.ip))) := by
  have typed : answer = true → MulticastMessage cfg before.ip call (call.octets before.ip) := by
    intro yes
    subst answer
    exact receipt.message cfg
  cases receipt with
  | refused => exact ⟨⟨[], by simp⟩, .inl ⟨by simp, rfl⟩⟩
  | ringFull => exact ⟨⟨[], by simp⟩, .inl ⟨by simp, rfl⟩⟩
  | queued => exact ⟨⟨_, rfl⟩, .inr ⟨by simp, rfl, typed rfl⟩⟩

/-- The literal call supplies the returned ring and the provenance of each
frame that was appended. A call without a birth preserves the whole list. -/
theorem multicast_call_owed_birth_of_run
    {call : MulticastCall} {before after : Stack R MB}
    {prior : List StackBoundary.Frame} {answer : Bool}
    (ready : MulticastReady before.ip prior)
    (run : call.run before = ok (answer, after))
    (cfg : Ipv6Config) :
    ∃ owed, MulticastReceipt call before prior answer after owed ∧
      Owes (ipMem R MB) after.ip.host.icmp owed ∧
      prior <+: owed ∧
      ((owed[prior.length]? = none ∧ owed = prior) ∨
       (owed[prior.length]? = some (call.frame before.ip) ∧
        owed = prior ++ [call.frame before.ip] ∧
        MulticastMessage cfg before.ip call (call.octets before.ip))) := by
  obtain ⟨owed, receipt, _⟩ := multicast_call_receipt ready run
  exact ⟨owed, receipt, receipt.owes ready.owes, receipt.birth_readback cfg⟩

#print axioms MulticastReceipt.birth_readback
#print axioms multicast_call_owed_birth_of_run

end StackGlue.Poll
