import StackProofs.Top.Glue.PollEntryIpSettingEvents
import StackProofs.Top.Glue.PollEntryIpCommitNative
import IpLayer.Top.Admission.Recheck
import StackProofs.Top.Glue.PollNativeIpAdmissionStack
import StackProofs.Effect.Stack.SetAnyIp

/-! `Stack::set_any_ip` does what its RFC event says, with `any_ip` on or off before and after. -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open fictionet_stack fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerSend
open FictionetSpec.Ip FictionetSpec.Ip.Host
open StackEffect.Tx (ipMem)
open IpLayerTop

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory}

/-- IP after `set_any_ip` is IP before it but for the setting and the owed messages, and waits for nothing. -/
structure AnyIpKept (before out : stackOn! lm im) (on : Bool) : Prop where
  ip : out.ip = { before.ip with
    host := { before.ip.host with config := { before.ip.host.config with any_ip := on }, icmp := out.ip.host.icmp }
    deferred_at := core.num.U64.MAX, retry := none }
  count : out.ip.host.icmp.count = before.ip.host.icmp.count
  most : out.ip.host.icmp.most = before.ip.host.icmp.most
  size : out.ip.host.icmp.size = before.ip.host.icmp.size
  clock : out.last_now = before.last_now

theorem stack_set_any_ip_kept {before out : stackOn! lm im} {on : Bool} {floor : Nat}
    (bounds : IpLiveBounds before.ip floor) {frames : List StackBoundary.Frame}
    (owed : Owes (ipMem im) before.ip.host.icmp frames)
    (run : Stack.set_any_ip lm.mem im.mem before on = ok out) : AnyIpKept before out on := by
  let host : StackDifftest.StackHost im :=
    { before.ip.host with config := { before.ip.host.config with any_ip := on } }
  have reads := ipAdmissionView_reads host bounds.v4Len bounds.v6Len
  obtain ⟨host4, run4, frame4, count4, most4, size4, _, owes4, reads4⟩ :=
    reads.recheck_run bounds.memLaws before.last_now .V4 owed bounds.icmpCountHalf
  obtain ⟨host6, run6, frame6, count6, most6, size6, _, _, _⟩ :=
    reads4.recheck_run bounds.memLaws before.last_now .V6 owes4
      (by rw [count4]; exact bounds.icmpCountHalf)
  rw [StackEffect.set_any_ip_eq] at run
  unfold fictionet_layer_ip.Ip.set_any_ip at run
  obtain ⟨_, passes, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, ran4, passes⟩ := Library.bind_ok_inv passes
  obtain rfl := Library.ok_inj (run4.symm.trans ran4)
  obtain ⟨_, ran6, passes⟩ := Library.bind_ok_inv passes
  obtain rfl := Library.ok_inj (run6.symm.trans ran6)
  rw [IpEffect.ip_unblocked_effect] at passes
  obtain rfl := Library.ok_inj passes
  have kept : out.ip = { before.ip with host := host6, deferred_at := core.num.U64.MAX, retry := none } ∧ out.last_now =
      before.last_now := by
    unfold Stack.copied at run
    iterate 8 obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    rw [← Library.ok_inj run]
    exact ⟨rfl, rfl⟩
  have same : host6 = { host with icmp := host6.icmp } := by
    conv_lhs => rw [frame6, frame4]
  refine ⟨?_, ?_, ?_, ?_, kept.2⟩
  · rw [kept.1]
    show ({ before.ip with host := host6, deferred_at := core.num.U64.MAX, retry := none } : StackDriven.IpState im) =
      { before.ip with host := { host with icmp := host6.icmp }, deferred_at := core.num.U64.MAX, retry := none }
    rw [← same]
  · rw [kept.1]; exact count6.trans count4
  · rw [kept.1]; exact most6.trans most4
  · rw [kept.1]; exact size6.trans size4

#print axioms stack_set_any_ip_kept

end StackGlue.Poll
