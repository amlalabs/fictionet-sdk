import StackProofs.Acceptance.OnMemory
import StackProofs.Top.Glue.PollNativeIpAdmissionPass
import StackProofs.Top.Glue.PollNativeIpAdmissionStack
import FictionetStack.Groups.Stack_set_any_ip

/-! `Stack::set_any_ip` rechecks both families of owed messages on the host it
returns, with the new setting. -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open fictionet_stack fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue
open StackEffect.Tx (ipMem)
open IpLayerTop

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory}

/-- After `set_any_ip` the host reads as before but for the setting, and the ring holds
exactly the messages that reading keeps, at the later of the stack's and the host's clock. -/
theorem stack_set_any_ip_admission {Id : Type} {before out : stackOn! lm im} {anyIp : Bool}
    (laws : MemLaws (ipMem im))
    (fits4 : before.ip.host.v4_len.val ≤ 4) (fits6 : before.ip.host.v6_len.val ≤ 4)
    (pending : List (Id × StackBoundary.Frame))
    (owed : Owes (ipMem im) before.ip.host.icmp (pending.map Prod.snd))
    (countBound : before.ip.host.icmp.count.val + before.ip.host.icmp.count.val ≤ Usize.max)
    (run : Stack.set_any_ip lm.mem im.mem before anyIp = ok out) :
    ipAdmissionView out.ip.host = { ipAdmissionView before.ip.host with
      config := { before.ip.host.config with any_ip := anyIp } } ∧
    out.last_now = before.last_now ∧
    Owes (ipMem im) out.ip.host.icmp ((IpAdmissionView.survivors
      ((ipAdmissionView out.ip.host).recheckBoth
        (core.cmp.impls.OrdU64.max before.last_now before.ip.host.now)) pending).map Prod.snd) := by
  let host : StackDifftest.StackHost im :=
    { before.ip.host with config := { before.ip.host.config with any_ip := anyIp } }
  have reads := ipAdmissionView_reads host fits4 fits6
  obtain ⟨host4, run4, frame4, count4, _, _, owes4, reads4⟩ :=
    reads.recheck_run laws before.last_now .V4 pending owed countBound
  obtain ⟨host6, run6, frame6, _, _, _, owes6, _⟩ :=
    reads4.recheck_run laws before.last_now .V6 _ owes4 (by rw [count4]; exact countBound)
  unfold Stack.set_any_ip fictionet_layer_ip.Ip.set_any_ip at run
  obtain ⟨_, passes, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, ran4, passes⟩ := Library.bind_ok_inv passes
  obtain rfl := Library.ok_inj (run4.symm.trans ran4)
  obtain ⟨_, ran6, passes⟩ := Library.bind_ok_inv passes
  obtain rfl := Library.ok_inj (run6.symm.trans ran6)
  obtain rfl := Library.ok_inj passes
  have kept : out.ip.host = host6 ∧ out.last_now = before.last_now := by
    unfold Stack.copied at run
    iterate 8 obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    rw [← Library.ok_inj run]
    exact ⟨rfl, rfl⟩
  have now4 : host4.now = before.ip.host.now := by rw [frame4]
  have view6 : ipAdmissionView host6 = ipAdmissionView host := by rw [frame6, frame4]; rfl
  rw [kept.1, view6]
  refine ⟨rfl, kept.2, ?_⟩
  rw [now4, IpAdmissionView.survivors_then] at owes6
  have both : (fun frame => ((ipAdmissionView host).recheck .V4
      (core.cmp.impls.OrdU64.max before.last_now host.now) frame).bind
        ((ipAdmissionView host).recheck .V6
          (core.cmp.impls.OrdU64.max before.last_now before.ip.host.now))) =
      (ipAdmissionView host).recheckBoth (core.cmp.impls.OrdU64.max before.last_now before.ip.host.now) :=
    funext fun frame => (ipAdmissionView host).recheck_both _ frame
  rw [both] at owes6
  exact owes6

#print axioms stack_set_any_ip_admission

end StackGlue.Poll
