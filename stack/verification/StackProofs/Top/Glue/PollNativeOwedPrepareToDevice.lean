import StackProofs.Top.Glue.PollNativeOwedPreparedPlan
import StackProofs.Top.Glue.PollNativeOwedDeviceWrite
import StackProofs.Top.Glue.PollNativeOwedLinkPayload

/-! The exact owed occurrence carried by a completed native IP lower send. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open fictionet_interface_packets IpLayerWire
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes linkTakes)

set_option autoImplicit false

namespace StackGlue.Poll
namespace NativeOwedCheckedQueue

variable {R MB : Usize} {D Kind : Type}

/-- The actual preparation fixes the packet and the Link offset. The
journal is reached after this preparation, which can change the owed queue. -/
theorem of_prepared_lower_sent (current : NativeOwedCheckedQueue Kind)
    {driver : device.Device D} {before staged after : Stack R MB}
    {now : time.Instant} {dev dev' : D} {plan : tx.IpOnlyPlan}
    (prepare : tx.Stack.prepare_lower before = ok (some (.Ip plan), staged))
    (reached : current.journal.At staged.ip)
    (ran : iface.egress.InterfaceOf.lower_step driver before now dev = ok (.Sent, after, dev')) :
    ∃ (hd : layer.Header (Frame U32)) (id : Nat) (packet : StackBoundary.Frame) (record : NativeOwedCheckRecord)
      (next : NativeOwedCheckedQueue Kind) (buf body payload framed frame bytes : Slice U8)
      (back : Option (Slice U8) → D),
      (ipTakes R MB).LayerInst.prepare before.ip before.last_now = ok (some hd, staged.ip) ∧
      staged.last_now = before.last_now ∧
      icmp.Icmp.front (ipMem R MB) staged.ip.host.icmp = ok (some hd) ∧
      plan.request = hd.requested ∧
      plan.total.val - plan.link_len.val = hd.len.val ∧
      driver.transmit dev now plan.frame_len = ok (some buf, back) ∧
      plan.frame_len.val ≤ buf.length ∧
      (ipTakes R MB).LayerInst.emit staged.ip staged.last_now body = ok (after.ip, payload) ∧
      linkTakes.LayerInst.wrap staged.link staged.last_now plan.request framed = ok (after.link, frame) ∧
      driver.send (back (some bytes)) = ok dev' ∧
      bytes.val = frame.val ++ List.replicate (plan.frame_len.val - plan.total.val) 0#u8 ++
        buf.val.drop plan.frame_len.val ∧
      wire ((bytes.val.take plan.total.val).drop plan.link_len.val) = packet.bytes ∧
      NativeOwedHead current.journal.pending hd id packet next.journal.pending ∧
      record.Checks (id, packet) ∧ current.checks = record :: next.checks ∧
      next.journal.At after.ip ∧ next.journal.births = current.journal.births ∧
      next.journal.consumed = current.journal.consumed ++ [(.emitted, (id, packet))] ∧
      after.ip.host.now.val = max staged.ip.host.now.val (min staged.last_now.val (U64.max - 1)) := by
  obtain ⟨_, prepared, entryIp, entryClock, _, _⟩ :=
    native_prepare_lower_owed_plan_with_entry prepare
  obtain ⟨hd, linkHd, ipPrepared, front, header, request, offset, extent⟩ := prepared.headers
  rw [entryIp, entryClock] at ipPrepared
  have linkKeeps {input output : Slice U8} (size : input.length = plan.total.val)
      (wrapped : linkTakes.LayerInst.wrap staged.link staged.last_now plan.request input = ok (after.link, output)) :
      output.length = input.length ∧ output.val.drop plan.link_len.val = input.val.drop plan.link_len.val := by
    have room : linkHd.len.val ≤ input.length := by
      rw [← offset, size]
      exact prepared.linkFits
    simpa only [offset] using native_link_prepared_wrap_keeps_payload header room wrapped
  obtain ⟨id, packet, record, next, buf, body, payload, framed, frame, bytes, back, sent⟩ :=
    current.of_lower_sent prepare prepared.linkFits prepared.ipFits extent reached front linkKeeps ran
  exact ⟨hd, id, packet, record, next, buf, body, payload, framed, frame, bytes, back,
    ipPrepared, prepared.clock.trans entryClock, front, request, extent, sent⟩

#print axioms of_prepared_lower_sent

end NativeOwedCheckedQueue
end StackGlue.Poll
