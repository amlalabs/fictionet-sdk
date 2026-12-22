import StackProofs.Top.Glue.PollNativeOwedCheckRecords
import StackProofs.Top.Glue.PollNativeLowerFrame
import FictionetStack.Groups.tx_LowerStep_frame_len
import StackProofs.Effect.Tx.FrameLen
import FictionetStack.Groups.iface_egress_InterfaceOf_lower_send
import FictionetStack.Groups.iface_egress_InterfaceOf_lower_step

/-! The exact owed occurrence carried by a completed native IP lower send. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open fictionet_interface_packets IpLayerWire
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes linkTakes)

set_option autoImplicit false

namespace StackGlue.Poll
namespace NativeOwedCheckedQueue

variable {R MB : Usize} {D Kind : Type}

/-- The IP payload, checked FIFO occurrence, and finished device write all
come from the same returned lower step. The Link law is applied to the
literal wrap step and the extent is the one established by preparation. -/
theorem of_lower_sent (current : NativeOwedCheckedQueue Kind)
    {driver : device.Device D} {before staged after : Stack R MB}
    {now : time.Instant} {dev dev' : D} {plan : tx.IpOnlyPlan}
    {hd : layer.Header (Frame U32)}
    (prepare : tx.Stack.prepare_lower before = ok (some (.Ip plan), staged))
    (ordered : plan.link_len.val ≤ plan.total.val)
    (fits : plan.total.val ≤ plan.frame_len.val)
    (extent : plan.total.val - plan.link_len.val = hd.len.val)
    (reached : current.journal.At staged.ip)
    (front : icmp.Icmp.front (ipMem R MB) staged.ip.host.icmp = ok (some hd))
    (linkKeeps : ∀ {framed frame : Slice U8}, framed.length = plan.total.val →
      linkTakes.LayerInst.wrap staged.link staged.last_now plan.request framed = ok (after.link, frame) →
      frame.length = framed.length ∧ frame.val.drop plan.link_len.val = framed.val.drop plan.link_len.val)
    (ran : iface.egress.InterfaceOf.lower_step driver before now dev = ok (.Sent, after, dev')) :
    ∃ (id : Nat) (packet : StackBoundary.Frame) (record : NativeOwedCheckRecord)
      (next : NativeOwedCheckedQueue Kind) (buf body payload framed frame bytes : Slice U8)
      (back : Option (Slice U8) → D),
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
  unfold iface.egress.InterfaceOf.lower_step at ran
  rw [prepare, bind_ok, uncurry_apply_pair] at ran
  change iface.egress.InterfaceOf.lower_send driver staged now dev (.Ip plan) = _ at ran
  unfold iface.egress.InterfaceOf.lower_send at ran
  have length : tx.LowerStep.frame_len (.Ip plan) = ok plan.frame_len := StackEffect.Tx.frame_len_eq _
  rw [length, bind_ok] at ran
  obtain ⟨⟨loan, done⟩, asked, ran⟩ := Library.bind_ok_inv ran
  simp only [uncurry_apply_pair] at ran
  cases loan with
  | none => cases Library.ok_inj ran
  | some buf =>
    unfold iface.egress.lent at asked
    obtain ⟨⟨grant, back⟩, transmit, asked⟩ := Library.bind_ok_inv asked
    simp only [uncurry_apply_pair] at asked
    cases grant with
    | none => cases Library.ok_inj asked
    | some granted =>
      dsimp only at asked
      by_cases enough : plan.frame_len ≤ granted.len
      · rw [ite_eq_left enough] at asked
        obtain ⟨sameBuffer, sameBack⟩ := Library.ok_pair_inj asked
        have hBuf := Option.some.inj sameBuffer
        subst granted
        subst done
        obtain ⟨⟨out, bytes⟩, emitted, ran⟩ := Library.bind_ok_inv ran
        simp only [uncurry_apply_pair] at ran
        obtain ⟨_, sent, ran⟩ := Library.bind_ok_inv ran
        cases Library.ok_inj ran
        obtain ⟨body, payload, framed, frame, part, wrote, payLen, framedIs, wrapped, written, _⟩ :=
          emit_ip_written ordered fits enough emitted
        have bufRoom : plan.frame_len.val ≤ buf.val.length := enough
        have bodySize : body.length = hd.len.val := by
          rw [Slice.length, part, List.length_drop, List.length_take, ← extent]
          omega
        have headLen : (buf.val.take plan.link_len.val).length = plan.link_len.val := by
          rw [List.length_take]; omega
        have framedLen : framed.length = plan.total.val := by
          change payload.val.length = _ at payLen
          rw [Slice.length, framedIs, List.length_append, headLen, payLen]; omega
        obtain ⟨frameLen, carries⟩ := linkKeeps framedLen wrapped
        have kept := written frameLen
        have payloadAtDevice : (bytes.val.take plan.total.val).drop plan.link_len.val = payload.val := by
          have wireLen : frame.val.length = plan.total.val := frameLen.trans framedLen
          rw [kept, List.append_assoc, List.take_left' wireLen, carries, framedIs, List.drop_left' headLen]
        obtain ⟨id, packet, rest, journal, selected, owed, _, read, clock, births, pending, consumed⟩ :=
          current.journal.of_emit reached front bodySize wrote
        obtain ⟨record, tail, checks, checked, aligned⟩ := current.of_head journal selected pending
        exact ⟨id, packet, record, ⟨journal, tail, aligned⟩, buf, body, payload, framed, frame, bytes,
          back, transmit, enough, wrote, wrapped, sent, kept, payloadAtDevice ▸ read,
          pending.symm ▸ selected, checked, checks, owed, births, consumed, clock⟩
      · rw [ite_eq_right enough] at asked
        cases (Library.ok_pair_inj asked).1

#print axioms of_lower_sent

end NativeOwedCheckedQueue
end StackGlue.Poll
