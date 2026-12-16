import StackProofs.Top.Glue.PollNativeIpAdmissionMade
import IpLayer.Lemmas.Queue.SlotPush
import FictionetLayerIp

/-! The output of an owed message. `prepare` offers the first message with the next hop
stored for it, and asks no route for it: a route that expired since the message was last
checked does not count. `emit` writes its octets and takes it, and only it, out of the
ring, so each message leaves at most once. `unsent` takes it out unsent. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerQueue

set_option autoImplicit false

namespace StackGlue.Poll

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
variable {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}

/-- What `prepare` offers is the first message of the ring it returns: its next hop is the
stored one, its length that of the stored octets. -/
theorem ip_prepare_offers_first {ip after : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64}
    {offered : fictionet_core.layer.Header (fictionet_interface_packets.Frame U32)}
    (run : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare mem ip now =
      ok (some offered, after))
    {Id : Type} (pending : List (Id × StackBoundary.Frame))
    (owed : Owes mem after.host.icmp (pending.map Prod.snd)) :
    ∃ id frame rest, pending = (id, frame) :: rest ∧
      addrOf offered.requested.next_hop = frame.nextHop ∧
      offered.len.val = frame.bytes.length ∧ offered.requested.bytes.val = frame.bytes.length ∧
      offered.requested.tos.val = frame.tos := by
  have front : icmp.Icmp.front mem after.host.icmp = ok (some offered) := by
    unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare at run
    iterate 4 obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, run⟩ := Library.bind_ok_inv run
    simp only [Std.uncurry_apply_pair] at run
    iterate 3 obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨first, front, run⟩ := Library.bind_ok_inv run
    have offers {stored : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
        (front : icmp.Icmp.front mem stored.host.icmp = ok first)
        (run : (do
          let stored' ← Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unblocked mem stored
          ok (first, stored')) = ok (some offered, after)) :
        icmp.Icmp.front mem after.host.icmp = ok (some offered) := by
      obtain ⟨_, unblocks, run⟩ := Library.bind_ok_inv run
      unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unblocked at unblocks
      obtain ⟨same, sameIp⟩ := Library.ok_pair_inj run
      rw [← sameIp, ← Library.ok_inj unblocks, ← same]
      exact front
    cases first with
    | none => simp only [ok.injEq, Prod.mk.injEq, reduceCtorEq, false_and] at run
    | some unit =>
      simp only [lift, bind_ok] at run
      split at run
      · split at run
        · simp only [ok.injEq, Prod.mk.injEq, reduceCtorEq, false_and] at run
        · obtain ⟨same, sameIp⟩ := Library.ok_pair_inj run
          rw [← sameIp, ← same]
          exact front
      · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        split at run
        · split at run
          · split at run
            · exact offers front run
            · simp only [ok.injEq, Prod.mk.injEq, reduceCtorEq, false_and] at run
          · simp only [ok.injEq, Prod.mk.injEq, reduceCtorEq, false_and] at run
        · exact offers front run
  obtain ⟨answer, ran, none_, first⟩ := front_spec mem after.host.icmp _ owed
  obtain rfl := Library.ok_inj (front.symm.trans ran)
  cases pending with
  | nil => cases none_ rfl
  | cons entry rest =>
    obtain ⟨id, frame⟩ := entry
    obtain ⟨header, same, length, _, hop, bytes, tos, _⟩ := first frame (rest.map Prod.snd) rfl
    obtain rfl := Option.some.inj same
    exact ⟨id, frame, rest, rfl, hop, length, bytes, tos⟩

/-- `emit` writes the octets of the first message and leaves the others, with their names. -/
theorem ip_emit_first {ip after : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64} {out written : Slice U8}
    {Id : Type} {id : Id} {frame : StackBoundary.Frame} {rest : List (Id × StackBoundary.Frame)}
    (owed : Owes mem ip.host.icmp (((id, frame) :: rest).map Prod.snd))
    (room : out.length = frame.bytes.length)
    (run : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.emit mem ip now out =
      ok (after, written)) :
    wire written.val = frame.bytes ∧ Owes mem after.host.icmp (rest.map Prod.snd) := by
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.emit at run
  obtain ⟨⟨_, host⟩, ticked, run⟩ := Library.bind_ok_inv run
  have same : host.icmp = ip.host.icmp := by
    unfold Host.tick at ticked
    obtain ⟨_, _, ticked⟩ := Library.bind_ok_inv ticked
    split at ticked <;> rw [← (Library.ok_pair_inj ticked).2]
  simp only [Std.uncurry_apply_pair] at run
  obtain ⟨⟨_, _⟩, popped, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, post⟩ := pop_into_spec mem ip.host.icmp frame (rest.map Prod.snd) out owed room
  rw [same] at popped
  obtain ⟨sameRing, sameOut⟩ := Library.ok_pair_inj (post.run.symm.trans popped)
  subst sameRing sameOut
  obtain ⟨sameIp, sameWritten⟩ := Library.ok_pair_inj run
  subst sameIp sameWritten
  exact ⟨post.out_wire, post.owes⟩

/-- `unsent` takes the first message out of the ring and leaves the others. -/
theorem ip_unsent_first {ip after : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64}
    {why : fictionet_interface_datagrams.SendRefusal}
    {Id : Type} {id : Id} {frame : StackBoundary.Frame} {rest : List (Id × StackBoundary.Frame)}
    (owed : Owes mem ip.host.icmp (((id, frame) :: rest).map Prod.snd))
    (run : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unsent mem ip now why =
      ok after) : Owes mem after.host.icmp (rest.map Prod.snd) := by
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unsent at run
  obtain ⟨_, popped, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, post⟩ := pop_spec mem ip.host.icmp frame (rest.map Prod.snd) owed
  obtain rfl := Library.ok_inj (post.run.symm.trans popped)
  rw [← Library.ok_inj run]
  exact post.owes

#print axioms ip_prepare_offers_first
#print axioms ip_emit_first
#print axioms ip_unsent_first

end StackGlue.Poll
