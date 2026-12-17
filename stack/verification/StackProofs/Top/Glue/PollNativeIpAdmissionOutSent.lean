import StackProofs.Top.Glue.PollNativeIpAdmissionOut
import IpLayer.Lemmas.Queue.SlotPush

/-! The oldest owed message leaves: `emit` writes it out, or `unsent` drops it. -/

open Aeneas Aeneas.Std Result fictionet_core
open fictionet_layer_ip IpLayerWire IpLayerQueue
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {call : IpCallAt R MB} {host : StackDifftest.StackHost R MB}
  {ip after : StackDriven.IpState R MB}

/-- The book after its oldest message left. -/
theorem IpOwedBook.At.first_left {book : IpOwedBook} (here : book.At host) {entry : IpOwedEntry}
    {rest : List IpOwedEntry} (oldest : book.pending = entry :: rest) (how : IpOwedEnd)
    {ring : icmp.Icmp (fictionet_stack.IpArena R MB) _ _ _ _ _ _ _ _ _ _} (count : ring.count = host.icmp.count)
    (owed : Owes (ipMem R MB) ring (rest.map (·.frame))) :
    IpOwedBook.At { book with
      left := book.left ++ [⟨entry, how, host.now, ipAdmissionView host⟩], pending := rest }
      { host with icmp := ring } := by
  have first : entry ∈ book.pending := by rw [oldest]; exact List.mem_cons_self ..
  have others {one : IpOwedEntry} (listed : one ∈ rest) : one ∈ book.pending := by
    rw [oldest]; exact List.mem_cons_of_mem _ listed
  refine here.leave (by rw [oldest]; exact .refl _) (by rw [oldest]; exact (List.sublist_cons_self entry rest).map _)
    ?_ ?_ (fun one listed => here.decided one (others listed)) (fun one listed => here.current one (others listed))
    here.fits4 here.fits6 count owed
  · intro one listed; rw [List.mem_singleton.mp listed]; exact here.decided entry first
  · intro one listed _; rw [List.mem_singleton.mp listed]; exact here.current entry first

/-- `unsent`: the oldest message can never go. With nothing owed, nothing changes. -/
theorem IpOwedKept.unsent {now : U64} {why : fictionet_interface_datagrams.SendRefusal}
    (op : call.op = .unsent why) (mine : ip = call.before) (run : (ipTakes R MB).LayerInst.unsent ip now why = ok after) : IpOwedKept call ip.host after.host := by
  change Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unsent (ipMem R MB) ip now why = _ at run
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unsent at run
  obtain ⟨ring, popped, run⟩ := Library.bind_ok_inv run
  cases Library.ok_inj run
  intro book here time
  cases oldest : book.pending with
  | nil =>
    have len := here.ring.frames_len
    have none : ip.host.icmp.len = 0#usize := UScalar.eq_of_val_eq (by simpa [oldest] using len.symm)
    unfold icmp.Icmp.pop at popped
    rw [ite_eq_left none] at popped
    cases Library.ok_inj popped
    exact ⟨book, .refl _ _, here, time, rfl⟩
  | cons entry rest =>
    obtain ⟨_, post⟩ := pop_spec (ipMem R MB) ip.host.icmp entry.frame (rest.map (·.frame))
      (by have ring := here.ring; rwa [oldest] at ring)
    cases Library.ok_inj (post.run.symm.trans popped)
    exact (IpOwedStep.unsent op (by rw [mine]) oldest popped).kept (here.first_left oldest _ post.count_eq post.owes) time
      (book.sent_append fun one listed sent => by rw [List.mem_singleton.mp listed] at sent; cases sent)

/-- `emit`, given room for the message `front` offers: that message goes out, the oldest one, at
the clock the host has then, and the octets written are its own. It is the one sent now. -/
theorem IpOwedBook.At.emit {now : U64} {book : IpOwedBook} (here : book.At ip.host)
    {offered : layer.Header (fictionet_interface_packets.Frame U32)} {out written : Slice U8}
    (front : icmp.Icmp.front (ipMem R MB) ip.host.icmp = ok (some offered)) (size : out.length = offered.len.val)
    (run : (ipTakes R MB).LayerInst.emit ip now out = ok (after, written)) :
    ∃ entry rest next, book.pending = entry :: rest ∧ IpOwedCall ⟨.emit out written, now, ip, after⟩ book next ∧
      next.sent = book.sent ++ [(after.host.now.val, entry.frame)] ∧
      wire written.val = entry.frame.bytes ∧ addrOf offered.requested.next_hop = entry.frame.nextHop ∧
      offered.requested.tos.val = entry.frame.tos := by
  have called := IpNativeCall.emit front size run
  obtain ⟨_, ran, none_, first⟩ := front_spec (ipMem R MB) ip.host.icmp _ here.ring
  cases Library.ok_inj (front.symm.trans ran)
  cases oldest : book.pending with
  | nil => rw [oldest] at none_; cases none_ rfl
  | cons entry rest =>
  obtain ⟨_, same, length, _, hop, _, tos, _⟩ := first entry.frame (rest.map (·.frame)) (by rw [oldest]; rfl)
  cases Option.some.inj same
  change Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.emit (ipMem R MB) ip now out = _ at run
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.emit at run
  obtain ⟨⟨_, moved⟩, ticked, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  obtain ⟨⟨ring, _⟩, popped, run⟩ := Library.bind_ok_inv run
  have quiet := IpOwedQuiet.tick (call := ⟨.emit out written, now, ip, after⟩) (ipCallClock_cut now ip.host.now)
    (now := now) (.inl rfl) ticked
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
  have there : book.At moved := here.same quiet.settings quiet.ring (by rw [quiet.len4]; exact here.fits4)
    (by rw [quiet.len6]; exact here.fits6)
  obtain ⟨_, _, post⟩ := pop_into_spec (ipMem R MB) moved.icmp entry.frame (rest.map (·.frame)) out
    (by have owed := there.ring; rwa [oldest] at owed) (size.trans length)
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (post.run.symm.trans popped)
  refine ⟨entry, rest, _, rfl, ⟨called, ⟨[], rfl, .step (.quiet quiet.stage quiet.settings quiet.moved quiet.redirect) there.ring
    (.one (.sent oldest rfl ⟨_, ticked⟩ popped post.out_wire) post.owes)⟩, there.first_left oldest .sent post.count_eq post.owes⟩, ?_,
    post.out_wire, hop, tos⟩
  simp only [IpOwedBook.sent, List.filterMap_append, List.filterMap_cons, List.filterMap_nil]

#print axioms IpOwedKept.unsent
#print axioms IpOwedBook.At.emit

end StackGlue.Poll
