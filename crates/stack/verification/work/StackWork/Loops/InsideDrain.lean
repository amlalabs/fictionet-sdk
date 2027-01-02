import StackProofs.Acceptance.OnMemory
import FictionetStackCounted.tx_Stack_deliver_local_scratch
import FictionetStackCounted.tx_Stack_settle_inside
import IpLayer.Effect.Constants
import IpWork.ExpiryActual
import IpWork.ReassemblyRoom
import StackWork.Loops.InsideDeliver
import StackWork.Loops.InsideOwed

/-! # Work of delivering inside the host what IP owes the host itself

One drain takes as many messages at most as the queue has places. Each round looks through the messages owed, takes one out and
hands it over. -/

open Aeneas Aeneas.Std Result Counted
open _root_.Ip.Calls (IpMemory)
open fictionet_layer_ip.Counted StackDifftest

set_option autoImplicit false

namespace fictionet_stack.Counted

variable {lm : _root_.Link.Calls.LinkMemory}

variable {im : IpMemory} {U : Type _}

/-- One round for a host with the sizes of `host`, `n` octets for reassembly. -/
noncomputable def tx.drainInsideRound (host : StackHost im) (n : Nat) : Nat :=
  200 + host.icmp.count.val * (1 + tx.owedInsideBound host) + icmp.Icmp.bytes_at.cost + reasm.Reassembly.local_scratch.cost + n +
    host.icmp.count.val * icmp.Icmp.moveUpRound + tx.deliverInsideBound host n

section
variable {host after : StackHost im} {k : Nat} (kept : HostKept (StackEffect.stackMem im) k host after)
include kept

private theorem _root_.fictionet_layer_ip.Counted.HostKept.deliverInsideBound : tx.deliverInsideBound after = tx.deliverInsideBound host := by
  funext n
  unfold tx.deliverInsideBound
  rw [kept.arriveLocalBound, kept.refusedLocalBound, kept.queue.count]

private theorem _root_.fictionet_layer_ip.Counted.HostKept.drainInsideRound : tx.drainInsideRound after = tx.drainInsideRound host := by
  funext n
  unfold tx.drainInsideRound tx.owedInsideBound
  rw [kept.deliverInsideBound, kept.queue.count, kept.v4, kept.routes4, kept.v6, kept.routes6]

end

variable {UpperInst : Upper U} (refuses : RefusesNoMore UpperInst) {n : Nat}
include refuses

theorem tx.Stack.drain_local_icmp_loop_work (now : U64) (i i1 i2 : U64) (p a p1 l) (ip : StackEffect.StackIp im) (t b l1 looked sent) (upper : U)
    (now1 : U64) (places steps : Usize) (waits : icmp.Icmp.Waits (StackEffect.stackMem im) ip.host.icmp) {octets : Slice U8}
    (held : im.reassemblyRef.as_ref ip.reasm.memory = ok octets) (long : octets.length = n) :
    Bounded (tx.Stack.drain_local_icmp_loop lm.mem im.mem UpperInst now i i1 i2 p a p1 l ip.host ip.reasm ip.deferred_at ip.retry
        ip.failed_v6 t b l1 looked sent upper now1 places steps)
      ((places.val - steps.val) * tx.drainInsideRound ip.host n) := by
  generalize hk : places.val - steps.val = k
  induction k using Nat.strong_induction_on generalizing ip upper steps octets with
  | _ k ih =>
    subst hk
    rw [tx.Stack.drain_local_icmp_loop]
    bound_ite
    · obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next steps places (by scalar_tac)
      have look (s : stackOn! lm im) (same : s.ip.host = ip.host) :
          Bounded (tx.Stack.first_owed_inside lm.mem im.mem s) (1 + ip.host.icmp.count.val * (1 + tx.owedInsideBound ip.host)) := by
        apply (tx.Stack.first_owed_inside_work s).mono
        rw [same]
        exact Nat.add_le_add_left (Nat.mul_le_mul_right _ waits.fits) _
      have lent {whole} {back : Slice U8 → im.Reassembly} (lends : im.reassemblyMut.as_mut ip.reasm.memory = ok (whole, back)) :
          whole.length = n ∧ ∀ s, s.length = whole.length → im.reassemblyRef.as_ref (back s) = ok s := by
        obtain ⟨_, _, reads, lends', law⟩ := im.reassemblyLaw ip.reasm.memory
        obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (lends'.symm.trans lends)
        exact ⟨Library.ok_inj (reads.symm.trans held) ▸ long, law⟩
      have emit {whole at_ out r} {back : Slice U8 → im.Reassembly} {put : Slice U8 → Slice U8}
          (lends : im.reassemblyMut.as_mut ip.reasm.memory = ok (whole, back))
          (opened : core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice U8) whole r = ok (out, put)) :
          Bounded (Host.emit_icmp_at (StackEffect.stackMem im) ip.host now1 at_ out)
            (100 + n + ip.host.icmp.count.val * icmp.Icmp.moveUpRound) := by
        apply (Host.emit_icmp_at_work now1 waits at_ out).mono
        have := (Counted.len_le_index_mut_range opened).trans (lent lends).1.le
        have := Nat.mul_le_mul_right icmp.Icmp.moveUpRound waits.fits
        omega
      have again {whole out r s} {back : Slice U8 → im.Reassembly} {put : Slice U8 → Slice U8} (packet : Slice U8)
          (lends : im.reassemblyMut.as_mut ip.reasm.memory = ok (whole, back))
          (opened : core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice U8) whole r = ok (out, put))
          (reads : im.reassemblyRef.as_ref (back (put packet)) = ok s) : s.length = n := by
        have same := (Counted.len_index_mut_range opened).2.2 packet
        obtain rfl := Library.ok_inj (((lent lends).2 _ same).symm.trans reads)
        exact same.trans (lent lends).1
      have deliver {whole at_ out next packet c r r' part s} {back : Slice U8 → im.Reassembly} {put : Slice U8 → Slice U8}
          (left : (Host.emit_icmp_at (StackEffect.stackMem im) ip.host now1 at_ out).run = ok ((next, packet), c))
          (part_of : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) s r' = ok part)
          (reads : im.reassemblyRef.as_ref (back (put packet)) = ok s)
          (lends : im.reassemblyMut.as_mut ip.reasm.memory = ok (whole, back))
          (opened : core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice U8) whole r = ok (out, put)) :
          Bounded (tx.deliver_local_packet UpperInst im.mem next upper now1 part) (tx.deliverInsideBound ip.host n) := by
        have kept := Host.emit_icmp_at_kept left
        rw [← kept.deliverInsideBound]
        exact tx.deliver_local_packet_work refuses next upper now1 part
          ((Counted.len_le_index_range part_of).trans (again packet lends opened reads).le) (kept.waits waits)
      have IH {whole at_ out next packet part last heard c c' r s} {back : Slice U8 → im.Reassembly} {put : Slice U8 → Slice U8}
          (left : (Host.emit_icmp_at (StackEffect.stackMem im) ip.host now1 at_ out).run = ok ((next, packet), c))
          (reads : im.reassemblyRef.as_ref (back (put packet)) = ok s)
          (lends : im.reassemblyMut.as_mut ip.reasm.memory = ok (whole, back))
          (opened : core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice U8) whole r = ok (out, put))
          (delivered : (tx.deliver_local_packet UpperInst im.mem next upper now1 part).run = ok ((last, heard), c')) :
          Bounded (tx.Stack.drain_local_icmp_loop lm.mem im.mem UpperInst now i i1 i2 p a p1 l last
            { ip.reasm with memory := back (put packet) } ip.deferred_at ip.retry ip.failed_v6 t b l1 looked sent heard now1 places nxt)
            ((places.val - nxt.val) * tx.drainInsideRound ip.host n) := by
        have kept := (Host.emit_icmp_at_kept left).trans (tx.deliver_local_packet_kept next upper now1 part delivered)
        rw [← kept.drainInsideRound]
        exact ih _ (by scalar_tac) { ip with host := last, reasm := { ip.reasm with memory := back (put packet) } } _ _
          (kept.waits waits) reads (again packet lends opened reads) rfl
      clear ih
      rw [Counted.mul_step (tx.drainInsideRound ip.host n) hnxtv (by scalar_tac)]
      generalize (places.val - nxt.val) * tx.drainInsideRound ip.host n = later at IH ⊢
      unfold tx.drainInsideRound
      bound_done_split
    · bound_done

/-- **`Stack::drain_local_icmp`**: as many rounds at most as the queue has places. -/
noncomputable def tx.drainInsideBound (host : StackHost im) (n : Nat) : Nat :=
  1 + host.icmp.count.val * tx.drainInsideRound host n

omit refuses in
private theorem _root_.fictionet_layer_ip.Counted.HostKept.drainInsideBound {host after : StackHost im} {k : Nat}
    (kept : HostKept (StackEffect.stackMem im) k host after) : tx.drainInsideBound after = tx.drainInsideBound host := by
  funext n
  unfold tx.drainInsideBound
  rw [kept.drainInsideRound, kept.queue.count]

theorem tx.Stack.drain_local_icmp_work (self : stackOn! lm im) (upper : U)
    (waits : icmp.Icmp.Waits (StackEffect.stackMem im) self.ip.host.icmp) {octets : Slice U8}
    (held : im.reassemblyRef.as_ref self.ip.reasm.memory = ok octets) (long : octets.length = n) :
    Bounded (tx.Stack.drain_local_icmp lm.mem im.mem UpperInst self upper) (tx.drainInsideBound self.ip.host n) := by
  have loop := tx.Stack.drain_local_icmp_loop_work refuses self.last_now self.link_due self.config_gen self.generation
    self.sources self.addresses self.sizes self.link self.ip self.turn self.own_last self.lookups self.lookup_at self.sent upper
    self.last_now self.ip.host.icmp.count 0#usize waits held long
  rw [show (0#usize : Usize).val = 0 from rfl, Nat.sub_zero] at loop
  unfold tx.Stack.drain_local_icmp tx.drainInsideBound
  bound_done

/-- **`Stack::deliver_local_scratch`**: one packet, then the drain. -/
theorem tx.Stack.deliver_local_scratch.work (self : stackOn! lm im) (upper : U) («from» total : Usize)
    (waits : icmp.Icmp.Waits (StackEffect.stackMem im) self.ip.host.icmp) {octets : Slice U8}
    (held : im.reassemblyRef.as_ref self.ip.reasm.memory = ok octets) (long : octets.length = n) :
    Bounded (tx.Stack.deliver_local_scratch lm.mem im.mem UpperInst self upper «from» total)
      (5 + tx.deliverInsideBound self.ip.host n + tx.drainInsideBound self.ip.host n) := by
  have deliver {r s part} (reads : im.reassemblyRef.as_ref self.ip.reasm.memory = ok s)
      (part_of : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) s r = ok part) :=
    tx.deliver_local_packet_work (n := n) refuses self.ip.host upper self.last_now part
      ((Counted.len_le_index_range part_of).trans (Library.ok_inj (held.symm.trans reads) ▸ long).le) waits
  have drain {part next heard c}
      (delivered : (tx.deliver_local_packet UpperInst im.mem self.ip.host upper self.last_now part).run = ok ((next, heard), c)) :=
    have kept := tx.deliver_local_packet_kept self.ip.host upper self.last_now part delivered
    kept.drainInsideBound ▸ tx.Stack.drain_local_icmp_work refuses { self with ip := { self.ip with host := next } } heard
      (kept.waits waits) held long
  unfold tx.Stack.deliver_local_scratch
  bound_done_split

/-- **`Stack::settle_inside`**: the reassemblies whose time is over, which may each owe an error, then the drain. -/
theorem tx.Stack.settle_inside.work (self : stackOn! lm im) (upper : U)
    (waits : icmp.Icmp.Waits (StackEffect.stackMem im) self.ip.host.icmp) {octets : Slice U8}
    (held : im.reassemblyRef.as_ref self.ip.reasm.memory = ok octets) (long : octets.length = n) :
    Bounded (tx.Stack.settle_inside lm.mem im.mem UpperInst self upper)
      (2 + Host.set_now.cost + fictionet_core.Counted.layer.call_time.cost + self.ip.reasm.count.val *
          (1 + reasm.Reassembly.expired.cost + (40 + n + self.ip.reasm.count.val + maintenanceHostBound n
            self.ip.host.v4_len.val self.ip.host.routes4_len.val self.ip.host.groups4_len.val
            self.ip.host.v6_len.val self.ip.host.routes6_len.val + roomForAnswerBound self.ip.host.icmp.count.val)) +
        tx.drainInsideBound self.ip.host n) := by
  have expire {host : StackHost im} {c} (now : (Host.set_now (StackEffect.stackMem im) self.ip.host self.last_now).run = ok
      (host, c)) :=
    Ip.expire_actual_work (StackEffect.stackMem im) { self.ip with host := host } self.last_now n
      (fun a => ∃ s, im.reassemblyRef.as_ref a = ok s ∧ s.length = n)
      (fun _ ⟨_, read, length⟩ _ run => (Library.ok_inj (read.symm.trans run) ▸ length).le)
      (fun a ⟨_, read, length⟩ _ _ run => by
        obtain ⟨_, _, again, lent, _⟩ := im.reassemblyLaw a
        rw [← (Library.ok_pair_inj (lent.symm.trans run)).1, ← Library.ok_inj (read.symm.trans again), length])
      (fun _ _ _ _ _ ⟨_, read, length⟩ run =>
        have ⟨left, leaves, same⟩ := Ip.end_slot_octets im.reassemblyLaw read run
        ⟨left, leaves, same.trans length⟩)
      ⟨_, held, long⟩ ((Host.set_now_clocked now).waits waits)
  have drain {host ip c c'} (now : (Host.set_now (StackEffect.stackMem im) self.ip.host self.last_now).run = ok (host, c))
      (expired : (Ip.expire (StackEffect.stackMem im) { self.ip with host := host } self.last_now).run = ok (ip, c')) :
      Bounded (tx.Stack.drain_local_icmp lm.mem im.mem UpperInst { self with ip := ip } upper)
          (tx.drainInsideBound self.ip.host n) := by
    have kept := (Host.set_now_clocked now).toHostKept.trans (Ip.expire_kept expired).host
    obtain ⟨_, leaves, same⟩ := Ip.expire_octets im.reassemblyLaw held expired
    rw [← kept.drainInsideBound]
    exact tx.Stack.drain_local_icmp_work refuses { self with ip := ip } upper (kept.waits waits) leaves (same.trans long)
  unfold tx.Stack.settle_inside
  bound_walk_split
  bound_prep
  all_goals
    try
      have clocked := Host.set_now_clocked (by assumption)
      simp only [clocked.v4, clocked.routes4, clocked.groups4, clocked.v6, clocked.routes6, clocked.queue.count]
    scalar_tac

end fictionet_stack.Counted
