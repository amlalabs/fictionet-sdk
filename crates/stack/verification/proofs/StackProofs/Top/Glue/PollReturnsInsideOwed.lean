import StackProofs.Top.Glue.PollPublicPollJoinInsideOwed
import StackProofs.Top.Glue.PollReturnsInsidePacket
import StackProofs.Top.Glue.PollReturnsInsideSearch
import StackProofs.Top.Glue.PollReturnsRoom

/-! # The messages IP owes the host itself are taken in, and that returns -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Calls
open StackHeadlineJoin
open StackEffect.Tx (ipMem scratch_written scratch_kept)

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {m : PublicModel p} {host : fictionet_layer_tcp.Tcp p.TM p.B p.G p.C p.O} {T : U64}
  {links : p.link.State → List PollLinkEv → Prop} {errsOnly : Prop} {older : List StackBoundary.Frame → Prop} {frames : Option Nat}

/-- **The drain of the messages that IP owes the host itself returns.** -/
theorem drain_local_icmp_returns (udpLaws : PublicUdpLawfulSince p) (linked : LinkedRecords m.linkEvents m.ipEvents)
    (related : ∀ {link h}, links link h → ∃ s l, m.base.link.Rel₁ s l (m.linkEvents ++ h)) {s : p.Iface}
    (now : s.stack.last_now = T) (within : callNow T = T) (here : s.stack.ip.host.now = T) {set : p.Sockets} {control : Control} {H}
    {left : Nat} (at_ : PublicJoinedAs links (PublicIpLeft m T errsOnly older frames left) m host T True (joinedView s set control) H) :
    ∃ r, tx.Stack.drain_local_icmp p.link.mem p.ip.mem (socketUpper p.tcp p.udp) s.stack set = ok r := by
  obtain ⟨places, counted⟩ : ∃ places, s.stack.ip.host.icmp.count = places := ⟨_, rfl⟩
  suffices loop : ∀ n (steps : Usize), places.val - steps.val = n →
      ∀ {left ip set control H}, ip.host.now = T →
      PublicJoinedAs links (PublicIpLeft m T errsOnly older frames left) m host T True
          (joinedView { s with stack := { s.stack with ip } } set control) H →
      ∃ r, tx.Stack.drain_local_icmp_loop p.link.mem p.ip.mem (socketUpper p.tcp p.udp) s.stack.last_now s.stack.link_due
          s.stack.config_gen
        s.stack.generation s.stack.sources s.stack.addresses s.stack.sizes s.stack.link ip.host ip.reasm
        ip.deferred_at ip.retry ip.failed_v6 s.stack.turn s.stack.lookups set s.stack.last_now places steps = ok r by
    subst counted
    obtain ⟨_, run⟩ := loop _ 0#usize rfl here at_
    exact ⟨_, by unfold tx.Stack.drain_local_icmp; rw [run, bind_ok]; rfl⟩
  intro n
  induction n with
  | zero =>
    intro steps more left ip set control H _ _
    exact ⟨_, by rw [tx.Stack.drain_local_icmp_loop.eq_def, ite_eq_right (by scalar_tac)]⟩
  | succ n ih =>
    intro steps more left ip set control H here at_
    rw [tx.Stack.drain_local_icmp_loop.eq_def, ite_eq_left (by scalar_tac)]
    obtain ⟨_, _, ⟨_, ⟨_, _, -, ⟨since, -, few, -⟩, -⟩, -⟩, -, -⟩ := id at_
    obtain ⟨_, ⟨⟨⟨_, _, _, _, _, _, atSt, -⟩, quiet⟩, -⟩, -⟩ := id since
    obtain ⟨place, first, -⟩ := first_owed_inside_returns (s := { s.stack with ip }) atSt.routedAt
    rw [first, bind_ok]
    by_cases none_ : place = ip.host.icmp.len
    · exact ⟨_, by rw [ite_eq_left none_]⟩
    rw [ite_eq_right none_]
    obtain ⟨left, rfl⟩ : ∃ more, left = more + 1 :=
      Nat.exists_eq_succ_of_ne_zero ((first_owed_inside_some (s := { s.stack with ip }) first none_).trans_le few).ne'
    obtain ⟨bytes, read, takes⟩ := atSt.takes_first (s := { s.stack with ip }) quiet within here first none_
    obtain ⟨start, stop, room, reach, inside⟩ := atSt.owed_finds_place (s := { s.stack with ip }) first none_ read
    rw [show fictionet_layer_ip.icmp.Icmp.bytes_at _ ip.host.icmp place = ok bytes from read, bind_ok]
    dsimp only
    rw [show fictionet_layer_ip.reasm.Reassembly.local_scratch _ ip.reasm (Slice.len bytes) = _ from room, bind_ok]
    have order := UScalar.add_equiv start (Slice.len bytes)
    rw [reach] at order
    obtain ⟨octets, putBack, reads, lends, -⟩ := p.ip.reassemblyLaw ip.reasm.memory
    obtain ⟨out, back, opened, -⟩ := room_between octets start stop (by have := order.2.1; omega) (inside _ reads)
    have length : out.length = bytes.length := (slice_range_length opened reach).trans (Slice.len_val bytes)
    obtain ⟨left_, packet, a, taken, _, leaves, arrives, -⟩ := takes length (scratch_kept room)
    obtain ⟨written, readsBack, stands_⟩ := scratch_written room lends opened (IpLayerTop.emit_icmp_at_length leaves)
    obtain ⟨-, -, -, went, takesBack⟩ :=
      publicIp_owed_crosses (s := { s.stack with ip }) within here first none_ read length written leaves arrives since
    obtain ⟨last, after, delivered⟩ := deliver_local_packet_returns udpLaws (ips := PublicIpLeft m T errsOnly older frames left)
      (publicOuter_lessons udpLaws publicIp_left_told).toHeldLessons.toLessons (publicNet_hands publicIp_left_reads linked related)
      (s := { s with stack := { s.stack with ip } })
          (ip := { ip with host := left_, reasm := { ip.reasm with memory := putBack (back packet) } })
      now at_ trivial arrives went fun is holds => let ⟨ran, kept⟩ := takesBack is holds; ⟨_, ran, kept⟩
    obtain ⟨stands, -, _, _, joined, -⟩ := publicJoined_takes udpLaws linked related now within here first none_ read length leaves
        written
      delivered (fun _ => trivial) at_
    obtain ⟨next, count, one⟩ := Library.ok_of_spec (Usize.add_spec (x := steps) (y := 1#usize)
      (by scalar_tac))
    obtain ⟨r, rest⟩ := ih next (by simp at one; omega) stands joined
    subst now
    refine ⟨r, ?_⟩
    dsimp only
    rw [show (ipMem p.ip).coreconvertAsMutSelf_ReassemblySliceU8Inst.as_mut _ = _ from lends, bind_ok, uncurry_apply_pair,
      reach, bind_ok, opened, bind_ok, uncurry_apply_pair,
      show fictionet_layer_ip.Host.emit_icmp_at _ ip.host s.stack.last_now place out = _ from leaves, bind_ok, uncurry_apply_pair]
    rw [show (ipMem p.ip).coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref _ = _ from readsBack, bind_ok, stands_, bind_ok,
      delivered, bind_ok, uncurry_apply_pair, count, bind_ok]
    exact rest

#print axioms drain_local_icmp_returns

end StackGlue.Poll
