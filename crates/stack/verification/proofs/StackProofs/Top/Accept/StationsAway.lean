import IpLayer.Top.Admission.TakesLocal
import IpLayer.Top.Inside.Sender
import StackProofs.Top.Accept.StationsNextHop
import StackProofs.Top.Glue.InsideSettled
import StackProofs.Top.Glue.PollDeadlineIp
import IpLayer.Lemmas.Queue.FramesOwed

/-! # On Ethernet, nothing that leaves the host is for one of its IPv4 addresses -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open FictionetSpec.Ip FictionetSpec.Ip.Host.Whole IpLayerHost IpLayerTop IpLayerWire
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)
open StackGlue.Poll

set_option autoImplicit false

namespace StackAccept

variable {p : PublicProfile} {state : p.State} {m : PublicModel p}

/-- What `turns_back` lets out is for none of the interface's addresses. -/
theorem not_held_of_away (reached : PublicReached p state m) (ethernet : state.ifaceState.stack.link.medium = .Ethernet)
    {to_ : Std.Array U8 4#usize} (away : tx.Stack.turns_back p.link.mem p.ip.mem state.ifaceState.stack (.V4 to_) = ok false) :
    (core.num.U32.from_be_bytes to_).val ∉ (netsOf (liveAddrs4 state.ifaceState.stack.ip)).map Prod.fst := by
  obtain ⟨⟨_, _, _, _, _, _, at_⟩, -⟩ := reached.ipRel
  obtain ⟨view, reads⟩ := IpReads.exists StackDriven.ipMem_laws state.ifaceState.stack.ip
  have admission := at_.inv.routed.admission_reads reads
  obtain ⟨_, table, -, same⟩ := admission.addresses4
  cases Library.ok_inj table
  unfold tx.Stack.turns_back Ip.loopback at away
  simp only [StackEffect.is_ip_medium_eq, ethernet, bind_ok, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
    admission.takes_local_run] at away
  have none_ := (Bool.or_eq_false_iff.mp (Library.ok_inj away)).1
  simp only [IpAdmissionView.holds4, List.any_eq_false, decide_eq_true_eq] at none_
  intro here
  obtain ⟨_, listed, is⟩ := List.mem_map.mp here
  obtain ⟨cidr, held, rfl⟩ := List.mem_map.mp listed
  exact none_ cidr (same ▸ by simpa [liveAddrs4] using held) (UScalar.eq_of_val_eq is)

/-- Of the messages that IP still owes once a send on the link has asked for one, none is for the interface's addresses, but for the
rest of a datagram that has begun to leave. -/
theorem owed_not_held (reached : PublicReached p state m) (ethernet : state.ifaceState.stack.link.medium = .Ethernet)
    (settled : InsideSettled state.ifaceState.stack) {offer ip'}
    (ran : (ipTakes p.ip).LayerInst.prepare state.ifaceState.stack.ip state.ifaceState.stack.last_now = ok (offer, ip'))
    {owed : List StackBoundary.Frame} (owes : IpLayerQueue.Owes (ipMem p.ip) ip'.host.icmp owed) {f : StackBoundary.Frame}
    (here : f ∈ owed) (first : laterFragment f = false) (version : byteAt f.bytes 0 / 16 = 4) (long : 20 ≤ f.bytes.length) :
    v4Dst f.bytes ∉ (netsOf (liveAddrs4 state.ifaceState.stack.ip)).map Prod.fst := by
  obtain ⟨frames, at_, leaves⟩ := settled
  obtain ⟨left, fewer, now_, -⟩ := at_.call (op := .prepare offer) (.inl trivial) (.prepare ran)
  obtain rfl := IpLayerQueue.Owes.unique owes now_.owes
  obtain ⟨to_, is, away⟩ := leaves f (by
    refine (List.mem_append.mp (show f ∈ frames.takeWhile laterFragment ++ frames.dropWhile laterFragment by
      rw [List.takeWhile_append_dropWhile]; exact fewer.subset here)).resolve_left fun front => ?_
    rw [List.all_eq_true.mp List.all_takeWhile _ front] at first; cases first)
  have goes : addrOf to_ = natBytes 4 (wireDestination4 f.bytes).val :=
    is.trans ((aimOf_four version).trans (congrArg (·.destination) (key4_words long)))
  cases to_ with
  | V6 six => exact absurd (congrArg List.length goes) (by simp [addrOf, six.property])
  | V4 to_ =>
    have same := natBytes4_inj _ _ (u32_lt _) (u32_lt _) ((u32_from_be_bytes_wire to_).trans goes)
    rw [← wireDestination4_val, ← same]
    exact not_held_of_away reached ethernet away

#print axioms owed_not_held

end StackAccept
