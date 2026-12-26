import IpLayer.Top.HeaderHop4
import LinkLayer.Top.StillAsks
import StackProofs.Top.Glue.PollEndRestLink
import StackProofs.Top.Glue.PollReturnsUnitCarried
import StackProofs.Top.Glue.PollRoutesClock
import StackProofs.Top.Glue.PollUntold

/-! # An IPv4 path that waits for its next hop

`PathWaits4 s source destination tos`: where IP sends this path, Link still asks for the next hop, at the clock of the
stack, or a lookup is put off until the rest of the output is out. It holds where IP has no hop (`PathWaits4.no_hop`). It starts
where a transport's datagram has to wait for a lookup (`PathWaits4.refused`), and it lasts until the
transports are told to go on (`PathWaits4.untold`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open IpLayerTop LinkLayerTop
open StackDriven.Prepare (linkTakes ipTakes)
open StackEffect.Tx (linkMem ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

/-- An address the host does not hold has no path here, and the destination is no address of the host's own network. -/
def PathWaits4 {R MB : Usize} (s : Stack R MB) (source destination : U32) (tos : U8) : Prop :=
  ∀ view hop, IpReads (ipMem R MB) s.ip view → view.holds4 source = true →
    destination.val / 2 ^ 24 ≠ 0 ∧ destination.val / 2 ^ 24 ≠ 127 →
    view.nextHop4 s.last_now source destination tos = some hop →
      StillAsks s.link hop s.last_now ∨ s.lookups = .PutOff

theorem PathWaits4.untold {R MB : Usize} {a b : Stack R MB} {source destination : U32} {tos : U8}
    (waits : PathWaits4 a source destination tos) (untold : Untold a b) : PathWaits4 b source destination tos := by
  intro view hop reads held away route
  obtain ⟨before, read⟩ := IpReads.exists StackDriven.ipMem_laws a.ip
  obtain ⟨_, after, routed⟩ := untold.ip before read
  cases after.unique reads
  have held : before.holds4 source = true := by
    rwa [show view.toIpAdmissionView = _ from routed] at held
  rw [untold.clock] at route ⊢
  exact (waits before hop read held away ((routed.next_hop4 held _ _ _).symm.trans route)).imp (·.kept untold.link)
    untold.lookups

/-- `request` asks IP to carry a datagram from `source` to `destination`, with the octet `tos`. -/
structure Asks4 (source destination : U32) (tos : U8) (request : fictionet_interface_datagrams.IpSend U32 Unit) : Prop where
  source : request.source = .V4 (core.num.U32.to_be_bytes source)
  destination : request.destination = .V4 (core.num.U32.to_be_bytes destination)
  tos : request.tos = tos
  lives : request.hop_limit ≠ some 0#u8

variable {p : PublicProfile} {m : PublicModel p} {i : p.Iface} {synced : Stack p.R p.MB} {source destination : U32} {tos : U8}
  {request : fictionet_interface_datagrams.IpSend U32 Unit}

/-- IP's answer to a transport is the hop of the path. -/
private theorem answers (at_ : LowerAt m (unlimitedStack i.stack)) (routes : IpRoutesNow i.stack)
    (asks : Asks4 source destination tos request) {answer ip}
    (ran : (ipTakes p.R p.MB).LayerInst.header i.stack.ip request = ok (answer, ip)) {view}
    (reads : IpReads (ipMem p.R p.MB) i.stack.ip view) (held : view.holds4 source = true)
    (away : destination.val / 2 ^ 24 ≠ 0 ∧ destination.val / 2 ^ 24 ≠ 127) :
    AnswersHop4 (view.nextHop4 i.stack.last_now source destination tos) answer := by
  obtain ⟨_, carries⟩ := at_.ip_carries request
  obtain ⟨rfl, -⟩ := Library.ok_pair_inj (carries.header.symm.trans ran)
  obtain ⟨_, _, _, _, _, _, unified⟩ := at_.ip
  have := unified.inv.routed.header_hop4 reads asks.source asks.destination carries.decides
  simp only [AddressOctets.u32_from_to, asks.tos] at this
  rw [← routes.2.next_hop4 reads]
  exact this held asks.lives away

/-- **A path without a hop.** IP does not carry the datagram, and not because it is too large. -/
theorem PathWaits4.no_hop (at_ : LowerAt m (unlimitedStack i.stack)) (routes : IpRoutesNow i.stack)
    (asks : Asks4 source destination tos request) {answer ip}
    (ran : (ipTakes p.R p.MB).LayerInst.header i.stack.ip request = ok (answer, ip)) (no : ∀ header, answer ≠ .Now header)
    (small : ∀ most, answer ≠ .Never (.TooLarge most)) : PathWaits4 i.stack source destination tos := by
  intro view hop reads held away route
  have answers := answers at_ routes asks ran reads held away
  rw [route] at answers
  cases answer with
  | Now => exact absurd rfl (no _)
  | Later => exact answers.elim
  | Never =>
    obtain none_ | ⟨_, rfl⟩ := answers
    · cases none_
    · exact absurd rfl (small _)

/-- **The start.** IP has a header for the datagram, Link has nothing to do and has to look the hop up first. The stack
asks Link for it or puts the lookup off, as a transport's step does. -/
theorem PathWaits4.refused (there : PublicLowerReached p i m) (at_ : LowerAt m (unlimitedStack i.stack))
    (none_ : LinkLayerForm.NoneDue i.stack.link i.stack.last_now) (routes : IpRoutesNow i.stack)
    (asks : Asks4 source destination tos request) {header : layer.Header (fictionet_interface_packets.Frame U32)}
    {ip} (ready : (ipTakes p.R p.MB).LayerInst.header i.stack.ip request = ok (.Now header, ip)) {start asked : Stack p.R p.MB} {link token}
    (hop : linkTakes.LayerInst.header i.stack.link header.requested = ok (.Later, start.link))
    (asks_ : StackEffect.Tx.ask start i.stack.last_now header.requested = ok asked)
    (resolving : linkTakes.LayerInst.resolving_v6 asked.link header.requested = ok (token, link))
    (same : synced.link = link ∧ synced.ip = ip ∧ synced.last_now = i.stack.last_now ∧ synced.lookups = asked.lookups) :
    PathWaits4 synced source destination tos := by
  intro view next reads held away route
  rcases StackEffect.Tx.ask_ran asks_ with ⟨_, want, rfl⟩ | rfl
  swap
  · exact .inr same.2.2.2
  obtain ⟨_, carries⟩ := at_.ip_carries request
  obtain ⟨-, rfl⟩ := Library.ok_pair_inj (carries.header.symm.trans ready)
  obtain ⟨_, read, -⟩ := LinkEffect.resolving_v6_read _ header.requested
  obtain ⟨-, rfl⟩ := Library.ok_pair_inj (read.symm.trans resolving)
  rw [same.2.1] at reads
  rw [same.2.2.1] at route ⊢
  have answers := answers at_ routes asks ready reads held away
  rw [route] at answers
  obtain ⟨_, is, goes⟩ := answers
  cases is
  have related : LinkRelated m.base (unlimitedStack i.stack).link := ⟨_, _, at_.link⟩
  have eth : EthernetAt start.link := (related.header (LinkReceiveLimit.unboundedReceive_header hop).1).ethernet
    (related.medium.symm.trans (later_ethernet hop))
  have now_ : i.stack.link.now = i.stack.last_now :=
    UScalar.eq_of_val_eq (Nat.le_antisymm there.ready.linkClock none_.1)
  have asks := there.called.still_asks eth none_.idle (now_ ▸ stack_time_half there.maxTime) goes hop (now_ ▸ want)
  rw [AddressOctets.u32_from_to, now_] at asks
  rw [same.1]
  exact .inl asks

#print axioms PathWaits4.untold
#print axioms PathWaits4.no_hop
#print axioms PathWaits4.refused

end StackGlue.Poll
