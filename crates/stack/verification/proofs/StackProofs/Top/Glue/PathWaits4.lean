import IpLayer.Top.HeaderHop4
import LinkLayer.Top.StillAsks
import StackProofs.Top.Glue.PollEndRestLink
import StackProofs.Top.Glue.PollPublicLinkPrepared
import StackProofs.Top.Glue.PollReturnsUnitCarried
import StackProofs.Top.Glue.PollRoutesClock
import StackProofs.Top.Glue.PollUntold

/-! # An IPv4 path that waits for its next hop

`PathWaits4 s t source destination tos`: where IP sends this path at `t`, Link still asks for the next hop it had then,
or a lookup is put off until the rest of the output is out. It holds where IP has no hop (`PathWaits4.no_hop`). It starts
where a transport's datagram has to wait for a lookup (`PathWaits4.refused`), and it lasts until the transports are told
to go on (`PathWaits4.untold`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
open IpLayerTop LinkLayerTop
open StackDriven.Prepare (ipTakes)
open StackEffect.Tx (ipMem)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

/-- IP carries a packet to this destination: "MUST NOT be sent" (RFC 1122 3.2.1.3 (b)), "MUST NOT appear outside a host" (g). -/
def Away4 (destination : U32) : Prop := destination.val / 2 ^ 24 ≠ 0 ∧ destination.val / 2 ^ 24 ≠ 127

/-- An address the host does not hold has no path here. -/
def PathWaits4 {im : IpMemory} (s : stackOn! lm im) (t : U64) (source destination : U32) (tos : U8) : Prop :=
  ∀ view hop, IpReads (ipMem im) s.ip view → view.holds4 source = true →
    view.nextHop4 t source destination tos = some hop →
      StillAsks s.link hop t ∨ s.lookups = .PutOff

theorem PathWaits4.untold {im : IpMemory} {a b : stackOn! lm im} {t : U64} {source destination : U32} {tos : U8}
    (waits : PathWaits4 a t source destination tos) (untold : Untold a b) : PathWaits4 b t source destination tos := by
  intro view hop reads held route
  obtain ⟨before, read⟩ := IpReads.exists StackDriven.ipMem_laws a.ip
  obtain ⟨_, after, routed⟩ := untold.ip before read
  cases after.unique reads
  have held : before.holds4 source = true := by
    rwa [show view.toIpAdmissionView = _ from routed] at held
  exact (waits before hop read held ((routed.next_hop4 held _ _ _).symm.trans route)).imp (·.kept untold.link)
    untold.lookups

/-- `request` asks IP to carry a datagram from `source` to `destination`, with the octet `tos`. -/
structure AsksPath4 (source destination : U32) (tos : U8) (request : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading) : Prop where
  source : request.source = .V4 (core.num.U32.to_be_bytes source)
  destination : request.destination = .V4 (core.num.U32.to_be_bytes destination)
  tos : request.tos = tos
  lives : request.hop_limit ≠ some 0#u8

variable {p : PublicProfile} {m : PublicModel p} {i : p.Iface} {synced : stackOn! p.link p.ip} {source destination : U32} {tos : U8}
  {request : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading}

/-- IP's answer to a transport is the hop of the path. -/
private theorem answers (at_ : LowerAt m (unlimitedStack i.stack)) (routes : IpRoutesNow i.stack)
    (asks : AsksPath4 source destination tos request) {answer ip}
    (ran : (ipTakes p.ip).LayerInst.header i.stack.ip request = ok (answer, ip)) {view}
    (reads : IpReads (ipMem p.ip) i.stack.ip view) (held : view.holds4 source = true)
    (carried : answer ≠ .Never .Arguments ∨ Away4 destination) :
    AnswersHop4 (view.nextHop4 i.stack.last_now source destination tos) answer := by
  obtain ⟨_, carries⟩ := at_.ip_carries request
  obtain ⟨rfl, -⟩ := Library.ok_pair_inj (carries.header.symm.trans ran)
  have away : Away4 destination := carried.elim
    (by simpa only [Away4, AddressOctets.u32_from_to] using header_away asks.destination carries.decides) id
  obtain ⟨_, _, _, _, _, _, unified⟩ := at_.ip
  have := unified.inv.routed.header_hop4 reads asks.source asks.destination carries.decides
  simp only [AddressOctets.u32_from_to, asks.tos] at this
  rw [← routes.2.next_hop4 reads]
  exact this held asks.lives away

/-- **A path without a hop.** IP does not carry the datagram, and not because it is too large. -/
theorem PathWaits4.no_hop (at_ : LowerAt m (unlimitedStack i.stack)) (routes : IpRoutesNow i.stack)
    (asks : AsksPath4 source destination tos request) {answer ip}
    (ran : (ipTakes p.ip).LayerInst.header i.stack.ip request = ok (answer, ip))
    (carried : answer ≠ .Never .Arguments ∨ Away4 destination) (no : ∀ header, answer ≠ .Now header)
    (small : ∀ most, answer ≠ .Never (.TooLarge most)) : PathWaits4 i.stack i.stack.last_now source destination tos := by
  intro view hop reads held route
  have answers := answers at_ routes asks ran reads held carried
  rw [route] at answers
  cases answer with
  | Now => exact absurd rfl (no _)
  | Later => exact answers.elim
  | Never =>
    obtain ⟨-, none_⟩ | ⟨⟨_, rfl⟩, -⟩ := answers
    · cases none_
    · exact absurd rfl (small _)

/-- A deferred frame keeps Link's request for the IPv4 hop the header named. -/
theorem frame_still_asks4 (there : PublicLowerReached p i m) (at_ : LowerAt m (unlimitedStack i.stack))
    (none_ : LinkLayerForm.NoneDue i.stack.link i.stack.last_now) {header : layer.Header (fictionet_interface_packets.Frame U32)}
    {next : U32} (goes : header.requested.next_hop = .V4 (core.num.U32.to_be_bytes next)) {headed asked link token}
    (hop : p.link.takes.LayerInst.header i.stack.link header.requested = ok (.Later, headed))
    (want : p.link.takes.LayerInst.want headed i.stack.last_now header.requested = ok asked)
    (resolving : p.link.takes.LayerInst.resolving_v6 asked header.requested = ok (token, link)) :
    StillAsks link next i.stack.last_now := by
  obtain ⟨_, read, -⟩ := LinkEffect.resolving_v6_read asked header.requested
  obtain ⟨-, rfl⟩ := Library.ok_pair_inj (read.symm.trans resolving)
  have related : LinkRelated m.base (unlimitedStack i.stack).link := ⟨_, _, at_.link⟩
  have medium : m.base.medium = .Ethernet := related.medium.symm.trans (show i.stack.link.medium = _ from later_ethernet hop)
  have eth : EthernetAt headed := (related.header (LinkReceiveLimit.unboundedReceive_header hop).1).ethernet medium
  have now_ : i.stack.link.now = i.stack.last_now :=
    UScalar.eq_of_val_eq (Nat.le_antisymm there.ready.linkClock none_.1)
  have asks := there.called.still_asks eth (related.hold medium) none_.idle (now_ ▸ stack_time_half there.maxTime) goes hop (now_ ▸ want)
  rw [AddressOctets.u32_from_to, now_] at asks
  exact asks

/-- **The start.** IP has a header for the datagram, Link has nothing to do and has to look the hop up first. The stack
asks Link for it, as a transport's step does. -/
theorem PathWaits4.refused (there : PublicLowerReached p i m) (at_ : LowerAt m (unlimitedStack i.stack))
    (none_ : LinkLayerForm.NoneDue i.stack.link i.stack.last_now) (routes : IpRoutesNow i.stack)
    (asks : AsksPath4 source destination tos request) {header : layer.Header (fictionet_interface_packets.Frame U32)}
    {ip} (ready : (ipTakes p.ip).LayerInst.header i.stack.ip request = ok (.Now header, ip)) {headed asked link token}
    (hop : p.link.takes.LayerInst.header i.stack.link header.requested = ok (.Later, headed))
    (want : p.link.takes.LayerInst.want headed i.stack.last_now header.requested = ok asked)
    (resolving : p.link.takes.LayerInst.resolving_v6 asked header.requested = ok (token, link))
    (same : synced.link = link ∧ synced.ip = ip) :
    PathWaits4 synced i.stack.last_now source destination tos := by
  intro view next reads held route
  obtain ⟨_, carries⟩ := at_.ip_carries request
  obtain ⟨-, rfl⟩ := Library.ok_pair_inj (carries.header.symm.trans ready)
  rw [same.2] at reads
  have answers := answers at_ routes asks ready reads held (.inl nofun)
  rw [route] at answers
  obtain ⟨_, is, goes⟩ := answers
  cases is
  rw [same.1]
  exact .inl (frame_still_asks4 there at_ none_ goes hop want resolving)

#print axioms PathWaits4.untold
#print axioms PathWaits4.no_hop
#print axioms PathWaits4.refused

end StackGlue.Poll
