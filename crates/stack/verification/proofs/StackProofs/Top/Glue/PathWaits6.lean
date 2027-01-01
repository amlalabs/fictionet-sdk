import IpLayer.Top.HeaderArguments6
import LinkLayer.Top.LooksUp6
import StackProofs.Top.Glue.PathWaits4

/-! # An IPv6 path that waits for its next hop

`PathWaits6 s t source destination`: where IP sends this path at `t`, Link has no link address for the next hop. It still
asks for one, or a lookup is put off until the rest of the output is out. It starts and lasts as an IPv4 path does
(`PathWaits4`). Link asks at the clock: a later call may find a place that has come free. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
open IpLayerTop LinkLayerTop
open StackDriven.Prepare (ipTakes)
open StackEffect.Tx (ipMem)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

/-- IP carries a segment to this destination: it is not ::, ::1 or a group (RFC 4291 2.5.2, 2.5.3, 2.7). -/
def Away6 (destination : U128) : Prop := destination.val ≠ 0 ∧ destination.val ≠ 1 ∧ destination.val / 2 ^ 120 ≠ 255

/-- An address the host does not hold has no path here. Link looks a neighbor up on Ethernet only. -/
def PathWaits6 {im : IpMemory} (s : stackOn! lm im) (t : U64) (source destination : U128) : Prop :=
  ∀ view hop, IpReads (ipMem im) s.ip view → view.holds6 source = true →
    view.nextHop6 t destination = some hop →
      Unresolved6 s.link hop ∧ (s.link.medium = .Ethernet ∧ StillAsks6 s.link hop s.last_now ∨ s.lookups = .PutOff)

theorem PathWaits6.untold {im : IpMemory} {a b : stackOn! lm im} {t : U64} {source destination : U128}
    (waits : PathWaits6 a t source destination) (untold : Untold a b) : PathWaits6 b t source destination := by
  intro view hop reads held route
  obtain ⟨before, read⟩ := IpReads.exists StackDriven.ipMem_laws a.ip
  obtain ⟨_, after, routed⟩ := untold.ip before read
  cases after.unique reads
  rw [show view.holds6 source = before.holds6 source from
    congrArg (·.holds6 source) (show view.toIpAdmissionView = _ from routed)] at held
  rw [untold.clock, untold.link.medium]
  exact (waits before hop read held ((routed.next_hop6 _ _).symm.trans route)).imp
    untold.link.learns.unresolved (.imp (.imp_right untold.link.asks6) untold.lookups)

/-- `request` asks IP to carry a TCP segment from `source` to `destination`. -/
structure AsksPath6 (source destination : U128) (request : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading) : Prop where
  source : request.source = .V6 (core.num.U128.to_be_bytes source)
  destination : request.destination = .V6 (core.num.U128.to_be_bytes destination)
  protocol : request.protocol = 6#u8
  bare : request.options.len = 0#u8

variable {p : PublicProfile} {m : PublicModel p} {i : p.Iface} {synced : stackOn! p.link p.ip} {source destination : U128}
  {request : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading}

/-- IP's answer to a transport is the hop of the path. -/
private theorem answers (at_ : LowerAt m (unlimitedStack i.stack)) (routes : IpRoutesNow i.stack)
    (asks : AsksPath6 source destination request) {answer ip}
    (ran : (ipTakes p.ip).LayerInst.header i.stack.ip request = ok (answer, ip)) {view}
    (reads : IpReads (ipMem p.ip) i.stack.ip view) (held : view.holds6 source = true)
    (carried : answer ≠ .Never .Arguments ∨ Away6 destination) :
    AnswersHop6 (view.nextHop6 i.stack.last_now destination) answer := by
  obtain ⟨_, carries⟩ := at_.ip_carries request
  obtain ⟨rfl, -⟩ := Library.ok_pair_inj (carries.header.symm.trans ran)
  obtain ⟨_, _, _, _, _, _, unified⟩ := at_.ip
  have inv := unified.inv.routed
  have takes := inv.takes6 reads asks.source asks.destination asks.protocol asks.bare carries.decides
  have := inv.header_hop6 reads asks.source asks.destination carries.decides
  simp only [AddressOctets.u128_from_to] at this takes
  rw [← routes.2.next_hop6 reads]
  exact this held (carried.elim id (takes held))

/-- **A path without a hop.** IP does not carry the segment, and not because it is too large. -/
theorem PathWaits6.no_hop (at_ : LowerAt m (unlimitedStack i.stack)) (routes : IpRoutesNow i.stack)
    (asks : AsksPath6 source destination request) {answer ip}
    (ran : (ipTakes p.ip).LayerInst.header i.stack.ip request = ok (answer, ip))
    (carried : answer ≠ .Never .Arguments ∨ Away6 destination) (no : ∀ header, answer ≠ .Now header)
    (small : ∀ most, answer ≠ .Never (.TooLarge most)) : PathWaits6 i.stack i.stack.last_now source destination := by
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

/-- **The start.** IP has a header for the segment, Link has nothing to do and has to look the hop up first. The stack
asks Link for it, as a transport's step does, or puts the lookup off. -/
theorem PathWaits6.refused (there : PublicLowerReached p i m) (at_ : LowerAt m (unlimitedStack i.stack))
    (none_ : LinkLayerForm.NoneDue i.stack.link i.stack.last_now) (routes : IpRoutesNow i.stack)
    (asks : AsksPath6 source destination request) {header : layer.Header (fictionet_interface_packets.Frame U32)}
    {ip} (ready : (ipTakes p.ip).LayerInst.header i.stack.ip request = ok (.Now header, ip)) {headed asked link token}
    (hop : p.link.takes.LayerInst.header i.stack.link header.requested = ok (.Later, headed))
    (want : p.link.takes.LayerInst.want headed i.stack.last_now header.requested = ok asked ∨
      asked = headed ∧ synced.lookups = .PutOff)
    (resolving : p.link.takes.LayerInst.resolving_v6 asked header.requested = ok (token, link))
    (same : synced.link = link ∧ synced.ip = ip ∧ synced.last_now = i.stack.last_now) :
    PathWaits6 synced i.stack.last_now source destination := by
  intro view next reads held route
  obtain ⟨_, carries⟩ := at_.ip_carries request
  obtain ⟨-, rfl⟩ := Library.ok_pair_inj (carries.header.symm.trans ready)
  obtain ⟨_, read, -⟩ := LinkEffect.resolving_v6_read asked header.requested
  obtain ⟨-, rfl⟩ := Library.ok_pair_inj (read.symm.trans resolving)
  rw [same.2.1] at reads
  have answers := answers at_ routes asks ready reads held (.inl nofun)
  rw [route] at answers
  obtain ⟨_, is, goes⟩ := answers
  cases is
  have related : LinkRelated m.base (unlimitedStack i.stack).link := ⟨_, _, at_.link⟩
  have ethernet : i.stack.link.medium = .Ethernet := later_ethernet hop
  have eth : EthernetAt headed := (related.header (LinkReceiveLimit.unboundedReceive_header hop).1).ethernet
    (related.medium.symm.trans ethernet)
  have now_ : i.stack.link.now = i.stack.last_now :=
    UScalar.eq_of_val_eq (Nat.le_antisymm there.ready.linkClock none_.1)
  have lacks := later_unresolved eth goes (there.called.later_again hop)
  rw [same.1, same.2.2]
  rcases want with want | ⟨rfl, off⟩
  · have asks := there.called.still_asks6 eth none_.idle le_rfl (fun told => (none_.idle.timers told).2) goes hop (now_ ▸ want)
    rw [AddressOctets.u128_from_to] at lacks asks
    rw [now_] at asks
    exact ⟨(LookupsKept.want want).learns.unresolved lacks,
      .inl ⟨((LookupsKept.header hop).trans (.want want)).medium.trans ethernet, asks⟩⟩
  · rw [AddressOctets.u128_from_to] at lacks
    exact ⟨lacks, .inr off⟩

#print axioms PathWaits6.untold
#print axioms PathWaits6.no_hop
#print axioms PathWaits6.refused

end StackGlue.Poll
