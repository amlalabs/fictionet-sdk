import IpLayer.Top.RoutesRest
import StackProofs.Top.Glue.PathWaits6

/-! # How an IPv6 datagram waits for the layers below it -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_core.addresses fictionet_stack
open IpLayerTop LinkLayerTop
open StackDriven.Prepare (ipTakes linkTakes)
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

/-- What IP or Link deferred for the first datagram of a row. An IP wait names
the tentative source. A Link wait names the next hop, including when the
source is accepted through a route. -/
def DatagramDelay6 {R MB : Usize} (a : Stack R MB) (t : U64) (source destination : U128) : Prop :=
  ∀ view, IpReads (ipMem R MB) a.ip view →
    (view.holds6 source = false ∧ ∃ addr ∈ view.addresses6.configured, addr.address = source) ∨
      (∃ addr, view.holds6 addr = true) ∧ ∃ hop, view.nextHop6 t destination = some hop ∧
        (a.link.medium = .Ethernet ∧ StillAsks6 a.link hop a.last_now ∨ a.lookups = .PutOff)

variable {R MB : Usize} {a b : Stack R MB} {t : U64}

theorem DatagramDelay6.untold {source destination : U128} (delay : DatagramDelay6 a t source destination)
    (untold : Untold a b) : DatagramDelay6 b t source destination := by
  intro view reads
  obtain ⟨before, read⟩ := IpReads.exists StackDriven.ipMem_laws a.ip
  obtain ⟨_, after, routed⟩ := untold.ip before read
  cases after.unique reads
  have admission := congrArg IpAdmissionView.addresses6 (show view.toIpAdmissionView = _ from routed)
  simp only [IpAdmissionView.holds6]
  rw [show view.addresses6 = before.addresses6 from admission]
  rw [routed.next_hop6, untold.clock, untold.link.medium]
  exact (delay before read).imp_right fun ⟨assigned, hop, goes, asks⟩ =>
    ⟨assigned, hop, goes, asks.imp (.imp_right untold.link.asks6) untold.lookups⟩

variable {p : PublicProfile} {m : PublicModel p} {i : p.Iface} {next : Stack p.R p.MB}
  {source destination : U128} {request : fictionet_interface_datagrams.IpSend U32 Unit}

/-- IP defers because the named source is still tentative. -/
theorem DatagramDelay6.of_ip_later (at_ : LowerAt m (unlimitedStack i.stack))
    (from_ : request.source = .V6 (core.num.U128.to_be_bytes source))
    (to_ : request.destination = .V6 (core.num.U128.to_be_bytes destination))
    {ip} (run : (ipTakes p.R p.MB).LayerInst.header i.stack.ip request = ok (.Later, ip)) :
    DatagramDelay6 i.stack i.stack.last_now source destination := by
  intro view reads
  obtain ⟨_, carries⟩ := at_.ip_carries request
  obtain ⟨rfl, _⟩ := Library.ok_pair_inj (carries.header.symm.trans run)
  obtain ⟨_, _, _, _, _, _, unified⟩ := at_.ip
  exact .inl (by
    simpa only [AddressOctets.u128_from_to] using unified.inv.routed.header_later_source6 reads from_ to_ carries.decides)

private theorem header_now (at_ : LowerAt m (unlimitedStack i.stack)) (routes : IpRoutesNow i.stack)
    (from_ : request.source = .V6 (core.num.U128.to_be_bytes source))
    (to_ : request.destination = .V6 (core.num.U128.to_be_bytes destination))
    (named : source ≠ 0#u128) {header ip}
    (ready : (ipTakes p.R p.MB).LayerInst.header i.stack.ip request = ok (.Now header, ip))
    {view} (reads : IpReads (ipMem p.R p.MB) i.stack.ip view) :
    (∃ a, view.holds6 a = true) ∧ ∃ hop, view.nextHop6 i.stack.last_now destination = some hop ∧
      header.requested.next_hop = .V6 (core.num.U128.to_be_bytes hop) := by
  obtain ⟨_, carries⟩ := at_.ip_carries request
  obtain ⟨rfl, _⟩ := Library.ok_pair_inj (carries.header.symm.trans ready)
  obtain ⟨_, _, _, _, _, _, unified⟩ := at_.ip
  have carried := unified.inv.routed.header_now_hop6 reads from_ to_ carries.decides
  simp only [AddressOctets.u128_from_to] at carried
  rw [routes.2.next_hop6 reads destination] at carried
  exact ⟨carried.2 named, carried.1⟩

/-- The lookup pass can put off a header IP accepted. -/
theorem DatagramDelay6.of_lookup_put_off (at_ : LowerAt m (unlimitedStack i.stack)) (routes : IpRoutesNow i.stack)
    (from_ : request.source = .V6 (core.num.U128.to_be_bytes source))
    (to_ : request.destination = .V6 (core.num.U128.to_be_bytes destination))
    (named : source ≠ 0#u128) {header}
    (ready : (ipTakes p.R p.MB).LayerInst.header i.stack.ip request = ok (.Now header, i.stack.ip))
    (ip : next.ip = i.stack.ip) (lookups : next.lookups = .PutOff) :
    DatagramDelay6 next i.stack.last_now source destination := by
  intro view reads
  obtain ⟨assigned, hop, goes, _⟩ := header_now at_ routes from_ to_ named ready (ip ▸ reads)
  exact .inr ⟨assigned, hop, goes, .inr lookups⟩

/-- When IP has a header and Link starts or keeps a lookup, it is for the
datagram's next hop. -/
theorem DatagramDelay6.of_link_later (there : PublicLowerReached p i m) (at_ : LowerAt m (unlimitedStack i.stack))
    (none_ : LinkLayerForm.NoneDue i.stack.link i.stack.last_now) (routes : IpRoutesNow i.stack)
    (from_ : request.source = .V6 (core.num.U128.to_be_bytes source))
    (to_ : request.destination = .V6 (core.num.U128.to_be_bytes destination))
    (named : source ≠ 0#u128) {header ip} (ready : (ipTakes p.R p.MB).LayerInst.header i.stack.ip request = ok (.Now header, ip))
    {headed asked link token}
    (hop : linkTakes.LayerInst.header i.stack.link header.requested = ok (.Later, headed))
    (want : linkTakes.LayerInst.want headed i.stack.last_now header.requested = ok asked)
    (resolving : linkTakes.LayerInst.resolving_v6 asked header.requested = ok (token, link))
    (same : next.link = link ∧ next.ip = ip ∧ next.last_now = i.stack.last_now) :
    DatagramDelay6 next i.stack.last_now source destination := by
  intro view reads
  obtain ⟨_, carries⟩ := at_.ip_carries request
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (carries.header.symm.trans ready)
  obtain ⟨_, read, _⟩ := LinkEffect.resolving_v6_read asked header.requested
  obtain ⟨_, rfl⟩ := Library.ok_pair_inj (read.symm.trans resolving)
  rw [same.2.1] at reads
  obtain ⟨assigned, address, route, goes⟩ := header_now at_ routes from_ to_ named ready reads
  have related : LinkRelated m.base (unlimitedStack i.stack).link := ⟨_, _, at_.link⟩
  have ethernet : i.stack.link.medium = .Ethernet := later_ethernet hop
  have eth : EthernetAt headed := (related.header (LinkReceiveLimit.unboundedReceive_header hop).1).ethernet
    (related.medium.symm.trans ethernet)
  have now_ : i.stack.link.now = i.stack.last_now :=
    UScalar.eq_of_val_eq (Nat.le_antisymm there.ready.linkClock none_.1)
  have asks := there.called.still_asks6 eth none_.idle le_rfl (fun told => (none_.idle.timers told).2) goes hop (now_ ▸ want)
  rw [AddressOctets.u128_from_to, now_] at asks
  rw [same.1, same.2.2]
  exact .inr ⟨assigned, address, route,
    .inl ⟨((LookupsKept.header hop).trans (.want want)).medium.trans ethernet, asks⟩⟩

/-- While the route stays live, the reason for the deferral holds at rest. -/
theorem DatagramDelay6.at_rest {a : Stack p.R p.MB} {t : U64}
    (waits : DatagramDelay6 a a.last_now source destination) (ready : LowerStackReady a)
    (clock : a.last_now.val ≤ t.val) (routes : RoutesRest (ipMem p.R p.MB) a.ip t) :
    DatagramDelay6 a t source destination := by
  intro view reads
  rw [routes.next_hop6 reads ready.ipClock clock destination]
  exact waits view reads

#print axioms DatagramDelay6.of_ip_later
#print axioms DatagramDelay6.of_link_later
#print axioms DatagramDelay6.at_rest

end StackGlue.Poll
