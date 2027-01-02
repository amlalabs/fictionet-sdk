import StackProofs.Top.Glue.PathWaits4

/-! # How a datagram from an IPv4 source taken by any-IP waits -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
open IpLayerTop LinkLayerTop
open StackDriven.Prepare (ipTakes)
open StackEffect.Tx (ipMem)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

/-- IP admitted the unheld source and the hop it chose still waits. -/
def DatagramTakenWait4 {im : IpMemory} (a : stackOn! lm im) (t : U64) (source destination : U32) (tos : U8) : Prop :=
  ∀ view, IpReads (ipMem im) a.ip view → view.holds4 source = false →
    let at_ := { view.toIpAdmissionView with stored := t }
    at_.takes4 source = true ∧
      ∃ hop, at_.nextHop4 t source destination tos = some hop ∧
        (StillAsks a.link hop t ∨ StackEffect.Tx.putOff a.lookups)

theorem DatagramTakenWait4.untold {im : IpMemory} {a b : stackOn! lm im} {t : U64} {source destination : U32} {tos : U8}
    (waits : DatagramTakenWait4 a t source destination tos) (untold : Untold a b) :
    DatagramTakenWait4 b t source destination tos := by
  intro view reads unheld
  obtain ⟨before, read⟩ := IpReads.exists StackDriven.ipMem_laws a.ip
  obtain ⟨_, after, routed⟩ := untold.ip before read
  cases after.unique reads
  have same : view.toIpAdmissionView = _ := routed
  have no : before.holds4 source = false := by rwa [same] at unheld
  obtain ⟨takes, hop, goes, asks⟩ := waits before read no
  have kept : StillAsks b.link hop t ∨ StackEffect.Tx.putOff b.lookups := asks.imp (·.kept untold.link) untold.lookups
  dsimp only
  rw [same]
  exact ⟨takes, hop, goes, kept⟩

variable {p : PublicProfile} {m : PublicModel p} {i : p.Iface} {next : stackOn! p.link p.ip}
  {source destination : U32} {tos : U8} {request : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading}

private theorem answered (at_ : LowerAt m (unlimitedStack i.stack)) (asks : AsksPath4 source destination tos request)
    (named : source ≠ 0#u32) {answer ip}
    (ran : (ipTakes p.ip).LayerInst.header i.stack.ip request = ok (answer, ip))
    (takes : ∀ why, answer ≠ .Never why) {view} (reads : IpReads (ipMem p.ip) i.stack.ip view)
    (unheld : view.holds4 source = false) :
    view.takes4 source = true ∧ AnswersHop4 (view.nextHop4 i.stack.ip.host.now source destination tos) answer := by
  obtain ⟨_, carries⟩ := at_.ip_carries request
  obtain ⟨rfl, _⟩ := Library.ok_pair_inj (carries.header.symm.trans ran)
  obtain ⟨_, _, _, _, _, _, unified⟩ := at_.ip
  simpa only [AddressOctets.u32_from_to, asks.tos] using unified.inv.routed.header_taken_hop4 reads
    asks.source asks.destination (by simpa only [AddressOctets.u32_from_to] using named)
    (by simpa only [AddressOctets.u32_from_to] using unheld) carries.decides takes

theorem DatagramTakenWait4.of_ip_later (at_ : LowerAt m (unlimitedStack i.stack))
    (asks : AsksPath4 source destination tos request) (named : source ≠ 0#u32) {ip}
    (ran : (ipTakes p.ip).LayerInst.header i.stack.ip request = ok (.Later, ip)) :
    DatagramTakenWait4 i.stack i.stack.last_now source destination tos :=
  fun _ reads unheld => (answered at_ asks named ran nofun reads unheld).2.elim

private theorem next_hop (at_ : LowerAt m (unlimitedStack i.stack)) (routes : IpRoutesNow i.stack)
    (asks : AsksPath4 source destination tos request) (named : source ≠ 0#u32) {header ip}
    (ran : (ipTakes p.ip).LayerInst.header i.stack.ip request = ok (.Now header, ip))
    {view} (reads : IpReads (ipMem p.ip) i.stack.ip view) (unheld : view.holds4 source = false) :
    let clock := i.stack.last_now
    let atClock := { view.toIpAdmissionView with stored := clock }
    atClock.takes4 source = true ∧ ∃ hop, atClock.nextHop4 clock source destination tos = some hop ∧
      header.requested.next_hop = .V4 (core.num.U32.to_be_bytes hop) := by
  obtain ⟨taken, answer⟩ := answered at_ asks named ran nofun reads unheld
  rw [routes.2.next_hop4 reads source destination tos] at answer
  have takes : ({ view.toIpAdmissionView with stored := i.stack.last_now } : IpAdmissionView).takes4 source = view.takes4
      source := by
    unfold IpAdmissionView.takes4
    rw [routes.2.select_route4 reads]
    rfl
  refine ⟨takes.trans taken, ?_⟩
  unfold IpAdmissionView.nextHop4 at answer ⊢
  rw [takes]
  exact answer

theorem DatagramTakenWait4.of_link_later (there : PublicLowerReached p i m) (at_ : LowerAt m (unlimitedStack i.stack))
    (settled : LinkSettled i.stack.last_now i.stack.link i.stack.link) (routes : IpRoutesNow i.stack)
    (asks : AsksPath4 source destination tos request) (named : source ≠ 0#u32) {header ip}
    (ran : (ipTakes p.ip).LayerInst.header i.stack.ip request = ok (.Now header, ip)) {headed asked link token}
    (hop : p.link.takes.LayerInst.header i.stack.link header.requested = ok (.Later, headed))
    (want : p.link.takes.LayerInst.want headed i.stack.last_now header.requested = ok asked)
    (resolving : p.link.takes.LayerInst.resolving_v6 asked header.requested = ok (token, link))
    (same : next.link = link ∧ next.ip = ip) :
    DatagramTakenWait4 next i.stack.last_now source destination tos := by
  intro view reads unheld
  obtain ⟨_, carries⟩ := at_.ip_carries request
  obtain ⟨_, rfl⟩ := Library.ok_pair_inj (carries.header.symm.trans ran)
  rw [same.2] at reads
  obtain ⟨taken, dest, goes, actual⟩ := next_hop at_ routes asks named ran reads unheld
  exact ⟨taken, dest, goes, .inl (same.1.symm ▸ frame_still_asks4 there at_ settled actual hop want resolving)⟩

theorem DatagramTakenWait4.of_lookup_put_off (at_ : LowerAt m (unlimitedStack i.stack)) (routes : IpRoutesNow i.stack)
    (asks : AsksPath4 source destination tos request) (named : source ≠ 0#u32) {header}
    (ran : (ipTakes p.ip).LayerInst.header i.stack.ip request = ok (.Now header, i.stack.ip))
    (same : next.ip = i.stack.ip) (put : StackEffect.Tx.putOff next.lookups) :
    DatagramTakenWait4 next i.stack.last_now source destination tos := by
  intro view reads unheld
  rw [same] at reads
  obtain ⟨taken, hop, goes, _⟩ := next_hop at_ routes asks named ran reads unheld
  exact ⟨taken, hop, goes, .inr put⟩

end StackGlue.Poll
