import LinkLayer.Top.Form.Replies
import StackProofs.Top.Accept.AddressesShown
import StackProofs.Top.Accept.CarriedRun
import StackProofs.Top.Accept.LinkAsked
import StackProofs.Top.Accept.WireRead
import StackProofs.Top.Glue.PollNetTraceLinkHeld

/-! # `CallShows.arp`: an ARP reply says ours only of an address the interface shows

Link answers from the addresses it held before the call and those installed in it (`linkConfigRuns_replies`). The first
are the ones last applied (`AppliedHeld`), the second are asked for only as the interface shows them (`link4_asked`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_layer_ip Machines
open LinkLayerForm LinkLayerState StackAcceptJoin

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {before after : p.State} {call : PublicCall p before after} {m next : PublicModel p}
  {seen : List (PublicObservation p)} {s : Settings} {step : Step}

/-- The addresses shown, as Link's rules write them. -/
private theorem shown4_eq (addressing : iface.Addressing) :
    shown4 addressing = ((requested4 addressing).map Cidr4.address).map bytes4 := by
  change ((requested4 addressing).map fun c => (c.address.val, c.«prefix».val)).map _ = _
  rw [List.map_map, List.map_map]
  exact List.map_congr_left fun c _ => four_octets c.address

/-- An address Link's rules hold at a reached state is one the interface shows. -/
private theorem held_shown (reached : PublicReached p before m) {now : U64} {cs : LinkConfigState}
    (reads : EthernetReads { (unlimitedStack before.ifaceState.stack).link with now } cs) :
    ∀ x ∈ cs.state.addrs4, x.2 ∈ shown4 before.ifaceState.cx.addressing := by
  intro x mem
  obtain ⟨a, native, rfl⟩ := List.mem_map.mp (reads.addrs4.mem_iff.mp mem)
  change a ∈ LinkAddress4.held4 before.ifaceState.stack.link at native
  rw [reached.lower.held.link.addrs4, List.mem_eraseDups] at native
  rw [shown4_eq, reached.lower.held.addresses]
  exact List.mem_map_of_mem native

/-- Every ARP reply Link's rules make in a call that leaves the addresses shown is from one of them. -/
private theorem replies_shown (reached : PublicReached p before m) (saw : call.Saw m next seen)
    (valid : call.Valid p m next seen) (there : PublicReached p after next) (shown : StepOf call step) (g : Program)
    (medium : MediumHeld before s) (ethernet : s.medium = .Ethernet)
    (same : heldBy after.ifaceState.cx.addressing false = heldBy before.ifaceState.cx.addressing false) :
    ∀ w, .frame w ∈ (linkConfigRfc m.base.linkCfg).madeDown (PublicObservation.linkSteps seen) →
      (w.drop 12).take 2 = [8, 6] → (w.drop 20).take 2 = [0, 2] → (w.drop 28).take 4 ∈ shown4 step.addressing := by
  have ether := reached.bareIp
  rw [← reached.lower.medium, medium.trans ethernet] at ether
  obtain ⟨cs, first, _, reads⟩ := reached.link_reads (medium.trans ethernet)
  obtain ⟨_, runs, -⟩ := there.link_reads ((medium.step reached valid there).trans ethernet)
  rw [valid.follows.base, valid.follows.linkLog] at runs
  refine (linkConfigRuns_replies (P := (· ∈ shown4 step.addressing)) ether (fun a mem => ?_) first (fun x mem => ?_)
    (fun a mem => ?_) runs).2
  · rw [shown4] at mem
    obtain ⟨_, -, rfl⟩ := List.mem_map.mp mem
    simp [FictionetSpec.Ip.natBytes]
  · rw [shown.addressing_eq, shown4, same]
    exact held_shown reached reads x mem
  · refine (link4_asked (items := []) (g := g) reached there valid.follows saw shown (.install a) ?_).2 a rfl
    rcases mem with mem | mem <;> exact List.mem_map_of_mem (f := linkEventOf) mem

/-- **`arp` for one public call**: the step of its run. -/
theorem arp_shown {entries : List (PublicDeviceEntry p.D)} {calls : List (PublicDeviceCall p.D)} {g : Program}
    (reached : PublicReached p before m) (saw : call.Saw m next seen) (ordered : call.Ordered m next seen entries calls)
    (there : PublicReached p after next) (medium : MediumHeld before s) (limit : LimitHeld before g)
    (ran : RunStepOf call step) (items : List UdpItem) :
    s.medium = .Ethernet → ∀ frame ∈ step.wrote, ∀ a, saysOurs frame = some a →
      a ∈ (heldBy step.addressing false).map Prod.fst := by
  intro ethernet frame wrote a claims
  have same : heldBy after.ifaceState.cx.addressing false = heldBy before.ifaceState.cx.addressing false := by
    have addresses := call.addresses_after reached.lower.held.context false
    cases call with
    | setIpAddrs =>
      rw [(run_lists (rx := []) (tx := []) ordered ran ordered.valid.device).2] at wrote
      cases wrote
    | _ => exact addresses
  have before_ := reached.crossed.lower.lower
  have after_ := there.crossed.lower.lower
  rw [ordered.valid.follows.base, ordered.valid.follows.linkLog, ordered.valid.follows.linkEvents] at after_
  rw [m.base.linkRfc] at before_ after_
  have made := written_read (made_of_kept before_ after_)
  rw [wrote_of_frames (events := PublicObservation.links seen) (run_frames ordered limit ran items)] at made
  obtain ⟨down, mem, is⟩ := List.mem_filterMap.mp (made ▸ List.mem_map_of_mem wrote)
  obtain rfl : down = .frame (frame.map _root_.Link.ofWire) := by
    cases down with
    | frame octets => exact congrArg _ (Option.some.inj is)
    | _ => cases is
  unfold saysOurs at claims
  split at claims
  case isFalse => cases claims
  case isTrue reply =>
    obtain rfl := Option.some.inj claims
    have sender := replies_shown reached saw ordered.valid there ran.shown g medium ethernet same _ mem
      (octets_of_word (hi := 8) (lo := 6) reply.1 (by decide) (by decide))
      (octets_of_word (hi := 0) (lo := 2) reply.2 (by decide) (by decide))
    rw [shown4_eq] at sender
    obtain ⟨_, held, octets⟩ := List.mem_map.mp sender
    obtain ⟨_, given, rfl⟩ := List.mem_map.mp held
    rw [long_of_octets octets.symm]
    exact List.mem_map.mpr ⟨_, List.mem_map_of_mem given, rfl⟩

#print axioms arp_shown

end StackAccept
