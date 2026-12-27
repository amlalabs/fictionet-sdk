import StackProofs.Top.Accept.DatagramAtRest
import StackProofs.Top.Accept.LinkOctets
import StackProofs.Top.Accept.PutOffByRecords
import StackProofs.Top.Control.PublicRecord

/-! # The oldest IPv4 datagram from a source taken by any-IP -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open IpLayerTop IpLayerWire LinkLayerTop LinkLayerState
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll StackAcceptJoin StackEffect.Tx

variable {p : PublicProfile} {s : Settings} {n : Nat} {state : p.State} {m : PublicModel p}
  {g : Program} {r : Records} {clock : Int} {slot : Usize} {x : Nat × Datagram} {others : List (Nat × Datagram)}

/-- The queued head from an IPv4 source IP takes only through any-IP waits for IP's own hop. -/
theorem datagrams_left4_any_ip (stood : Stood codeOffsets s n state m g r) (rest : AtRest state (msOf clock))
    (head : waiting r slot = x :: others) {source destination : U32}
    (from_ : x.2.source = .V4 (core.num.U32.to_be_bytes source))
    (to_ : x.2.to_.remote.address = .V4 (core.num.U32.to_be_bytes destination))
    (named : source ≠ 0#u32) {view : IpHostView}
    (reads : IpReads (ipMem p.R p.MB) state.ifaceState.stack.ip view) (unheld : view.holds4 source = false) :
    WaitsByAnyIp s r (msOf clock) x.2 := by
  obtain ⟨t, at_, small⟩ := time_of_ms clock
  have rested : AtRest state t.val := at_.symm ▸ rest
  have reached := stood.with_.reached
  obtain ⟨timer, routes⟩ := rested.lower_waits reached stood.with_.table.ready stood.link small
  have path := (stood.with_.datagram_path_waits stood.datagramPaths rested head).taken4 source destination from_ to_ named
  obtain ⟨takes, hop, goes, waitingHop⟩ := path view reads unheld
  have same := routes.taking4 reads reached.lower.ready.ipClock rested.clock source destination 0#u8
  have asked := (waitingHop.resolve_right (stood.link.over ▸ nofun)).later reached.lower.ready.linkClock timer
  have duty := still_asked stood rested asked
  obtain ⟨_, _, _, _, _, st, recorded⟩ := reached.ipRel.1
  have now_ {P : IpEvolvedState → Prop} (holds : P st) : IpNow s r P := by
    refine ⟨st, ?_, holds⟩
    unfold ipStart
    rw [stood.with_.holds.ip, stood.with_.records.ipLog]
    exact (recorded.control reached.covered).control.any_start
  let atClock := { view.toIpAdmissionView with stored := t }
  have fields := recorded.inv.routed.reads4 reads
  have addresses : atClock.addresses4 = st.addrs4 := fields.2.1.trans recorded.addrs4Eq.symm
  have routes4 : atClock.tried4 = st.tried4 := fields.2.2.trans recorded.routes4Eq.symm
  have anyIp : atClock.config.any_ip = st.anyIp :=
    congrArg (·.any_ip) (fields.1.trans recorded.cfgBase)
  have taken : st.takes4 t source = true :=
    (IpEvolvedState.takes4_view anyIp addresses routes4 source).trans (same.1.trans takes)
  have sourceRead : st.takenFrom4 t source destination = atClock.takenFrom4 source destination := by
    unfold IpEvolvedState.takenFrom4 IpAdmissionView.takenFrom4
    have missing : (atClock.addresses4.any fun cidr => decide (cidr.address = source)) = false := unheld
    rw [taken, ← addresses, missing, show atClock.holds4 source = false from unheld, same.1, takes]
  have first := (recorded.inv.routed.record_taken_hop4 recorded.noStale4 reads (now := t)
    (source := source) (destination := destination) (tos := 0#u8)).mpr ⟨hop, same.2.trans goes, rfl⟩
  rw [← recorded.hostConfig_eq, ← recorded.routes4Eq, ← recorded.routes6Eq, ← sourceRead] at first
  have notHeld : (st.hostConfig m.base.ipCfg).local4 (natBytes 4 source.val) = false := by
    rw [recorded.hostConfig_eq, recorded.inv.routed.record_holds4 reads, unheld]
  rw [← stood.with_.holds.ip] at first notHeld
  refine ⟨by rw [from_]; rfl, ?_, natBytes 4 hop.val, ?_, ?_⟩
  · rw [from_, ipAddrOf_v4]
    exact now_ (by simpa [natBytes] using notHeld)
  · refine now_ ⟨t, source, destination, at_, ?_, ?_, taken, ?_⟩
    · rw [from_, valueOf, AddressOctets.u32_from_to]
    · rw [to_, valueOf, AddressOctets.u32_from_to]
    · rw [← at_, from_, to_, ipAddrOf_v4, ipAddrOf_v4]
      have key : pathOf (natBytes 4 source.val) (natBytes 4 destination.val) 0 =
          ⟨false, natBytes 4 source.val, natBytes 4 destination.val, 0⟩ := by simp [pathOf, natBytes]
      rw [key]
      exact orderedFirstHop_tried6.mp first
  · rw [four_octets, ← at_]
    exact duty

#print axioms datagrams_left4_any_ip

end StackAccept
