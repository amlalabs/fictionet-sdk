import StackProofs.Top.Accept.HopLacks
import StackProofs.Top.Accept.PathLeaves
import StackProofs.Top.Accept.RecordGoes
import StackProofs.Top.Accept.RecordHops4
import StackProofs.Top.Glue.PathsWait

/-! # A path of TCP that waited had no link address for its hop

TCP's path waited where the poll had nothing more to send (`SegmentWaits`), and IP gives it the same hop after the poll
(`HopsKept`). If it goes to one hop alone, that is an IPv6 neighbor for which Link had no link address there. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open FictionetSpec.Ip (natBytes)
open IpLayerTop LinkLayerState
open TcpLayerTop (localAddrOf remoteAddrOf)

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll StackAcceptJoin

variable {p : PublicProfile} {s : Settings} {n : Nat} {mid after : p.State} {next : PublicModel p} {g : Program}
  {r : Records}

/-- **The one hop of a path that waited had no link address.** -/
theorem path_lacks (hops : HopsKept mid.ifaceState.stack.ip after.ifaceState.stack.ip)
    (stood : Stood codeOffsets s n after next g r) {who : Option fictionet_layer_tcp.Owed}
    {network : fictionet_proto_tcp.segment.Network} {tos : U8}
    (waits : SegmentWaits mid.ifaceState.stack after.ifaceState.stack.last_now who network tos)
    (away : who = none → match (generalizing := false) network with
      | .V4 _ destination => Away4 destination
      | .V6 _ destination => Away6 destination)
    (held : ¬ NotHeld s r (wireOf (localAddrOf network))) {a : _root_.Link.Nd.Ip6}
    (goes : GoesTo s r after.ifaceState.stack.last_now.val
      (pathOf (wireOf (localAddrOf network)) (wireOf (remoteAddrOf network)) tos.val) a.toList)
    (unique : ∀ hop, GoesTo s r after.ifaceState.stack.last_now.val
      (pathOf (wireOf (localAddrOf network)) (wireOf (remoteAddrOf network)) tos.val) hop → hop = a.toList) :
    HopLacks mid.ifaceState.stack a := by
  have ⟨reached, records, holds⟩ := And.intro stood.with_.reached (And.intro stood.with_.records stood.with_.holds)
  obtain ⟨view, read⟩ := IpReads.exists StackDriven.ipMem_laws mid.ifaceState.stack.ip
  obtain ⟨_, read', routed⟩ := hops view read
  cases network with
  | V4 source destination =>
    have holds4 := holds4_of_records reached records holds read' held
    obtain ⟨_, run, recorded⟩ := reached.record_hop4 read'
    have first := goes.in_run stood (holds.ip ▸ records.ipLog ▸ run.any_start)
    rw [holds.ip] at first
    obtain ⟨_, -, is⟩ := ((recorded source).2 holds4 _ destination tos _).mp first
    have := congrArg List.length is
    simp [natBytes] at this
  | V6 source destination =>
    have holds6 := holds6_of_records reached records holds read' held
    rw [show IpHostView.toIpAdmissionView _ = _ from routed] at holds6
    cases next_ : view.nextHop6 after.ifaceState.stack.last_now destination with
    | none =>
      obtain ⟨_, run, -, recorded⟩ := reached.record_hop6 read'
      have first := goes.in_run stood (holds.ip ▸ records.ipLog ▸ run.any_start)
      have none_ := (recorded source).2 after.ifaceState.stack.last_now destination tos.val
      rw [routed.next_hop6, next_, ← holds.ip] at none_
      exact (none_ ⟨_, first⟩).elim
    | some hop =>
      have goes := goes6_of_records reached records holds read' source tos.val ((routed.next_hop6 _ _).trans next_)
          (GoesTo.leaves goes)
      exact ⟨view, source, hop, read, holds6, (sixteen_octets hop).symm.trans (unique _ goes),
        (waits away view hop read holds6 next_).1⟩

end StackAccept
