import IpLayer.Top.Routes.AnySource6
import IpLayer.Top.Routes.OneFirstHop
import StackProofs.Top.Accept.PathLeaves
import StackProofs.Top.Accept.RecordHop
import StackProofs.Top.Accept.RecordHops4

/-! # The first hops of a path: one for IPv4, and for IPv6 the same from every source

Two IPv6 routes of one prefix length may name two routers (RFC 4191 3.2), so an IPv6 path can have more than one. -/

open Aeneas.Std fictionet_layer_ip
open FictionetSpec.Ip FictionetSpec.Ip.Host IpLayerTop

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll StackAcceptJoin

variable {p : PublicProfile} {s : Settings} {n : Nat} {state : p.State} {m : PublicModel p} {g : Program} {r : Records}
  {now : Nat} {hop : List UInt8}

theorem GoesTo.once4 (stood : Stood codeOffsets s n state m g r) {path : PathKey} (ipv4 : path.ipv6 = false)
    {other : List UInt8} (goes : GoesTo s r now path hop) (goes' : GoesTo s r now path other) : other = hop := by
  obtain ⟨st, run, -, first⟩ := goes
  refine (goes'.in_run stood run).unique ipv4 (fun one two => ?_) first
  exact Option.some.inj ((Option.mem_toList.mp one).symm.trans (Option.mem_toList.mp two))

theorem GoesTo.any_source6 (stood : Stood codeOffsets s n state m g r) {source other destination : List UInt8}
    {tos : Nat} (goes : GoesTo s r now ⟨true, source, destination, tos⟩ hop) :
    GoesTo s r now ⟨true, other, destination, tos⟩ hop := by
  obtain ⟨_, _, _, _, _, st, at_⟩ := stood.with_.reached.ipRel.1
  have run : ControlRun s.ip (ipStart s) r.ipLog st := by
    unfold ipStart
    rw [stood.with_.holds.ip, stood.with_.records.ipLog]
    exact (at_.control.reasons stood.with_.reached.covered).control.any_start
  have leaves := goes.leaves
  have first := firstHop_set6.mp (goes.in_run stood run)
  refine ⟨st, run, fun keeps => leaves ⟨st, run, keeps⟩, firstHop_set6.mpr ?_⟩
  rw [stood.with_.holds.ip, at_.hostConfig_eq, at_.routes4Eq, at_.routes6Eq] at first ⊢
  exact at_.inv.routed.any_source6 at_.clean6 first

end StackAccept
