import StackProofs.Top.Accept.LinkOctets
import StackProofs.Top.Accept.RecordHop
import StackProofs.Top.Accept.RecordHops4
import StackProofs.Top.Accept.StillAsked6
import StackProofs.Top.Glue.PathWaits6

/-! # Why an IPv6 path is held, by the records

In a stack at rest a path that waits (`PathWaits6`) has a source the host does not hold, or no next hop, or its next
hop has no link address yet. -/

open Aeneas.Std fictionet_layer_ip
open FictionetSpec.Ip FictionetSpec.Ip.Host IpLayerTop

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll StackAcceptJoin

variable {p : PublicProfile} {o : Offsets} {s : Settings} {n : Nat} {state : p.State} {m : PublicModel p}
  {g : Program} {r : Records} {t : U64} {source destination : U128}

theorem path_held6 (stood : Stood o s n state m g r) (rest : AtRest state t.val) (small : t.val < U64.max)
    (waits : PathWaits6 state.ifaceState.stack t source destination) (tos : Nat) :
    Held s r False t.val ⟨true, natBytes 16 source.val, natBytes 16 destination.val, tos⟩ := by
  have ⟨reached, holds, records⟩ := And.intro stood.with_.reached (And.intro stood.with_.holds stood.with_.records)
  obtain ⟨view, reads⟩ := IpReads.exists StackDriven.ipMem_laws state.ifaceState.stack.ip
  obtain ⟨st, run, routed, recorded⟩ := reached.record_hop6 reads
  obtain ⟨own, hops⟩ := recorded source
  have given := own.trans
  have now_ {P : IpEvolvedState → Prop} (here : P st) : IpNow s r P := by
    unfold IpNow ipStart
    rw [holds.ip, records.ipLog]
    exact ⟨st, run.any_start, here⟩
  rw [← holds.ip] at own hops
  cases held : view.holds6 source with
  | false => exact .source (now_ (by simpa [natBytes, held] using own))
  | true =>
    have hop := hops t destination tos
    cases next : view.nextHop6 t destination with
    | none => exact .noHop (stood.no_hop (now_ (by simpa only [next] using hop)))
    | some address =>
      rw [next] at hop
      refine .waits ⟨natBytes 16 address.val, now_ hop, ?_⟩
      obtain ⟨ethernet, asks⟩ := (waits view address reads held next).resolve_right stood.link.over
      rw [sixteen_octets]
      obtain ⟨_, own, _, is⟩ := (stood.assigned (reached.lower.medium.symm.trans ethernet)).of_own6 reached routed (given held)
      exact (still_asked6 stood rest small ethernet asks).resolve_left fun none_ => none_ _ own is

#print axioms path_held6

end StackAccept
