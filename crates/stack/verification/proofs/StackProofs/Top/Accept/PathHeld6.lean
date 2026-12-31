import StackProofs.Top.Accept.PathLeaves
import StackProofs.Top.Accept.LinkOctets
import StackProofs.Top.Accept.RecordGoes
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

open StackGlue.Poll StackAcceptJoin LinkLayerTop
open LinkLayerState (bytes16)

variable {p : PublicProfile} {o : Offsets} {s : Settings} {n : Nat} {state : p.State} {m : PublicModel p}
  {g : Program} {r : Records} {t : U64} {source destination : U128}

private theorem path_held6_read (stood : Stood o s n state m g r) (rest : AtRest state t.val) (small : t.val < U64.max)
    (waits : PathWaits6 state.ifaceState.stack t source destination)
    (out : StaysOut state.ifaceState.stack (.V6 source destination)) (tos : Nat) :
    let path : PathKey := ⟨true, natBytes 16 source.val, natBytes 16 destination.val, tos⟩
    NotHeld s r path.source ∨ (¬ StaysHere s r t.val path.destination ∧ ¬ ∃ hop, GoesTo s r t.val path hop) ∨
      ∃ hop : U128, GoesTo s r t.val path (bytes16 hop) ∧ state.ifaceState.stack.link.medium = .Ethernet ∧
        StillAsks6 state.ifaceState.stack.link hop state.ifaceState.stack.last_now ∧
        ¬ NoneAssigned6 state.ifaceState.stack.link := by
  have ⟨reached, holds, records⟩ := And.intro stood.with_.reached (And.intro stood.with_.holds stood.with_.records)
  obtain ⟨view, reads⟩ := IpReads.exists StackDriven.ipMem_laws state.ifaceState.stack.ip
  obtain ⟨st, run, routed, recorded⟩ := reached.record_hop6 reads
  obtain ⟨own, hops⟩ := recorded source
  have given (held : view.holds6 source = true) := own.trans held
  have now_ {P : IpEvolvedState → Prop} (here : P st) : IpNow s r P :=
    ⟨st, records.ipLog ▸ holds.control run, here⟩
  rw [← holds.ip] at own hops
  cases held : view.holds6 source with
  | false => exact .inl (now_ (by simpa [natBytes, held] using own))
  | true =>
    have leaves := stood.apart_leaves rest small out reads (by simp [IpAdmissionView.takesLocal, AddressOctets.u128_from_to, held])
    rw [ipAddrOf_v6] at leaves
    have hop := hops t destination tos
    cases next : view.nextHop6 t destination with
    | none => exact .inr (.inl ⟨leaves, stood.no_hop (now_ (by simpa only [next] using hop))⟩)
    | some address =>
      rw [next] at hop
      obtain ⟨ethernet, asks⟩ := (waits view address reads held next).2.resolve_right (stood.link.over ▸ nofun)
      obtain ⟨_, own, _, is⟩ := (stood.assigned (reached.lower.medium.symm.trans ethernet)).of_own6 reached routed (given held)
      exact .inr (.inr ⟨address, sixteen_octets address ▸ goes6_of_records reached records holds reads source tos next leaves,
        ethernet, asks, fun none_ => none_ _ own ⟨is, own_unicast_of_reached reached (reached.lower.medium.symm.trans ethernet)
          stood.link.noAnycast _ own (by simp [is])⟩⟩)

/-- On bare IP, a waiting IPv6 path lacks its source or its next hop. -/
theorem path_held6_bare (stood : Stood o s n state m g r) (rest : AtRest state t.val) (small : t.val < U64.max)
    (bare : s.medium = .Ip) (waits : PathWaits6 state.ifaceState.stack t source destination)
    (out : StaysOut state.ifaceState.stack (.V6 source destination)) (tos : Nat) :
    let path : PathKey := ⟨true, natBytes 16 source.val, natBytes 16 destination.val, tos⟩
    NotHeld s r path.source ∨ (¬ StaysHere s r t.val path.destination ∧ ¬ ∃ hop, GoesTo s r t.val path hop) := by
  rcases path_held6_read stood rest small waits out tos with source | noHop | ⟨_, _, ethernet, _⟩
  · exact .inl source
  · exact .inr noHop
  · cases (stood.medium.trans bare).symm.trans ethernet

theorem path_held6 (stood : Stood o s n state m g r) (rest : AtRest state t.val) (small : t.val < U64.max)
    (waits : PathWaits6 state.ifaceState.stack t source destination)
    (out : StaysOut state.ifaceState.stack (.V6 source destination)) (tos : Nat) :
    Held s r False t.val ⟨true, natBytes 16 source.val, natBytes 16 destination.val, tos⟩ := by
  rcases path_held6_read stood rest small waits out tos with source | noHop | ⟨hop, goes, ethernet, asks, assigned⟩
  · exact .source source
  · exact .noHop noHop.1 noHop.2
  · exact .waits ⟨bytes16 hop, goes, (still_asked6 stood (stood.lower rest) small ethernet asks).resolve_left assigned⟩

#print axioms path_held6

end StackAccept
