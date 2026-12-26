import StackProofs.Top.Accept.PathHeld4
import StackProofs.Top.Glue.PathWaits6

/-! # A waiting IPv6 path on bare IP lacks a source or a route -/

open Aeneas.Std fictionet_layer_ip
open FictionetSpec.Ip FictionetSpec.Ip.Host IpLayerTop

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

/-- Once the stack is at rest on bare IP, Link cannot be the cause of a waiting path. -/
theorem path_held6_bare {p : PublicProfile} {o : Offsets} {s : Settings} {n : Nat}
    {state : p.State} {m : PublicModel p} {g : Program} {r : Records}
    {t : U64} {source destination : U128} (stood : Stood o s n state m g r)
    (rest : AtRest state t.val) (bare : s.medium = .Ip)
    (waits : PathWaits6 state.ifaceState.stack t source destination) (tos : Nat) :
    let path : PathKey := ⟨true, natBytes 16 source.val, natBytes 16 destination.val, tos⟩
    NotHeld s r path.source ∨ ¬ ∃ hop, GoesTo s r t.val path hop := by
  have ⟨holds, records⟩ := And.intro stood.with_.holds stood.with_.records
  obtain ⟨view, reads⟩ := IpReads.exists StackDriven.ipMem_laws state.ifaceState.stack.ip
  obtain ⟨st, run, recorded⟩ := stood.with_.reached.record_hop6 reads
  obtain ⟨local_, hops⟩ := recorded source
  have now_ {P : IpEvolvedState → Prop} (here : P st) : IpNow s r P := by
    unfold IpNow ipStart
    rw [holds.ip, records.ipLog]
    exact ⟨st, run.any_start, here⟩
  rw [← holds.ip] at local_ hops
  cases held : view.holds6 source with
  | false => exact .inl (now_ (by simpa [natBytes, held] using local_))
  | true =>
    have hop := hops t destination tos
    cases next : view.nextHop6 t destination with
    | none => exact .inr (stood.no_hop (now_ (by simpa only [next] using hop)))
    | some address =>
      rcases waits rest.clock view address reads held next with ethernet | put
      · cases (stood.medium.trans bare).symm.trans ethernet.1
      · exact (stood.link.over put).elim

#print axioms path_held6_bare

end StackAccept
