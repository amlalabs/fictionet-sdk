import StackProofs.Top.Accept.PathLeaves
import StackProofs.Top.Accept.PutOffByRecords
import StackProofs.Top.Accept.RecordGoes
import StackProofs.Top.Accept.RecordHops4
import StackProofs.Top.Glue.PathWaits4

/-! # Why an IPv4 path is held, by the records

In a stack at rest a path that waits (`PathWaits4`) has a source the host does not hold, or no next hop, or its next
hop has no link address yet. -/

open Aeneas.Std fictionet_layer_ip
open FictionetSpec.Ip FictionetSpec.Ip.Host IpLayerTop LinkLayerState LinkLayerTop

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll StackAcceptJoin

variable {p : PublicProfile} {o : Offsets} {s : Settings} {n : Nat} {state : p.State} {m : PublicModel p}
  {g : Program} {r : Records} {t : U64} {source destination : U32} {tos : U8}

/-- IP's next hop for a path from an address the host holds is where its record sends the path. -/
theorem Stood.goes4 (stood : Stood o s n state m g r) {view : IpHostView}
    (reads : IpReads (StackEffect.Tx.ipMem p.ip) state.ifaceState.stack.ip view) (held : view.holds4 source = true)
    {hop : U32} (goes : view.nextHop4 t source destination tos = some hop)
        (leaves : ¬ StaysHere s r t.val (natBytes 4 destination.val)) :
    GoesTo s r t.val ⟨false, natBytes 4 source.val, natBytes 4 destination.val, tos.val⟩ (bytes4 hop) :=
  four_octets hop ▸ goes4_of_records stood.with_.reached stood.with_.records stood.with_.holds reads held goes leaves

private theorem path_held4_read (stood : Stood o s n state m g r) (rest : AtRest state t.val) (small : t.val < U64.max)
    (waits : PathWaits4 state.ifaceState.stack t source destination tos)
    (out : StaysOut state.ifaceState.stack (.V4 source destination)) :
    let path : PathKey := ⟨false, natBytes 4 source.val, natBytes 4 destination.val, tos.val⟩
    NotHeld s r path.source ∨ (¬ StaysHere s r t.val path.destination ∧ ¬ ∃ hop, GoesTo s r t.val path hop) ∨
      ∃ hop : U32, GoesTo s r t.val path (bytes4 hop) ∧
        StillAsks state.ifaceState.stack.link hop t := by
  have ⟨holds, records⟩ := And.intro stood.with_.holds stood.with_.records
  obtain ⟨view, reads⟩ := IpReads.exists StackDriven.ipMem_laws state.ifaceState.stack.ip
  obtain ⟨st, run, recorded⟩ := stood.with_.reached.record_hop4 reads
  obtain ⟨local_, hops⟩ := recorded source
  have now_ {P : IpEvolvedState → Prop} (here : P st) : IpNow s r P := records.ip_now holds run here
  rw [← holds.ip] at local_ hops
  cases held : view.holds4 source with
  | false => exact .inl (now_ (by simpa [natBytes, held] using local_))
  | true =>
    have leaves := stood.apart_leaves rest small out reads (by simp [IpAdmissionView.takesLocal, held])
    rw [ipAddrOf_v4] at leaves
    have hop := hops held t destination tos
    cases next : view.nextHop4 t source destination tos with
    | none => exact .inr (.inl ⟨leaves, stood.no_hop (now_ (by simp [hop, next]))⟩)
    | some address =>
      exact .inr (.inr ⟨address, stood.goes4 reads held next leaves,
        (waits view address reads held next).resolve_right (stood.link.over ▸ nofun)⟩)

theorem path_held4_cases (stood : Stood o s n state m g r) (rest : AtRest state t.val) (small : t.val < U64.max)
    (waits : PathWaits4 state.ifaceState.stack t source destination tos)
    (out : StaysOut state.ifaceState.stack (.V4 source destination)) :
    let path : PathKey := ⟨false, natBytes 4 source.val, natBytes 4 destination.val, tos.val⟩
    NotHeld s r path.source ∨ (¬ StaysHere s r t.val path.destination ∧ ¬ ∃ hop, GoesTo s r t.val path hop) ∨
      ∃ hop : U32, GoesTo s r t.val path (bytes4 hop) ∧
        (LinkWaits s r (bytes4 hop) ∨ NoRequestYet s r t.val (bytes4 hop)) := by
  rcases path_held4_read stood rest small waits out with source | noHop | ⟨hop, goes, asks⟩
  · exact .inl source
  · exact .inr (.inl noHop)
  · exact .inr (.inr ⟨hop, goes, still_asked stood (stood.lower rest) asks⟩)

/-- On bare IP, a waiting IPv4 path lacks its source or its next hop. -/
theorem path_held4_bare (stood : Stood o s n state m g r) (rest : AtRest state t.val) (small : t.val < U64.max)
    (bare : s.medium = .Ip) (waits : PathWaits4 state.ifaceState.stack t source destination tos)
    (out : StaysOut state.ifaceState.stack (.V4 source destination)) :
    let path : PathKey := ⟨false, natBytes 4 source.val, natBytes 4 destination.val, tos.val⟩
    NotHeld s r path.source ∨ (¬ StaysHere s r t.val path.destination ∧ ¬ ∃ hop, GoesTo s r t.val path hop) := by
  rcases path_held4_read stood rest small waits out with source | noHop | ⟨_, _, asks⟩
  · exact .inl source
  · exact .inr noHop
  · exact ((stood.with_.reached.lower.bare_link (stood.medium.trans bare)).quiet.not_waits
      (still_asked_waits stood (stood.lower rest) asks)).elim

theorem path_held4 (stood : Stood o s n state m g r) (rest : AtRest state t.val) (small : t.val < U64.max)
    (waits : PathWaits4 state.ifaceState.stack t source destination tos)
    (out : StaysOut state.ifaceState.stack (.V4 source destination)) :
    Held s r False t.val ⟨false, natBytes 4 source.val, natBytes 4 destination.val, tos.val⟩ := by
  rcases path_held4_cases stood rest small waits out with source | noHop | ⟨hop, goes, held⟩
  · exact .source source
  · exact .noHop noHop.1 noHop.2
  · exact .waits ⟨bytes4 hop, goes, held⟩

#print axioms path_held4

end StackAccept
