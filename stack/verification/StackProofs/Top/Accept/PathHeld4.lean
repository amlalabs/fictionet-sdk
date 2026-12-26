import StackProofs.Top.Accept.PutOffByRecords
import StackProofs.Top.Accept.RecordHop
import StackProofs.Top.Glue.PathWaits4

/-! # Why an IPv4 path is held, by the records

In a stack at rest a path that waits (`PathWaits4`) has a source the host does not hold, or no next hop in the run of
IP's record that IP itself made, or its next hop has no link address yet. -/

open Aeneas.Std fictionet_layer_ip
open FictionetSpec.Ip FictionetSpec.Ip.Host IpLayerTop

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {o : Offsets} {s : Settings} {n : Nat} {state : p.State} {m : PublicModel p}
  {g : Program} {r : Records} {t : U64} {source destination : U32} {tos : U8}

theorem path_held4 (stood : Stood o s n state m g r) (rest : AtRest state t.val)
    (over : state.ifaceState.stack.lookups ≠ .PutOff)
    (away : destination.val / 2 ^ 24 ≠ 0 ∧ destination.val / 2 ^ 24 ≠ 127)
    (waits : PathWaits4 state.ifaceState.stack t source destination tos) :
    let path : PathKey := ⟨false, natBytes 4 source.val, natBytes 4 destination.val, tos.val⟩
    NotHeld s r path.source ∨
      IpNow s r (fun st => ¬ ∃ hop, OrderedFirstHopWithStatic (st.hostConfig s.ip) st.routes4 st.routes6 st.q.paths
        t.val path hop) ∨
      WaitsForHop s r t.val path := by
  have ⟨holds, records⟩ := And.intro stood.with_.holds stood.with_.records
  obtain ⟨view, reads⟩ := IpReads.exists StackDriven.ipMem_laws state.ifaceState.stack.ip
  obtain ⟨st, run, recorded⟩ := stood.with_.reached.record_hop4 reads
  obtain ⟨local_, hops⟩ := recorded source
  have now_ {P : IpEvolvedState → Prop} (here : P st) : IpNow s r P := by
    unfold IpNow ipStart
    rw [holds.ip, records.ipLog]
    exact ⟨st, run.any_start, here⟩
  rw [← holds.ip] at local_ hops
  cases held : view.holds4 source with
  | false => exact .inl (now_ (by simpa [natBytes, held] using local_))
  | true =>
    have hop := hops held t destination tos
    cases next : view.nextHop4 t source destination tos with
    | none => exact .inr (.inl (now_ (by simp [hop, next])))
    | some address =>
      refine .inr (.inr ⟨natBytes 4 address.val, now_ ((hop _).mpr ⟨address, next, rfl⟩), ?_⟩)
      rw [four_octets]
      exact still_asked stood rest ((waits view address reads held away next).resolve_right over)

#print axioms path_held4

end StackAccept
