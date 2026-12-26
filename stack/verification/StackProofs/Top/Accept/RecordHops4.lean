import IpLayer.Top.Join.V6UpFromBelow
import IpLayer.Top.Runs.OneRoute4
import StackProofs.Acceptance.LinkFailure
import StackProofs.Lemmas.LinkedRecords
import StackProofs.Top.Accept.CrossedLowerLeftOut
import StackProofs.Top.Accept.FinalStands
import StackProofs.Top.Accept.ReadsStored
import StackProofs.Top.Control.AnsweredLog
import StackProofs.Top.Control.PublicRecord

/-! # Every run of IP's record gives an IPv4 path the same next hops

No packet that IP sent leaves a route on its record (`PublicReached.leaves_no_route`), and Link hands IP no failed
transmission (`no_failure_told`). So two runs of the record keep the same IPv4 Redirect (`IpLayerTop.same_hops4`), and a
path with no next hop in one run has none in any (`Stood.no_hop4`). -/

open Aeneas.Std fictionet_layer_ip
open FictionetSpec.Ip FictionetSpec.Ip.Host IpLayerTop

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll StackAcceptJoin

variable {p : PublicProfile} {o : Offsets} {s : Settings} {n : Nat} {state : p.State} {m : PublicModel p}
  {g : Program} {r : Records} {e : IpNativeRoutedEv}

/-- At a state that public calls reach, no packet on IP's record leaves a route. -/
theorem _root_.StackGlue.Poll.PublicReached.leaves_no_route (reached : PublicReached p state m) (logged : e ∈ m.ipLog) :
    e.leavesRoute = false := by
  obtain ⟨_, _, _, _, _, _, at_⟩ := reached.ipRel.1
  obtain ⟨_, _, is⟩ := List.append_of_mem logged
  obtain ⟨_, _, -, -, -, -, -, -, -, quiet⟩ := (at_.control reached.covered).split is
  exact quiet

/-- No event of IP's record tells of a failed transmission. -/
theorem no_failure_told (lower : LowerKept s r) (logged : e ∈ r.ipLog) (f : StackBoundary.LinkFailure) :
    .input (.failure f) ∉ ipNativeRoutedBelow s.ip e := by
  intro told
  have took : .input (.failure f) ∈ r.ipLog.flatMap (ipRules s).below := List.mem_flatMap.mpr ⟨e, logged, told⟩
  rw [lower.upper.below] at took
  obtain ⟨(_ | _ | _) | _ | _ | _, came_, _, is⟩ := mem_tookBelow_input [] _ took <;> cases is
  have up := StackJoinParts.handed_up_of_came lower.linked (List.mem_filterMap.mpr ⟨_, came_, rfl⟩)
  obtain ⟨_, made, reads⟩ := forall₂_left_mem lower.lower.up (List.mem_filterMap.mpr ⟨_, up, rfl⟩)
  obtain ⟨_, inside, tells⟩ := List.mem_flatMap.mp made
  cases reads
  exact link_hands_no_failure lower.lower.allowed inside _ tells

/-- **An IPv4 path with no next hop in one run of IP's record has none.** -/
theorem Stood.no_hop4 (stood : Stood o s n state m g r) {now : Nat} {path : PathKey} (v4 : path.ipv6 = false)
    (none_ : IpNow s r fun st => ¬ ∃ hop,
      OrderedFirstHopWithStatic (st.hostConfig s.ip) st.routes4 st.routes6 st.q.paths now path hop) :
    ¬ ∃ hop, GoesTo s r now path hop := by
  obtain ⟨_, run, none_⟩ := none_
  rintro ⟨hop, _, run', first⟩
  have ⟨reached, records⟩ := And.intro stood.with_.reached stood.with_.records
  exact none_ ⟨hop, same_hops4 (controlRun_runs run') (controlRun_runs run)
    (fun _ logged => reached.leaves_no_route (records.ipLog ▸ logged))
    (fun _ => no_failure_told (.of_left_out reached stood.with_.holds stood.starts records)) v4 first⟩

#print axioms Stood.no_hop4

end StackAccept
