import StackProofs.Top.Glue.PollNativeUnifiedCapNotices
import StackProofs.Top.Glue.PollEntryIpNativeArrivalNotices
import StackProofs.Top.Glue.IpSameReading
import IpLayer.Top.UnreachableRedirect4

/-! Link failure and unreachable receipts on the unified native relation. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerTop IpLayerHost IpLayerDropTo
open FictionetSpec.Ip FictionetSpec.Ip.Host
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

theorem ipNativeUnifiedRel_notice_failure_quiet
    {c₀ e4₀ g4 g6 six₀ ctor l₀ s l h}
    (now : U64) (f : fictionet_interface_packets.LinkFailure)
    (rel : IpQuietFrom (IpNativeUnifiedRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor) l₀ s l h) :
    IpNativeUnifiedArrivesQuiet c₀ e4₀ g4 g6 six₀ ctor l₀ s l h now (.Packet (.Failure f)) := by
  obtain ⟨⟨c, e4, e6, r4, r6, st, atSt⟩, htail⟩ := rel
  let f' : StackBoundary.LinkFailure :=
    { ipv6 := match f.destination with | .V6 _ => true | .V4 _ => false
      source := RfcFormIpReading.ipAddrOf f.source
      destination := RfcFormIpReading.ipAddrOf f.destination
      tos := f.tos.val, nextHop := RfcFormIpReading.ipAddrOf f.next_hop }
  let ev : IpNativeRoutedEv := .evolved (.normal (.linkFailure f'))
  have step : IpNativeRoutedStep c₀ st ev st :=
    ⟨(IpEvolvedStep.normal id st.q (by simp [Whole.Ev.Reconfig]) ⟨st.q.paths, Or.inl rfl, rfl⟩), IpEvolvedEv.noEnd4 rfl⟩
  have runs := atSt.runs.snoc step
  have runsInit : IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ (l ++ [ev]) st :=
    runs_start_imp (fun _ hi => ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1,
      hi.2.2.2.2.2.1, trivial⟩) runs
  have actual : (ipTakes R MB).arrive s now (.Packet (.Failure f)) = ok (.Done, s) := by
    dsimp only [ipTakes]
    unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive
    rw [call_time_eq, bind_ok]
  exact atSt.notice_arrives_quiet (ev := ev) htail (ipEvQuiet_of_normal _) rfl actual { atSt with
    runs
    kept := kept_native_routed_append runsInit atSt.kept
      (by cases f.destination <;> rfl) rfl .nil .nil
    control := atSt.control.step step
    left := atSt.left.append (by simp)
    noRedirect := atSt.noRedirect_after
    hops := atSt.hops_step step
    errors := atSt.errors_after
    now_eq := by rw [IpLayerTop.latest_append, latest_singleton_none _ _ rfl, Nat.max_zero, atSt.now_eq] }

theorem ipNativeUnifiedRel_notice_failure
    {c₀ e4₀ g4 g6 six₀ ctor s l h}
    (now : U64) (f : fictionet_interface_packets.LinkFailure)
    (rel : IpNativeUnifiedRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor s l h) :
    IpNativeUnifiedArrives c₀ e4₀ g4 g6 six₀ ctor s l h now (.Packet (.Failure f)) :=
  (ipNativeUnifiedRel_notice_failure_quiet (l₀ := l) now f ⟨rel, .refl⟩).imp (·.1)

theorem ipNativeUnifiedRel_notice_unreachable_quiet
    {c₀ e4₀ g4 g6 six₀ ctor l₀ s l h}
    (now : U64) (u : fictionet_interface_packets.AddressUnreachable (Slice U8))
    (rel : IpQuietFrom (IpNativeUnifiedRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor) l₀ s l h) :
    IpNativeUnifiedArrivesQuiet c₀ e4₀ g4 g6 six₀ ctor l₀ s l h now (.Unreachable u) := by
  obtain ⟨⟨c, e4, e6, r4, r6, st, atSt⟩, htail⟩ := rel
  obtain ⟨s', actual, host, left⟩ := atSt.inv.toRoutedInv.arrive_unreachable now u
  have redir := kept_of (arrive_unreachable_redirect4 StackDriven.ipMem_laws actual)
  dsimp only [ipHostView, tablesView] at redir
  let ev : IpNativeRoutedEv := .evolved (.normal (.linkUnreachable (RfcFormIpReading.ipAddrOf u.next_hop)))
  have step : IpNativeRoutedStep c₀ st ev { st with q := hopLost u.next_hop st.q } :=
    ⟨.normal id _ (by simp [Whole.Ev.Reconfig]) (step_hopLost _ st.q u.next_hop), IpEvolvedEv.noEnd4 rfl⟩
  have runs := atSt.runs.snoc step
  have runsInit : IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ (l ++ [ev]) { st with q := hopLost u.next_hop st.q } :=
    runs_start_imp (fun _ hi => ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1,
      hi.2.2.2.2.2.1, trivial⟩) runs
  exact atSt.notice_arrives_quiet (ev := ev) htail (ipEvQuiet_of_normal _) rfl actual (st' := { st with q := hopLost u.next_hop st.q }) { atSt with
    places := atSt.places.kept (congrArg tableLimits host :)
    runs, inv := IpNativeRoutedInv.toUnified left
    noStale4 := by rw [redir]; exact atSt.noStale4.imp_right (·.past _)
    clean6 := atSt.clean6.of_subset_routes fun _ left => .inl (List.mem_filter.mp left).1
    lt1280NoV6 := by rw [host]; exact atSt.lt1280NoV6
    kept := kept_native_routed_append runsInit atSt.kept rfl rfl .nil .nil
    control := atSt.control.step step
    left := atSt.left.append (by simp)
    noRedirect := atSt.noRedirect_after fun none_ => by rw [redir, none_]; rfl
    hops := atSt.hops_step step
    errors := atSt.errors_after (by rw [host])
    now_eq := by
      rw [host, IpLayerTop.latest_append, latest_singleton_none _ _ rfl, Nat.max_zero]
      exact atSt.now_eq
    aged := by rw [host]; exact atSt.aged }

theorem ipNativeUnifiedRel_notice_unreachable
    {c₀ e4₀ g4 g6 six₀ ctor s l h}
    (now : U64) (u : fictionet_interface_packets.AddressUnreachable (Slice U8))
    (rel : IpNativeUnifiedRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor s l h) :
    IpNativeUnifiedArrives c₀ e4₀ g4 g6 six₀ ctor s l h now (.Unreachable u) :=
  (ipNativeUnifiedRel_notice_unreachable_quiet (l₀ := l) now u ⟨rel, .refl⟩).imp (·.1)

#print axioms ipNativeUnifiedRel_notice_failure_quiet
#print axioms ipNativeUnifiedRel_notice_failure
#print axioms ipNativeUnifiedRel_notice_unreachable_quiet
#print axioms ipNativeUnifiedRel_notice_unreachable

end StackGlue.Poll
