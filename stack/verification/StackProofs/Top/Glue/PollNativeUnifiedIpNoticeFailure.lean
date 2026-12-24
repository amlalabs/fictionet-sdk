import StackProofs.Top.Glue.PollNativeUnifiedCapNotices
import StackProofs.Top.Glue.PollEntryIpNativeArrivalNotices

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
  let mem := ipMem R MB
  have old := atSt.inv.shadowRouted
  obtain ⟨icmp, drop⟩ := drop_to_spec mem old.memLaws s.host.icmp st.q.owed u.next_hop old.owed old.icmpCountHalf
  let failed : U64 :=
    match (generalizing := false) u.next_hop with
    | .V4 _ => s.failed_v6
    | .V6 _ => u.resolution
  let s₁ : StackDriven.IpState R MB :=
    { s with host := { s.host with icmp }, failed_v6 := failed }
  have unreachable : Ip.unreachable mem s u.next_hop u.resolution = ok s₁ := by
    unfold Ip.unreachable
    rw [drop.run, bind_ok]
    cases hop : u.next_hop <;> simp [s₁, failed, hop, bind_ok]
  let q₁ : Whole.State := { st.q with owed := st.q.owed.filter (Keep u.next_hop) }
  have shadow : IpNativeRoutedInv c e4 e6 r4 r6 st.groups4 st.groups6 (withShadowSix s₁ e6)
      (withShadowQSix q₁ s.host.six e6) := {
    old with
    pmax := old.pmax.frame rfl rfl rfl
    routeCache := ⟨old.routeCache.last4_empty, old.routeCache.last6_valid⟩
    owed := drop.owes
    icmpCountHalf := by
      show icmp.count.val + icmp.count.val ≤ _
      rw [drop.count_eq]
      exact old.icmpCountHalf
    icmpSizeMtu := by
      show c.mtu.val ≤ icmp.size.val
      rw [drop.size_eq]
      exact old.icmpSizeMtu
    icmpSizeMax := by
      show icmp.size.val ≤ 65535
      rw [drop.size_eq]
      exact old.icmpSizeMax
    owedWire := fun f member => old.owedWire f (List.mem_filter.mp member).1
    ringFrozen := by
      show st.q.ring = icmp.count.val
      rw [drop.count_eq]
      exact old.ringFrozen }
  have inv : IpNativeUnifiedInv c e4 e6 r4 r6 st.groups4 st.groups6 s₁ q₁ :=
    atSt.inv.of_shadowStep (s' := s₁) (qSh' := withShadowQSix q₁ s.host.six e6) rfl rfl rfl shadow
  obtain ⟨s', lower, host, inv'⟩ := inv.lower_progress
  let ev : IpNativeRoutedEv := .evolved (.normal (.linkUnreachable (RfcFormIpReading.ipAddrOf u.next_hop)))
  have filtered : st.q.owed.filter (Keep u.next_hop) =
      st.q.owed.filter (fun f => decide (f.nextHop ≠ RfcFormIpReading.ipAddrOf u.next_hop)) := by
    rw [ipAddrOf_eq]
    rfl
  have step : IpNativeRoutedStep c₀ st ev { st with q := q₁ } := by
    refine ⟨(IpEvolvedStep.normal id q₁ (by simp [Whole.Ev.Reconfig]) ?_), IpEvolvedEv.noEnd4 rfl⟩
    exact congrArg (fun owed => ({ st.q with owed } : Whole.State)) filtered
  have runs := atSt.runs.snoc step
  have runsInit : IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ (l ++ [ev]) { st with q := q₁ } :=
    runs_start_imp (fun _ hi => ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1,
      hi.2.2.2.2.2.1, trivial⟩) runs
  have actual : (ipTakes R MB).arrive s now (.Unreachable u) = ok (.Done, s') := by
    dsimp only [ipTakes]
    unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive
    rw [call_time_eq, bind_ok]
    change (do let sa ← Ip.unreachable mem s u.next_hop u.resolution
               let sb ← Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.lower_progress mem sa
               ok (fictionet_core.layer.Arrival.Done, sb)) = _
    rw [unreachable, bind_tc_ok, lower, bind_tc_ok]
  exact atSt.notice_arrives_quiet (ev := ev) htail (ipEvQuiet_of_normal _) rfl actual (st' := { st with q := q₁ }) { atSt with
    places := atSt.places.kept (by rw [host]; rfl)
    runs, inv := inv'
    noStale4 := by rw [host]; exact atSt.noStale4
    lt1280NoV6 := by rw [host]; exact atSt.lt1280NoV6
    kept := kept_native_routed_append runsInit atSt.kept rfl rfl .nil .nil
    control := atSt.control.step step
    left := atSt.left.append (by simp)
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
