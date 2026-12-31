import StackProofs.Top.Glue.PollNativeUnifiedCapNotices
import StackProofs.Top.Glue.PollEntryIpNativeArrivalApply6
import StackProofs.Top.Glue.IpSameReading
import IpLayer.Top.Routed.SilentRouter
import StackProofs.Top.Glue.PollNativeFragment6

/-! Link failure and unreachable receipts on the unified native relation. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open _root_.Ip.Calls (IpMemory)
open IpLayerWire IpLayerQueue IpLayerTop IpLayerHost IpLayerDropTo
open FictionetSpec.Ip FictionetSpec.Ip.Host
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {apart : Prop}

variable {im : IpMemory}

theorem ipNativeUnifiedRel_notice_failure_quiet
    {c₀ e4₀ g4 g6 six₀ ctor l₀ s l h}
    (now : U64) (f : fictionet_interface_packets.LinkFailure)
    (rel : IpQuietFrom apart (IpNativeUnifiedRel (im := im) c₀ e4₀ g4 g6 six₀ ctor) l₀ s l h) :
    IpNativeUnifiedArrivesQuiet apart c₀ e4₀ g4 g6 six₀ ctor l₀ s l h now (.Packet (.Failure f)) := by
  obtain ⟨⟨c, e4, e6, r4, r6, st, atSt⟩, htail⟩ := rel
  let f' : StackBoundary.LinkFailure :=
    { ipv6 := match f.destination with | .V6 _ => true | .V4 _ => false
      source := RfcFormIpReading.ipAddrOf f.source
      destination := RfcFormIpReading.ipAddrOf f.destination
      tos := f.tos.val, nextHop := RfcFormIpReading.ipAddrOf f.next_hop }
  let ev : IpNativeRoutedEv := .evolved (.normal (.linkFailure f'))
  have step : IpNativeRoutedStep c₀ st ev st :=
    ⟨(IpEvolvedStep.normal id st.q (by simp [Whole.Ev.Reconfig]) ⟨st.q.paths, Or.inl rfl, rfl⟩), IpEvolvedEv.noEnd4 rfl⟩
  have runs := atSt.runs.snoc step (i' := IpLayerId4.hostIds s.host) (.still rfl)
  have actual : (ipTakes im).arrive s now (.Packet (.Failure f)) = ok (.Done, s) := by
    dsimp only [ipTakes]
    unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive
    rw [call_time_eq, bind_ok]
  exact atSt.notice_arrives_quiet (ev := ev) htail (ipEvQuiet_of_normal _) rfl actual { atSt with
    runs
    kept := kept_native_routed_append runs atSt.kept
      (by cases f.destination <;> rfl) rfl .nil .nil
    control := atSt.control.step step
    passed := atSt.passed.append (by simp [answer])
    redirects := atSt.redirects_after
    hops := atSt.hops_step step
    errors := atSt.errors_after
    now_eq := by rw [IpLayerTop.latest_append, latest_singleton_none _ _ rfl, Nat.max_zero, atSt.now_eq] }

theorem ipNativeUnifiedRel_notice_failure
    {c₀ e4₀ g4 g6 six₀ ctor s l h}
    (now : U64) (f : fictionet_interface_packets.LinkFailure)
    (rel : IpNativeUnifiedRel (im := im) c₀ e4₀ g4 g6 six₀ ctor s l h) :
    IpNativeUnifiedArrives c₀ e4₀ g4 g6 six₀ ctor s l h now (.Packet (.Failure f)) :=
  (ipNativeUnifiedRel_notice_failure_quiet (apart := True) (l₀ := l) now f ⟨rel, .refl⟩).imp (·.1)

theorem ipNativeUnifiedRel_notice_unreachable_quiet
    {c₀ e4₀ g4 g6 six₀ ctor l₀ s l h}
    (now : U64) (u : fictionet_interface_packets.AddressUnreachable (Slice U8))
    (rel : IpQuietFrom apart (IpNativeUnifiedRel (im := im) c₀ e4₀ g4 g6 six₀ ctor) l₀ s l h) :
    IpNativeUnifiedArrivesQuiet apart c₀ e4₀ g4 g6 six₀ ctor l₀ s l h now (.Unreachable u) := by
  obtain ⟨⟨c, e4, e6, r4, r6, st, atSt⟩, htail⟩ := rel
  obtain ⟨four, six⟩ := Prod.mk.inj atSt.tables
  obtain ⟨s', es, q, actual, run, idle, here, table, times⟩ := atSt.routedAt.arrive_unreachable StackDriven.ipMem_laws
    ⟨_, rfl, by simpa [liveRoutes4] using four.symm⟩ ⟨_, rfl, by simpa [liveRoutes6] using six.symm⟩ now u
  replace actual : (ipTakes im).arrive s now (.Unreachable u) = ok (.Done, s') := actual
  have fitted := SameFitted.of (IpLayerTop.arrive_reads StackDriven.ipMem_laws actual)
  have redirect := kept_of (arrive_unreachable_redirect4 StackDriven.ipMem_laws actual)
  dsimp only [ipHostView, tablesView] at redirect
  let lost : IpNativeRoutedEv :=
    .evolved (.normal (.linkUnreachable (RfcFormIpReading.ipAddrOf u.next_hop) (u.reason matches .NoAnswer)))
  obtain ⟨quiet, ids, still, outside, unjudged_, noError, below, above, up, down⟩ : (∀ ev ∈ es ++ [lost], IpEvQuiet apart ev) ∧
      (∀ ev ∈ es ++ [lost], ∀ a b, RoutedIds c₀ a (IpLayerId4.hostIds s.host) ev b (IpLayerId4.hostIds s.host)) ∧
      (es ++ [lost]).any (·.touchesHops4) = false ∧ (es ++ [lost]).any StackAccept.insideOnly = false ∧ (es ++ [lost]).all unjudged
          = true ∧ errorTimes4 (es ++ [lost]) = [] ∧
      (es ++ [lost]).flatMap (ipNativeRoutedBelow c₀) =
        tookBelow RfcFormIpReading.ipReading h (.below (.Unreachable u) :: Machines.Calls.answer .Done) ∧
      (es ++ [lost]).flatMap (ipNativeRoutedAbove c₀) = [] ∧ (es ++ [lost]).flatMap (ipNativeRoutedUp c₀) = [] ∧
      (es ++ [lost]).flatMap (ipNativeRoutedDown c₀) = [] := by
    rcases times with ⟨rfl, -⟩ | ⟨⟨_, _, rfl⟩, -⟩ <;>
      exact ⟨by simp [lost, ipEvQuiet_of_normal],
        by intro ev member _ _; fin_cases member <;> exact .still rfl, rfl, rfl, rfl, rfl,
        by dsimp only [lost]; rcases u with ⟨nh, reason, pkt⟩; cases reason <;> rfl,
        rfl, rfl, rfl⟩
  obtain ⟨now_eq, aged, at_⟩ : s'.host.now.val = (ipOwnClockRfc c₀ e4₀ g4 g6 six₀).latest (l ++ (es ++ [lost])) ∧
      q.aged = s'.host.now.val ∧
      (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).At ((ipOwnClockRfc c₀ e4₀ g4 g6 six₀).clock l now) (es ++ [lost]) := by
    have untimed : (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).time lost = none := rfl
    have unmoved : (ipOwnClockRfc c₀ e4₀ g4 g6 six₀).time lost = none := rfl
    simp only [IpLayerTop.latest_append, latest_singleton_none _ _ unmoved, Nat.max_zero, ← atSt.now_eq, Machines.Rfc.clock]
    rcases times with ⟨rfl, rfl, clock⟩ | ⟨⟨keep4, keep6, rfl⟩, aged, clock⟩
    · exact ⟨by simp [Machines.Rfc.latest, clock], by rw [clock]; exact atSt.aged,
        List.forall_mem_singleton.mpr fun _ timed => by cases untimed.symm.trans timed⟩
    · let age : IpNativeRoutedEv := .evolved (.normal (.age s'.host.now.val keep4 keep6))
      have timed : (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).time age = some s'.host.now.val := rfl
      have moved : (ipOwnClockRfc c₀ e4₀ g4 g6 six₀).time age = some s'.host.now.val :=
        (ipMovesTo_outside (c₀ := c₀) (e := age) rfl).trans timed
      rw [show (callNow now).val = callTime now from callNow_val now] at clock
      refine ⟨by rw [latest_singleton_some _ _ _ moved]; omega, aged, ?_⟩
      rintro ev member t when
      rcases List.mem_append.mp member with aging | last
      · rw [List.mem_singleton.mp aging, timed] at when; cases when; exact clock
      · rw [List.mem_singleton.mp last, untimed] at when; cases when
  have runs := atSt.runs.append ((CountedRun.still run ids).idle idle)
  exact atSt.notice_done_quiet htail quiet at_ actual (st' := IpEvolvedState.after { st with q } _ _) { atSt with
    routes4Eq := rfl
    routes6Eq := rfl
    tables := fitted.settled.liveTables_eq.trans atSt.tables
    places := atSt.places.kept fitted.settled.limits
    runs
    inv := .of_routed here.inv (by
      rw [address_limits_eq fitted.settled.limits]
      exact table.symm ▸ atSt.inv.six.held_assigned)
    noStale4 := Decidable.or_iff_not_imp_left.mpr here.entries4
    clean6 := here.entries6
    redirects := atSt.redirects_after fun _ is => (Option.filter_eq_some_iff.mp (redirect ▸ is)).1
    hops := atSt.hops_after run still
    v6_entries := here.stored
    kept := kept_native_routed_append runs atSt.kept below above (up ▸ .nil) (down ▸ .nil)
    now_eq
    reports := atSt.reports.kept (arrive_held actual).groups
    errors := atSt.errors_after fitted.limit4_eq noError
    aged
    control := atSt.control.after run unjudged_ outside
    passed := atSt.passed.append (by simp [answer]) }

theorem ipNativeUnifiedRel_notice_unreachable
    {c₀ e4₀ g4 g6 six₀ ctor s l h}
    (now : U64) (u : fictionet_interface_packets.AddressUnreachable (Slice U8))
    (rel : IpNativeUnifiedRel (im := im) c₀ e4₀ g4 g6 six₀ ctor s l h) :
    IpNativeUnifiedArrives c₀ e4₀ g4 g6 six₀ ctor s l h now (.Unreachable u) :=
  (ipNativeUnifiedRel_notice_unreachable_quiet (apart := True) (l₀ := l) now u ⟨rel, .refl⟩).imp (·.1)

#print axioms ipNativeUnifiedRel_notice_failure_quiet
#print axioms ipNativeUnifiedRel_notice_failure
#print axioms ipNativeUnifiedRel_notice_unreachable_quiet
#print axioms ipNativeUnifiedRel_notice_unreachable

end StackGlue.Poll
