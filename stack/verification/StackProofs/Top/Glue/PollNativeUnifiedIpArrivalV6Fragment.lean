import StackProofs.Top.Glue.PollNativeUnifiedIpArrivalV6Whole
import StackProofs.Top.Glue.PollNativeUnifiedIpArrivalV6FragmentHeld
import StackProofs.Top.Glue.PollNativeUnifiedIpArrivalV6Quiet
import StackProofs.Top.Glue.PollAnyIpV6ArrivalFragment

/-! Full native IPv6 arrival on the reached capacity-bearing state. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerTop IpLayerReassemble IpLayerV4 IpLayerV6
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- Native fragment reception and its exact held continuations, keeping the quiet-event tail from `l₀`. -/
theorem IpNativeUnifiedAt.arrive_v6_fragment_quiet
    {c₀ c e4₀ e4 e6 r4 r6 g4 g6 six₀ ctor s l₀ l h st}
    (atSt : IpNativeUnifiedAt (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (htail : EventTailFrom IpEvQuiet l₀ l)
    (now : U64) (p : Slice U8) (mc : Bool) (admitted : s.host.now.val ≤ callTime now)
    (header : fictionet_proto_ip.ipv6.Packet) (offset : Usize)
    (decode : fictionet_proto_ip.ipv6.decode fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p =
      ok (.Ok header))
    (fragment : header.tail = .Fragment offset) :
    IpNativeUnifiedArrivesQuiet c₀ e4₀ g4 g6 six₀ ctor l₀ s l h now (.Packet (.Ipv6 p mc)) := by
  let r := ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀
  let t := callTime now
  let packet := fictionet_interface_packets.IpInput.Ipv6 p mc
  let b : fictionet_interface_packets.ToIp (Slice U8) := .Packet packet
  let link : fictionet_interface_packets.LinkCast := if mc then .Multicast else .Unicast
  let stSh : IpEvolvedState := { st with q := withShadowQSix st.q s.host.six e6 }
  have cast : (castOf link != .unicast) = mc := by cases mc <;> rfl
  have nowT : (callNow now).val = t := callNow_val now
  have clock : r.clock l now = t := by
    change max (callTime now) (r.latest l) = t
    rw [← atSt.now_eq]
    exact Nat.max_eq_left admitted
  have limit : (callNow now).val < U64.max := by
    rw [callNow_val]
    have positive : 0 < U64.max := by rw [U64.max_eq]; decide
    exact Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (by omega)
  obtain ⟨s1, q1, pre, prelude⟩ := atSt.v6_arrival_prelude now admitted
  let st1 := { st with q := q1 }
  have host1 : st1.hostConfig c₀ = hostOf c e4 e6 st.groups4 st.groups6 := by
    unfold st1 IpEvolvedState.hostConfig IpEvolvedState.hosts
    rw [atSt.addrs4Eq]
    exact hostsOfConfig_now atSt.cfgBase prelude.inv.six (prelude.inv.gateway4.trans (congrArg RfcFormIpReading.ipGateway4 (congrArg Config.gateway4 atSt.cfgBase))) prelude.inv.loopback prelude.inv.timeout4
  have unfinished : ∀ entry ∈ q1.reasm, ¬ ∃ n z, Finished entry.2 n z := by
    rintro ⟨k, entry⟩ mem ⟨n, z, finished⟩
    rw [prelude.reasm] at mem
    have holding := (ipNativeRoutedRuns_specInv atSt.runsInit).2 k entry n z mem finished
    rw [show st.q.held = none from atSt.inv.shadowRouted.heldNone] at holding
    cases holding
  by_cases accepted :
      Addressed6 (hostTaking6 c e4 e6 st.groups4 st.groups6 s1.host (wire p.val)) (wire p.val)
  swap
  · exact atSt.arrive_v6_quiet_tail htail now p mc admitted prelude
      (native_v6_arrive_not_accepted prelude.inv (callNow now) p mc accepted).1
      (recv6_not_ours accepted)
  let address := (takenFor6 s1.host (wire p.val)).v6
  have moved (some_ : address.isSome = true) : s1.host.now = callNow now := UScalar.eq_of_val_eq
    ((prelude.routed (takenFor6_routes some_)).trans nowT.symm)
  have takenAt : TakenAt6 st1 (hostOf c e4 e6 st.groups4 st.groups6) e6 s1.host.now address :=
    takenAt6_packet prelude.inv (by rw [atSt.cfgBase]) atSt.routes6Eq _
  have takenNow : TakenAt6 st1 (hostOf c e4 e6 st.groups4 st.groups6) e6 (callNow now) address :=
    ⟨takenAt.fits, fun d named => by rw [← moved (by rw [named]; rfl)]; exact takenAt.takes d named⟩
  obtain ⟨a, next, es, q2, gathered, receipt⟩ := native_v6_gather_routed_taking (st := st1) prelude.inv
    (by change ReasmV6Inv _ q1.reasm; rw [prelude.reasm]; exact atSt.v6_entries) unfinished host1 atSt.routes6Eq
    (by rw [atSt.cfgBase]) atSt.addrs4Eq atSt.routes4Eq
    (atSt.noStale4.imp id fun fresh e member => by rw [prelude.redirect]; exact fresh e (prelude.routes ▸ member))
    (callNow now) limit (by rw [nowT]; exact prelude.admitted) takenNow
    (fun some_ => prelude.aged.trans (congrArg (·.val) (moved some_))) link p header offset decode fragment accepted
  have shadowRun : (ipTakes R MB).arrive (withShadowSix s e6) now b = ok (a, next) :=
    prelude.arrive p mc (by
      rw [native_v6_arrive_gathers prelude.inv (callNow now) link p header offset decode fragment accepted]
      exact gathered)
  obtain ⟨out, actual, six, limits, shadow⟩ := sixLim_transport
    (f := fun ip => (ipTakes R MB).arrive ip now b)
    (fun ip configured cap => ip_takes_packet_arrive_sixLim ip now packet configured cap) shadowRun
  let receivedLog := pre ++ es
  let reached := { st with q := q2 }
  have runs : Machines.Rfc.Runs (· = stSh) (IpNativeRoutedStep c₀) receivedLog reached :=
    runs_append_list prelude.run receipt.run.runs
  have redirect : redirOf next.host = redirOf s.host := by
    let get (slot : V4Slot) := if slot.set then some (slot.source, slot.destination, slot.tos, slot.gateway) else none
    exact (congrArg get receipt.slot).trans prelude.redirect
  have routes := receipt.run.routes.trans prelude.routes
  have timed : r.At t receivedLog := by
    intro e member stamp when
    rcases List.mem_append.mp member with old | new
    · exact prelude.timed e old stamp when
    · rcases receipt.run.timed e new with quiet | atNow
      · rw [show r.time e = none from quiet] at when
        cases when
      · exact (Option.some.inj ((show r.time e = some (callNow now).val from atNow).symm.trans when)).symm.trans nowT
  have obs : UnifiedFragmentSuffix c₀ h [.below b] receivedLog := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro e member
      rcases List.mem_append.mp member with old | new
      · rcases prelude.shape with preEq | ⟨k4, k6, preEq⟩
        · rw [preEq] at old
          cases old
        · rw [preEq, List.mem_singleton] at old
          subst e
          simp [IpNativeRoutedEv.PreservesSix, IpEvolvedEv.PreservesSix, Whole.Ev.Reconfig]
      · exact receipt.run.preservesSix e new
    · have preQuiet : pre.flatMap (ipNativeRoutedBelow c₀) = [] := by
        rcases prelude.shape with rfl | ⟨k4, k6, rfl⟩ <;> rfl
      rw [List.flatMap_append, preQuiet, List.nil_append, receipt.run.below, cast]
      simp [b, packet, tookBelow, RfcFormIpReading.ipReading, ipWire_eq_ev]
    · have preQuiet : pre.flatMap (ipNativeRoutedAbove c₀) = [] := by
        rcases prelude.shape with rfl | ⟨k4, k6, rfl⟩ <;> rfl
      rw [List.flatMap_append, preQuiet, receipt.run.above]; rfl
    · have preQuiet : pre.flatMap (ipNativeRoutedUp c₀) = [] := by
        rcases prelude.shape with rfl | ⟨k4, k6, rfl⟩ <;> rfl
      rw [List.flatMap_append, preQuiet, receipt.run.up]
      exact .nil
    · have preQuiet : pre.flatMap (ipNativeRoutedDown c₀) = [] := by
        rcases prelude.shape with rfl | ⟨k4, k6, rfl⟩ <;> rfl
      rw [List.flatMap_append, preQuiet, receipt.run.down]
      exact .nil
  have latest : r.latest (l ++ receivedLog) ≤ t := by
    rw [IpLayerTop.latest_append, ← atSt.now_eq]
    exact Nat.max_le.mpr ⟨admitted, latest_le_of_at r t _ timed⟩
  have nativeClock : out.host.now.val = next.host.now.val := congrArg (fun ip => ip.host.now.val) shadow
  have nativeRedirect : redirOf out.host = redirOf s.host := by
    change redirOf (withShadowSix out e6).host = redirOf s.host
    rw [shadow]; exact redirect
  refine ⟨a, out, actual, by rcases receipt.outcome with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> trivial, Or.inl ?_⟩
  rcases receipt.outcome with ⟨rfl, inv, entries, sync⟩ | ⟨rfl, time, ⟨arrival, inside, stamped⟩, aged2, ⟨held⟩⟩
  · have settled : r.latest (l ++ receivedLog) ≤ out.host.now.val ∧
        ((q2.aged = out.host.now.val ∧ out.host.now.val = r.latest (l ++ receivedLog)) ∨ out.host.now.val = t) := by
      rw [nativeClock]
      rcases sync with ⟨rfl, eq, quiet⟩ | atNow
      · have noNewTime : r.latest es = 0 := Nat.le_zero.mp (latest_le_of_at r 0 es fun x mem stamp when => by
          rw [show r.time x = none from quiet x mem] at when
          cases when)
        have stable : r.latest (l ++ receivedLog) = r.latest (l ++ pre) := by
          unfold receivedLog
          rw [← List.append_assoc, IpLayerTop.latest_append, noNewTime, Nat.max_zero]
        exact ⟨(stable.trans prelude.clock.symm).le, Or.inl ⟨eq ▸ prelude.aged, prelude.clock.trans stable.symm⟩⟩
      · rw [atNow, nowT]; exact ⟨latest, Or.inr rfl⟩
    obtain ⟨extra, rel, atTime, onTime⟩ := atSt.close_v6_fragment_quiet htail runs obs (by rwa [shadow]) six limits
      nativeRedirect routes entries t timed settled.1 settled.2
    exact ⟨receivedLog ++ extra, fun _ => rel, by rw [clock]; exact atTime, by rw [clock]; exact onTime,
      (fun impossible => by cases impossible), (fun _ impossible => by cases impossible)⟩
  · have lNow : r.latest (l ++ receivedLog) = t := by
      refine Nat.le_antisymm latest ?_
      rw [IpLayerTop.latest_append]
      exact (le_latest_of_mem r t _ ⟨arrival, List.mem_append_right _ inside,
        show r.time arrival = some t from stamped.trans (congrArg some nowT)⟩).trans (Nat.le_max_right _ _)
    have heldClock : r.clock (l ++ receivedLog) now = next.host.now.val := by
      change max t (r.latest (l ++ receivedLog)) = next.host.now.val
      rw [lNow, Nat.max_self, time, nowT]
    have heldNow : next.host.now.val = t := time.trans nowT
    have defaultEq : st.q.six.defaultRouter = (shadowQSixOf e6 s.host.six).defaultRouter := by
      unfold Whole.Six.defaultRouter
      rw [atSt.inv.six.gateway, atSt.inv.six.router]
      rfl
    obtain ⟨qSix, lifted⟩ := ipNativeRoutedRuns_lift_six obs.six atSt.inv.six.held defaultEq runs
    let realHeld : IpEvolvedState := { st with q := { q2 with six := st.q.six } }
    have runsNow : IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ (l ++ receivedLog) realHeld :=
      runs_append_list atSt.runsInit (by simpa only [stSh, reached, realHeld, withShadowQSix] using lifted)
    have hostNow : reached.hostConfig c₀ = hostOf c e4 e6 st.groups4 st.groups6 := by
      exact (IpEvolvedState.hostConfig_of_now receipt.run.six receipt.run.loopback receipt.run.timeout4
        receipt.run.gateway4).trans host1
    have sameClock : next.host.now = callNow now := UScalar.eq_of_val_eq time
    have takenHeld : TakenAt6 reached (hostOf c e4 e6 st.groups4 st.groups6) e6 next.host.now address := by
      rw [sameClock]
      exact takenNow.of_same (st' := reached) rfl rfl (congrArg Whole.Six.held receipt.run.six)
    have agedHeld (some_ : address.isSome = true) : q2.aged = next.host.now.val := (aged2 some_).trans time.symm
    let freed := q2.reasm.filter (fun e => decide (e.1 ≠ held.k))
    obtain ⟨free, released⟩ := reasm_release_spec (ipMem R MB) held.rCfg next.reasm
      freed held.idx held.k held.heldInv
    have invReleased := held.inv_on_free free released.inv released.count_eq released.data_max_eq released.holding_count
    have sound : ∀ k entry, (k, entry) ∈ realHeld.q.reasm →
        (¬ ∃ n z, Finished entry n z) → IpLayerRuns.Sound entry := by
      intro k entry member unfinished
      by_cases same : k = held.k
      · subst k
        have eq := pairwise_unique_val (ipNativeRoutedRuns_specInv runsNow).1 member held.memQ
        subst eq
        exact False.elim (unfinished ⟨held.n, held.z, held.finished⟩)
      · exact invReleased.sound k entry (List.mem_filter.mpr ⟨member, decide_eq_true same⟩)
    refine ⟨receivedLog, (fun impossible => absurd rfl impossible), by rw [clock]; exact timed, ?_, fun _ => ?_,
      (fun _ impossible => by cases impossible)⟩
    · rw [clock]
      have sameHeld : st.q.six.held = q2.six.held :=
        atSt.inv.six.held.trans (congrArg Whole.Six.held qSix).symm
      have sameRouter : st.q.six.defaultRouter = q2.six.defaultRouter :=
        defaultEq.trans (congrArg Whole.Six.defaultRouter qSix).symm
      exact routed_v6_fragment_onTime (stSh := reached) atSt.runsInit
        (fun k entry member _ => atSt.inv.shadowRouted.sound k entry member)
        runsNow sameHeld sameRouter atSt.mtu_eq_base hostNow takenHeld agedHeld held timed
    · apply routed_v6_fragment_heldThen_on
        (Rel := IpQuietFrom (IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor) l₀)
        (st := reached) now shadow atSt.cfgBase atSt.addrs4Eq atSt.routes6Eq
        heldClock (by rw [heldNow]) takenHeld agedHeld held
      intro sF qF tail xs response native ran steps inv nowF redir reasm fixed atTime
      obtain ⟨last, actualRelease, keptSix, keptLimits, lastShadow⟩ := sixLim_transport_state
        (f := fun ip => (ipTakes R MB).HoldsInst.release ip now response)
        (fun ip configured cap => ip_release_sixLim (ipMem R MB) ip now response configured cap)
        (by rw [shadow]; exact native)
      have finalClock : last.host.now.val = t :=
        (congrArg (fun ip => ip.host.now.val) lastShadow).trans (nowF.trans heldNow)
      have finalRedirect : redirOf last.host = redirOf s.host := by
        change redirOf (withShadowSix last e6).host = redirOf s.host
        rw [lastShadow, redir, redirect]
      have allRun : Machines.Rfc.Runs (· = stSh) (IpNativeRoutedStep c₀)
          (receivedLog ++ tail) { st with q := qF } := runs_append_list runs ran
      have allObs : UnifiedFragmentSuffix c₀ h ([.below b] ++ xs) (receivedLog ++ tail) := by
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · intro e member
          exact (List.mem_append.mp member).elim (obs.six e) (steps.six e)
        · rw [List.flatMap_append, obs.below, steps.below, tookBelow_append]
        · rw [List.flatMap_append, obs.above, steps.above, tookAbove_append]
        · have quiet : receivedLog.flatMap (ipNativeRoutedUp c₀) = [] := by
            unfold receivedLog
            have preQuiet : pre.flatMap (ipNativeRoutedUp c₀) = [] := by
              rcases prelude.shape with rfl | ⟨k4, k6, rfl⟩ <;> rfl
            rw [List.flatMap_append, preQuiet, receipt.run.up]; rfl
          simpa only [List.flatMap_append, quiet, List.nil_append, ups_append,
            show ups ([.below b] : List IpEv) = [] from rfl] using steps.up
        · have quiet : receivedLog.flatMap (ipNativeRoutedDown c₀) = [] := by
            unfold receivedLog
            have preQuiet : pre.flatMap (ipNativeRoutedDown c₀) = [] := by
              rcases prelude.shape with rfl | ⟨k4, k6, rfl⟩ <;> rfl
            rw [List.flatMap_append, preQuiet, receipt.run.down]; rfl
          simpa only [List.flatMap_append, quiet, List.nil_append, downs_append,
            show downs ([.below b] : List IpEv) = [] from rfl] using steps.down
      have allTime : r.At t (receivedLog ++ tail) := by
        intro e member stamp when
        exact (List.mem_append.mp member).elim
          (fun old => timed e old stamp when) (fun new => (atTime e new stamp when).trans heldNow)
      have finalInv : IpNativeRoutedInv c e4 e6 r4 r6 st.groups4 st.groups6 (withShadowSix last e6) qF := by rwa [lastShadow]
      have latestFinal : r.latest (l ++ (receivedLog ++ tail)) ≤ last.host.now.val := by
        rw [finalClock, IpLayerTop.latest_append, ← atSt.now_eq]
        exact Nat.max_le.mpr ⟨admitted, latest_le_of_at r t _ allTime⟩
      obtain ⟨extra, rel, allAt, _⟩ := atSt.close_v6_fragment_quiet htail allRun allObs finalInv (keptSix.trans six)
        (keptLimits.trans limits) finalRedirect (fixed.trans routes) (by rw [reasm]; exact held.reasm6Inv)
        t allTime latestFinal (Or.inr finalClock)
      have tailAt : r.At t (tail ++ extra) := by
        intro e member stamp when
        apply allAt e (by rw [List.append_assoc]; exact List.mem_append_right _ member) stamp when
      rw [List.append_assoc, ← List.append_assoc l] at rel
      have exactRel := rel
      obtain ⟨⟨_, _, _, _, _, _, atFinal⟩, _⟩ := rel
      have onTime := ipNativeRouted_onTime_of_runs runsNow sound atFinal.runsInit
        atFinal.inv.shadowRouted.heldNone
        (fun f member => by rw [← atFinal.mtu_eq_base]; exact atFinal.inv.shadowRouted.owedWire f member) tailAt
      exact ⟨last, tail ++ extra, actualRelease, by simpa only [List.append_assoc] using exactRel,
        by rw [heldNow]; exact tailAt, by rw [heldNow]; exact onTime⟩

/-- Native fragment reception and its exact held continuations preserve
the real IPv6 address capacity and both reached route tables. -/
theorem IpNativeUnifiedAt.arrive_v6_fragment
    {c₀ c e4₀ e4 e6 r4 r6 g4 g6 six₀ ctor s l h st}
    (atSt : IpNativeUnifiedAt (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (now : U64) (p : Slice U8) (mc : Bool) (admitted : s.host.now.val ≤ callTime now)
    (header : fictionet_proto_ip.ipv6.Packet) (offset : Usize)
    (decode : fictionet_proto_ip.ipv6.decode fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p =
      ok (.Ok header))
    (fragment : header.tail = .Fragment offset) :
    IpNativeUnifiedArrives c₀ e4₀ g4 g6 six₀ ctor s l h now (.Packet (.Ipv6 p mc)) :=
  (atSt.arrive_v6_fragment_quiet .refl now p mc admitted header offset decode fragment).imp (fun h => h.1)

theorem IpNativeUnifiedRel.arrive_v6_quiet
    {c₀ e4₀ g4 g6 six₀ ctor s l₀ l h}
    (now : U64) (p : Slice U8) (mc : Bool)
    (rel : IpQuietFrom (IpNativeUnifiedRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor) l₀ s l h)
    (admitted : s.host.now.val ≤ callTime now) :
    IpNativeUnifiedArrivesQuiet c₀ e4₀ g4 g6 six₀ ctor l₀ s l h now (.Packet (.Ipv6 p mc)) := by
  obtain ⟨⟨_, _, _, _, _, _, atSt⟩, htail⟩ := rel
  exact atSt.arrive_v6_of_fragment_quiet htail now p mc admitted
    (atSt.arrive_v6_fragment_quiet htail now p mc admitted)

theorem IpNativeUnifiedRel.arrive_v6
    {c₀ e4₀ g4 g6 six₀ ctor s l h}
    (now : U64) (p : Slice U8) (mc : Bool)
    (rel : IpNativeUnifiedRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor s l h)
    (admitted : s.host.now.val ≤ callTime now) :
    IpNativeUnifiedArrives c₀ e4₀ g4 g6 six₀ ctor s l h now (.Packet (.Ipv6 p mc)) :=
  (IpNativeUnifiedRel.arrive_v6_quiet now p mc ⟨rel, .refl⟩ admitted).imp (fun h => h.1)

#print axioms IpNativeUnifiedAt.arrive_v6_fragment_quiet
#print axioms IpNativeUnifiedRel.arrive_v6_quiet
#print axioms IpNativeUnifiedAt.arrive_v6_fragment
#print axioms IpNativeUnifiedRel.arrive_v6

end StackGlue.Poll
