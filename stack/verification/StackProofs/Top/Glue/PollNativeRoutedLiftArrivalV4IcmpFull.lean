import StackProofs.Top.Glue.PollNativeRoutedLiftArrivalV4Icmp
import StackProofs.Top.Glue.PollNativeRoutedLiftArrivalV4Drop

/-! Routed ordinary whole IPv4 ICMP arrival and exact error refusal. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerHost IpLayerTop IpLayerV4
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

private theorem icmpBind {α β : Type} {x : Result α} {a : α} {f : α → Result β} {r : Result β}
    (run : x = ok a) (rest : f a = r) : (do let value ← x; f value) = r := by
  rw [run, bind_ok, rest]

/-- Refusing a native upper ICMP error records its exact untimed callback
without modifying the reached routed IP state. -/
theorem ipNativeRoutedAt_refused_icmp_error
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop} {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB} {l : List IpNativeRoutedEv} {h : List IpEv} {st : IpEvolvedState}
    (now : U64) (pr : U8) (err : fictionet_interface_datagrams.Errored (Slice U8))
    (atSt : IpNativeRoutedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st) :
    let r := ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀
    let why := fictionet_core.layer.PairRefusal.Neither (fictionet_interface_datagrams.Up.Upward (.Error pr err))
    ∃ s' es, (ipTakes R MB).refused s now why = ok s' ∧
      IpNativeRoutedRel c₀ e4₀ g4 g6 six₀ ctor s' (l ++ es) (h ++ [.above (.refusal why)]) ∧
      r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now) := by
  dsimp only
  let r := ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀
  let ev := IpNativeRoutedEv.evolved (.normal (.errorBack pr.val (RfcFormIpReading.ipErrorOf err)))
  have run : (ipTakes R MB).refused s now (.Neither (.Upward (.Error pr err))) = ok s := by
    dsimp only [ipTakes]
    unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.refused
    simp [refusal_of]
  have step : IpNativeRoutedStep c₀ st ev st :=
    ⟨_, (Whole.hostStep_iff (by simp [Whole.Ev.Reconfig])).2 rfl, rfl⟩
  have runs := atSt.runs.snoc step
  have init : IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ (l ++ [ev]) st :=
    runs_start_imp (fun _ hi => ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, trivial⟩) runs
  have kept : Kept r RfcFormIpReading.ipReading (l ++ [ev])
      (h ++ [.above (.refusal (.Neither (.Upward (.Error pr err))))]) :=
    kept_native_routed_append init atSt.kept
      (by simp [ev, ipNativeRoutedBelow, ipEvolvedBelow, tookBelow, Whole.whole, Machines.Rfc.ofSteps])
      (by simp [ev, ipNativeRoutedAbove, ipEvolvedAbove, tookAbove, RfcFormIpReading.ipReading, Whole.whole, Machines.Rfc.ofSteps])
      (by simp [ev, ipNativeRoutedUp, ipEvolvedUp, ups, Whole.whole, Machines.Rfc.ofSteps])
      (by simp [ev, ipNativeRoutedDown, ipEvolvedDown, downs, Whole.whole, Machines.Rfc.ofSteps])
  have atTime : r.At (r.clock l now) [ev] := by
    intro e member time when
    rw [List.mem_singleton] at member
    subst e
    cases when
  have mtu : c.mtu = c₀.mtu := by rw [atSt.cfgBase]
  exact ⟨s, [ev], run, ⟨c, e4, e6, r4, r6, st, { atSt with
    runs := runs
    kept := kept
    now_eq := by rw [IpLayerTop.latest_append, latest_singleton_none _ _ rfl, ← atSt.now_eq, Nat.max_zero] }⟩,
    atTime, ipNativeRouted_onTime_of_runs atSt.runsInit (fun k r0 hm _ => atSt.inv.sound k r0 hm) init
      atSt.inv.heldNone (fun f hf => by rw [← mtu]; exact atSt.inv.owedWire f hf) atTime⟩

/-- Exact whole addressed IPv4 ICMP arrival in the ordinary branch, including
the native quoted-error observations and upper callback. -/
theorem ipNativeRoutedAt_arrive_v4_icmp_without_echo_or_redirect
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB} {l : List IpNativeRoutedEv} {h : List IpEv} {st : IpEvolvedState}
    (now : U64) (p : Slice U8) (link : fictionet_interface_packets.LinkCast)
    (atSt : IpNativeRoutedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (addressed : Addressed4 (hostOf c e4 e6 st.groups4 st.groups6) (wire p.val) (castOf link))
    (whole : Whole4 (wire p.val)) (icmp : v4Protocol (wire p.val) = 1)
    (quiet : ChecksumVerifies (payload4 (wire p.val)) → 8 ≤ (payload4 (wire p.val)).length →
      byteAt (payload4 (wire p.val)) 0 ≠ 5 ∧
      ¬ (byteAt (payload4 (wire p.val)) 0 = 8 ∧ byteAt (payload4 (wire p.val)) 1 = 0 ∧
        (∃ e ∈ e4, e.address.val = v4Dst (wire p.val)) ∧ link ≠ .Broadcast)) :
    IpNativeRoutedArrives c₀ e4₀ g4 g6 six₀ ctor s l h now (.Packet (.Ipv4 p link)) := by
  obtain ⟨parsed, taken, info⟩ := ok_of_spec (taken_ingress_spec p)
  cases parsed with
  | none => exact ipNativeRoutedAt_arrive_v4_malformed now p link atSt taken
  | some header =>
    let r := ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀
    let t := r.clock l now
    let cfg := hostOf c e4 e6 st.groups4 st.groups6
    let b := fictionet_interface_packets.ToIp.Packet (.Ipv4 p link)
    have mtu : c.mtu = c₀.mtu := by rw [atSt.cfgBase]
    have cfg1280 := atSt.inv.cfgOk.toConfigOkWithMtu1280
    have time : t = max (callTime now) s.host.now.val := by
      simp only [t, r, Machines.Rfc.clock, atSt.now_eq]
    have clockLe : s.host.now.val ≤ t := by rw [time]; exact Nat.le_max_right _ _
    obtain ⟨addresses, read, bound, same⟩ := atSt.inv.addr4
    obtain ⟨wellFormed, clean, _, meaning, head, total, _, _, _, more, offset, ttl, protocol, src, dst⟩ :=
      info.1
    obtain ⟨cast, classRun, castEq⟩ := ok_of_spec
      (addressed4_spec (ipMem R MB) { c with mtu := 1280#usize } e4 e6 st.groups4 st.groups6 cfg1280 s.host
        addresses read bound same atSt.inv.groups4Len atSt.inv.groups4Take
        (by rw [atSt.inv.cfgEq]; exact atSt.inv.anyIpOff) (by rw [atSt.inv.cfgEq])
        header.source header.destination link)
    have castSpec := addressed4_iff_spec { c with mtu := 1280#usize } e4 e6 st.groups4 st.groups6 cfg1280
      (wire p.val) wellFormed.1 header.source header.destination src dst link
    rw [← castEq] at castSpec
    obtain ⟨nonNot, ours, broadcast, multicast⟩ := castSpec
    have addressMtu := hostOf_with_mtu_addressed4 c 1280#usize e4 e6 st.groups4 st.groups6 (wire p.val) (castOf link)
    have ours' : cast = .Ours ↔ Addressed4 cfg (wire p.val) (castOf link) ∧
        IsLocal4 e4 header.destination ∧ link ≠ .Broadcast := by rw [← addressMtu]; exact ours
    have broadcast' : cast = .Broadcast ↔ Addressed4 cfg (wire p.val) (castOf link) ∧
        IsBcast4 e4 header.destination ∧ ¬ IsLocal4 e4 header.destination := by
      rw [← addressMtu]; exact broadcast
    have multicast' : cast = .Multicast ↔ V4MulticastArrival c e4 e6 st.groups4 st.groups6 link p header := by
      refine ⟨fun hc => ?_, fun ⟨ha, _, hg, hl, hs⟩ => multicast.mpr ⟨addressMtu.mpr ha, hg, hl, hs⟩⟩
      obtain ⟨ha, hg, hl, hs⟩ := multicast.mp hc
      have classDest : header.destination.val / 2 ^ 28 = 14 := by
        rcases hg with allHosts | joined
        · rw [allHosts]; decide
        · exact (cfg1280.groups4_ok header.destination joined).1
      exact ⟨addressMtu.mp ha, classDest, hg, hl, hs⟩
    have noNot := nonNot.mpr (addressMtu.mpr addressed)
    have nonAcquiring : cast ≠ .Acquiring := by rw [castEq]; split_ifs <;> cases link <;> nofun
    have noFrag : (header.more_fragments || (header.fragment_offset != 0#u16)) = false := by
      have noneMore := more.trans whole.1
      have zero : header.fragment_offset = 0#u16 := UScalar.eq_of_val_eq (offset.trans whole.2)
      simp [noneMore, zero]
    have quiet' : ChecksumVerifies (payload4 (wire p.val)) → 8 ≤ (payload4 (wire p.val)).length →
        byteAt (payload4 (wire p.val)) 0 ≠ 5 ∧
        ¬ (byteAt (payload4 (wire p.val)) 0 = 8 ∧ byteAt (payload4 (wire p.val)) 1 = 0 ∧ cast = .Ours) := by
      intro checksum length
      obtain ⟨noRedirect, noEcho⟩ := quiet checksum length
      refine ⟨noRedirect, fun ⟨echo, code, localCast⟩ => noEcho ⟨echo, code, ?_, (ours'.mp localCast).2.2⟩⟩
      rw [← dst]; exact (ours'.mp localCast).2.1
    have callClock : callTime (callNow now) = callTime now := by
      simpa only [callNow_val, callTime] using congrArg (fun clock : U64 => clock.val) (callNow_callNow now)
    obtain ⟨a, host', out, action, delivery, received, clock, nextInv, outcome⟩ :=
      native_v4_deliver_icmp_without_echo_or_redirect_routed atSt.inv (callNow now) t link p header cast taken
        wellFormed clean whole meaning head total ttl protocol src dst noNot nonAcquiring addressed
        ours' broadcast' multicast' (UScalar.eq_of_val_eq (protocol.trans icmp)) (by rw [callClock]; exact time) quiet'
    let s' := { s with host := host' }
    have ran : (ipTakes R MB).arrive s now b = ok (a, s') := by
      dsimp only [ipTakes, b]
      unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive
      rw [call_time_eq, bind_ok]
      dsimp only
      unfold v4.arrive
      rw [taken, bind_ok]
      dsimp only
      rw [classRun, bind_ok]
      refine icmpBind (match_cast_not cast noNot) ?_
      simp only [Bool.false_eq_true, ↓reduceIte, v4.is_fragment, noFrag, bind_ok, delivery]
      rfl
    obtain ⟨k4, k6, qa, stepAge, agedInv, agedEq⟩ :=
      nextInv.age_step t (by rw [atSt.aged]; exact clockLe) (by rw [clock])
    let ev : IpNativeRoutedEv := .evolved (.normal (.icmp4 t (wire p.val) (castOf link) out action []))
    let age : IpNativeRoutedEv := .evolved (.normal (.age t k4 k6))
    have runsRecv : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor)
        (IpNativeRoutedStep c₀) (l ++ [ev]) st := by
      refine atSt.runs.snoc ⟨st.q, (Whole.hostStep_iff (by simp [Whole.Ev.Reconfig])).2 ?_, rfl⟩
      change Whole.Step (st.hostConfig c₀) ipChoices st.q _ st.q
      rw [atSt.hostConfig_eq]
      exact received
    have cfgEq : st.hostConfig c₀ = cfg := by
      unfold IpEvolvedState.hostConfig IpEvolvedState.hosts
      rw [atSt.addrs4Eq]
      exact hostsOfConfig_now atSt.cfgBase nextInv.six
    have runs : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor)
        (IpNativeRoutedStep c₀) (l ++ [ev, age]) { st with q := qa } := by
      rw [show l ++ [ev, age] = (l ++ [ev]) ++ [age] by simp]
      exact .snoc runsRecv ⟨qa, (Whole.hostStep_iff (by simp [Whole.Ev.Reconfig])).2 (by
        change Whole.Step (st.hostConfig c₀) ipChoices st.q _ qa
        rw [cfgEq]; exact stepAge), rfl⟩
    have runsInit : IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ (l ++ [ev, age]) { st with q := qa } :=
      runs_start_imp (fun _ hi => ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, trivial⟩) runs
    have kept : Kept r RfcFormIpReading.ipReading (l ++ [ev, age]) (h ++ .below b :: answer a) := by
      refine kept_native_routed_append runsInit atSt.kept ?_ ?_ ?_ ?_
      · rcases outcome with ⟨rfl, _⟩ | ⟨_, rfl, _, _⟩ <;>
          simp [ipNativeRoutedBelow, ipEvolvedBelow, ev, age, b, tookBelow, answer, RfcFormIpReading.ipReading, Whole.whole,
            Machines.Rfc.ofSteps, ipWire_eq_ev, ipCastOf_eq_ev]
      · rcases outcome with ⟨rfl, _⟩ | ⟨_, rfl, _, _⟩ <;>
          simp [ipNativeRoutedAbove, ipEvolvedAbove, ev, age, b, tookAbove, answer, Whole.whole, Machines.Rfc.ofSteps]
      · rcases outcome with ⟨rfl, rfl⟩ | ⟨u, rfl, readUp, pr, err, rfl⟩
        · exact .nil
        · cases out with
          | none | transport => exact False.elim readUp
          | error => exact .cons (readUp4_to_reading _ _ readUp) .nil
      · rcases outcome with ⟨rfl, _⟩ | ⟨_, rfl, _, _⟩ <;>
          simp [ipNativeRoutedDown, ipEvolvedDown, ev, age, b, downs, answer, Whole.whole, Machines.Rfc.ofSteps]
    have arrived : IpNativeRoutedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s'
        (l ++ [ev, age]) (h ++ .below b :: answer a) { st with q := qa } :=
      { atSt with runs := runs, inv := agedInv, kept := kept
                  clean6 := atSt.clean6.of_same_routes (by rw [agedEq])
                  v6_entries := by rw [agedEq]; exact atSt.v6_entries
                  aged := by rw [agedEq]; exact clock.symm
                  now_eq := by
                    rw [clock, show l ++ [ev, age] = (l ++ [ev]) ++ [age] by simp,
                      IpLayerTop.latest_append, IpLayerTop.latest_append,
                      latest_singleton_some _ _ t rfl, latest_singleton_some _ _ t rfl, ← atSt.now_eq]
                    omega }
    have atTime : r.At t [ev, age] := by
      intro x mem tx timestamp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl <;> (change some t = some tx at timestamp; exact (Option.some.inj timestamp).symm)
    have hands : Hands RfcFormIpReading.ipBack b a := by
      rcases outcome with ⟨rfl, _⟩ | ⟨_, rfl, _, _⟩ <;> trivial
    refine ⟨a, s', ran, hands, Or.inl ⟨[ev, age], fun _ => ⟨c, e4, e6, r4, r6, _, arrived⟩, atTime,
      ipNativeRouted_onTime_of_runs atSt.runsInit (fun k r0 hm _ => atSt.inv.sound k r0 hm)
        runsInit agedInv.heldNone (fun f hf => by rw [← mtu]; exact agedInv.owedWire f hf) atTime,
      ?_, ?_⟩⟩
    · intro held
      rcases outcome with ⟨rfl, _⟩ | ⟨_, rfl, _, _⟩ <;> cases held
    · intro u hu why back
      rcases outcome with ⟨rfl, _⟩ | ⟨up, eq, _, pr, err, isError⟩
      · cases hu
      · have sameUp : up = u := by rw [eq] at hu; exact layer.Arrival.Up.inj hu
        subst u
        rw [isError] at back
        rcases back with rfl | ⟨_, _, impossible, _⟩
        · exact ipNativeRoutedAt_refused_icmp_error now pr err arrived
        · cases impossible

end StackGlue.Poll
