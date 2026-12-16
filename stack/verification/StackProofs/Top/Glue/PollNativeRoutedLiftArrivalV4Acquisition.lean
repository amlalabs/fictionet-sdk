import StackProofs.Top.Glue.PollNativeRoutedLiftArrivalV4Whole

/-! Whole IPv4 native arrival also covers the on-link acquisition receiver. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerReassemble
open IpLayerV4
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)
open scoped Classical

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- Route actual unaddressed IPv4 acquisition, including native delivery
and its protocol or port refusal, at every supported native MTU. -/
theorem ipNativeRoutedAt_arrive_v4_acquiring_or_drop
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB} {l : List IpNativeRoutedEv} {h : List IpEv} {st : IpEvolvedState}
    (now : U64) (p : Slice U8) (link : fictionet_interface_packets.LinkCast)
    (atSt : IpNativeRoutedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (unaddressed : ¬ Addressed4 (hostOf c e4 e6 st.groups4 st.groups6) (wire p.val) (castOf link)) :
    IpNativeRoutedArrives c₀ e4₀ g4 g6 six₀ ctor s l h now (.Packet (.Ipv4 p link)) := by
  obtain ⟨parsed, taken, info⟩ := ok_of_spec (taken_ingress_spec p)
  cases parsed with
  | none => exact ipNativeRoutedAt_arrive_v4_malformed now p link atSt taken
  | some header =>
    let r := ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀
    have mtu : c.mtu = c₀.mtu := by rw [atSt.cfgBase]
    have cfg1280 := atSt.inv.cfgOk.toConfigOkWithMtu1280
    obtain ⟨s4, hs4, hs4le, hs4eq⟩ := atSt.inv.addr4
    obtain ⟨hwf, _, _, _, _, _, _, _, _, _, _, _, _, hsrc, hdst⟩ := info.left
    obtain ⟨ac, hac, hac_eq⟩ := ok_of_spec
      (addressed4_spec (ipMem R MB) { c with mtu := 1280#usize } e4 e6 st.groups4 st.groups6 cfg1280 s.host s4 hs4 hs4le hs4eq
        atSt.inv.groups4Len atSt.inv.groups4Take (by rw [atSt.inv.cfgEq]; exact atSt.inv.anyIpOff)
        (by rw [atSt.inv.cfgEq]) header.source header.destination link)
    have haddr_iff := addressed4_iff_spec { c with mtu := 1280#usize } e4 e6 st.groups4 st.groups6 cfg1280
      (wire p.val) hwf.1 header.source header.destination hsrc hdst link
    rw [← hac_eq] at haddr_iff
    have hac_not : ac = .Not := by
      by_contra hne
      exact unaddressed ((hostOf_with_mtu_addressed4 c 1280#usize e4 e6 st.groups4 st.groups6 (wire p.val) (castOf link)).mp
        (haddr_iff.1.mp hne))
    obtain ⟨a, out, arrival⟩ := unaddressed4_arrive_spec (ipMem R MB) s header st.q c e4 e6 st.groups4 st.groups6
      s4 hs4 hs4le hs4eq (by rw [atSt.inv.cfgEq]) atSt.inv.acquiring4
      (callNow now) link p taken (hac_not ▸ hac) unaddressed
    have ran : (ipTakes R MB).arrive s now (.Packet (.Ipv4 p link)) = ok (a, s) := by
      dsimp only [ipTakes]
      unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive
      rw [call_time_eq, bind_ok]; exact arrival.run
    let ev : IpNativeRoutedEv := .evolved (.normal (.recv4 (wire p.val) (castOf link) out))
    have runs : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpNativeRoutedStep c₀)
        (l ++ [ev]) st := by
      refine atSt.runs.snoc ⟨st.q, (Whole.hostStep_iff (by simp [Whole.Ev.Reconfig])).2 ?_, rfl⟩
      change Whole.Step (st.hostConfig c₀) ipChoices st.q _ st.q
      rw [atSt.hostConfig_eq]
      exact arrival.step
    have runsInit : IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ (l ++ [ev]) st :=
      runs_start_imp (fun _ hi => ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, trivial⟩) runs
    have upRead : List.Forall₂ RfcFormIpReading.ipReading.up
        (ups ((.below (.Packet (.Ipv4 p link)) :: answer a) : List IpEv)) ([ev].flatMap (ipNativeRoutedUp c₀)) := by
      rcases arrival.outcome with ⟨rfl, rfl⟩ | ⟨u, rfl, readUp, _⟩
      · exact .nil
      · cases out with
        | none => cases u with | Upward up => cases up <;> exact False.elim readUp | _ => exact False.elim readUp
        | transport _ _ => exact .cons (readUp4_to_reading _ _ readUp) .nil
        | error _ _ => exact .cons (readUp4_to_reading _ _ readUp) .nil
    have kept : Kept r RfcFormIpReading.ipReading (l ++ [ev])
        (h ++ .below (.Packet (.Ipv4 p link)) :: answer a) :=
      kept_native_routed_append runsInit atSt.kept
        (by cases a <;> simp [ipNativeRoutedBelow, ipEvolvedBelow, ev, tookBelow, answer, RfcFormIpReading.ipReading,
          Whole.whole, Machines.Rfc.ofSteps, ipWire_eq_ev, ipCastOf_eq_ev])
        (by cases a <;> simp [ipNativeRoutedAbove, ipEvolvedAbove, ev, tookAbove, answer, Whole.whole, Machines.Rfc.ofSteps])
        upRead
        (by rcases arrival.outcome with ⟨rfl, _⟩ | ⟨_, rfl, _, _⟩ <;>
          simp [ipNativeRoutedDown, ipEvolvedDown, ev, downs, answer, Whole.whole, Machines.Rfc.ofSteps])
    have arrived : IpNativeRoutedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s (l ++ [ev])
        (h ++ .below (.Packet (.Ipv4 p link)) :: answer a) st :=
      { atSt with
        runs := runs
        kept := kept
        now_eq := by rw [IpLayerTop.latest_append, latest_singleton_none _ _ rfl, ← atSt.now_eq, Nat.max_zero] }
    have atTime : r.At (r.clock l now) [ev] := fun x mem _ time => by
      rw [List.mem_singleton] at mem
      rw [mem] at time
      cases time
    have onTime := ipNativeRouted_onTime_of_runs atSt.runsInit (fun k r0 hm _ => atSt.inv.sound k r0 hm)
      runsInit atSt.inv.heldNone (fun f hf => by rw [← mtu]; exact atSt.inv.owedWire f hf) atTime
    have noHeld : a ≠ .Held := by
      rcases arrival.outcome with ⟨rfl, _⟩ | ⟨_, rfl, _, _⟩ <;> intro impossible <;> cases impossible
    refine ⟨a, s, ran, by cases a <;> trivial,
      Or.inl ⟨[ev], fun _ => ⟨c, e4, e6, r4, r6, st, arrived⟩, atTime, onTime, ?_, ?_⟩⟩
    · exact fun held => False.elim (noHeld held)
    · intro u up why back
      rcases arrival.outcome with ⟨done, _⟩ | ⟨native, eq, readUp, packet⟩
      · rw [done] at up
        cases up
      have sameUp : native = u := by injection eq.symm.trans up
      subst native
      cases out with
      | none =>
        cases u with | Upward out => cases out <;> exact False.elim readUp | _ => exact False.elim readUp
      | error _ _ =>
        rcases (step_recv4_facts arrival.step).receive with accepted | rejected
        · exact False.elim accepted.2.1
        · cases rejected.2
      | transport _ _ =>
        cases u with
        | ProbeDue _ _ => exact False.elim readUp
        | Upward upValue =>
          cases upValue with
          | Error _ _ => exact False.elim readUp
          | Transport proto dg =>
            obtain ⟨nonempty, version⟩ := packet proto dg rfl
            subst a
            rcases back with rfl | ⟨_, d, same, rfl⟩
            · exact ipNativeRoutedAt_refused_v4_datagram now dg .Protocol
                (.Neither (.Upward (.Transport proto dg))) arrived nonempty version rfl
                (by simp [tookAbove, RfcFormIpReading.ipReading, ipWire_eq_ev, ipCastOf_eq_ev])
            · have datagram : dg = d := by
                injection same with transport
                injection transport
              subst d
              exact ipNativeRoutedAt_refused_v4_datagram now dg .Port (.Refused ⟨dg⟩)
                arrived nonempty version rfl
                (by simp [tookAbove, RfcFormIpReading.ipReading, ipWire_eq_ev, ipCastOf_eq_ev])

/-- Every whole IPv4 packet refines routed native arrival, including the
actual IPv4 acquisition fallback and its upper refusal. -/
theorem ipNativeRoutedAt_arrive_v4_whole_full
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB} {l : List IpNativeRoutedEv} {h : List IpEv} {st : IpEvolvedState}
    (now : U64) (p : Slice U8) (link : fictionet_interface_packets.LinkCast)
    (atSt : IpNativeRoutedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (noStale : r4 = [] ∨ NoStaleRoute4 (redirOf s.host) st.q.paths)
    (clock : s.host.now.val ≤ callTime now)
    (whole : Whole4 (wire p.val)) :
    IpNativeRoutedArrives c₀ e4₀ g4 g6 six₀ ctor s l h now (.Packet (.Ipv4 p link)) := by
  classical
  by_cases addressed : Addressed4 (hostOf c e4 e6 st.groups4 st.groups6) (wire p.val) (castOf link)
  · exact ipNativeRoutedAt_arrive_v4_whole_addressed now p link atSt noStale clock whole addressed
  · exact ipNativeRoutedAt_arrive_v4_acquiring_or_drop now p link atSt addressed

end StackGlue.Poll
