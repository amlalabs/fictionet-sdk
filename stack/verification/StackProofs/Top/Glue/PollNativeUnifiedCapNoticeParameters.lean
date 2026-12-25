import StackProofs.Top.Glue.PollNativeUnifiedCapNotices

/-! The link parameters notice (`ToIp.Parameters`) on the unified native IP relation,
for every device MTU from 68 to 65535 and any installed static routes. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerV6 IpLayerReassemble
open IpLayerSix IpLayerDropTo IpLayerReconfig
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

private theorem arrive_parameters
    {s s1 s2 : StackDriven.IpState R MB} {host} (now : U64) (p_ : fictionet_interface_packets.LinkParameters)
    (params : Host.link_parameters (ipMem R MB) s.host p_ = ok host)
    (router : Ip.router6 (ipMem R MB) { s with host := host } (callNow now) p_.router = ok s1)
    (lower : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.lower_progress (ipMem R MB) s1 = ok s2) :
    (ipTakes R MB).arrive s now (.Parameters p_) = ok (.Done, s2) := by
  dsimp only [ipTakes]
  unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive
  rw [call_time_eq, bind_ok]
  change (do let h0 ← Host.link_parameters (ipMem R MB) s.host p_
             let s1 ← Ip.router6 (ipMem R MB) { s with host := h0 } (callNow now) p_.router
             let s2 ← Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.lower_progress (ipMem R MB) s1
             ok (fictionet_core.layer.Arrival.Done, s2)) = _
  rw [params, bind_tc_ok, router, bind_tc_ok, lower, bind_tc_ok]

/-- Quiet-tail link parameters on the unified relation. -/
theorem ipNativeUnifiedRel_notice_parameters_quiet
    {c₀ e4₀ g4 g6 six₀ ctor l₀ s l h}
    (now : U64) (p_ : fictionet_interface_packets.LinkParameters)
    (rel : IpQuietFrom (IpNativeUnifiedRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor) l₀ s l h) :
    IpNativeUnifiedArrivesQuiet c₀ e4₀ g4 g6 six₀ ctor l₀ s l h now (.Parameters p_) := by
  obtain ⟨⟨c, e4, e6, r4, r6, st, atSt⟩, htail⟩ := rel
  obtain ⟨host, params, hnow1, hsix1, hredir1, hlim1, inv1⟩ := atSt.inv.link_parameters p_
  let seen := RfcFormIpReading.ipLinkParametersOf p_
  let q' := { st.q with linkMtu6 := linkMtuAfter c.mtu.val st.q.linkMtu6 seen }
  by_cases same : host.six.router = p_.router
  · have router : Ip.router6 (ipMem R MB) { s with host := host } (callNow now) p_.router =
        ok { s with host := host } := by
      unfold Ip.router6; simp [same]
    obtain ⟨s', lower, hhost, inv'⟩ := inv1.lower_progress
    have hnow' : s'.host.now = s.host.now := by rw [hhost]; exact hnow1
    have seenRouter : seen.router = st.q.six.router := by
      rw [inv1.six.router]
      show (if p_.router = 0#u128 then none else some (natBytes 16 p_.router.val)) = routerOf host.six.router
      rw [same]; rfl
    have step : IpNativeRoutedStep c₀ st (.evolved (.normal (.linkMtu seen))) { st with q := q' } :=
      ⟨⟨⟨id, q', .quietHost (Or.inl ⟨seenRouter, by
        dsimp only [q']
        rw [show (st.hosts c₀).now st.q = hostOf c e4 e6 st.groups4 st.groups6 from atSt.hostConfig_eq, hostOf_mtu6]⟩), rfl⟩, rfl⟩, IpEvolvedEv.noEnd4 rfl⟩
    have runs := atSt.runs.snoc step
    exact atSt.notice_arrives_quiet (ev := .evolved (.normal (.linkMtu seen))) htail (ipEvQuiet_of_normal _) rfl
      (arrive_parameters now p_ params router lower)
      (st' := { st with q := q' }) { atSt with
        places := atSt.places.kept (by rw [hhost]; exact hlim1)
        runs := runs
        inv := inv'
        noStale4 := by rw [hhost]; show r4 = [] ∨ NoStaleRoute4 (redirOf host) _; rw [hredir1]; exact atSt.noStale4
        lt1280NoV6 := fun low => by
          rw [hhost]; show assignedFrom host.six 0 = []; rw [hsix1]; exact atSt.lt1280NoV6 low
        kept := kept_native_routed_append (runs_start_imp (fun _ hi =>
            ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, trivial⟩) runs) atSt.kept
          rfl rfl .nil .nil
        control := atSt.control.step step
        left := atSt.left.append (by simp)
        noRedirect := atSt.noRedirect_after (by rw [hhost]; exact hredir1.trans)
        hops := atSt.hops_step step
        errors := atSt.errors_after (SameFitted.of (IpLayerTop.arrive_reads StackDriven.ipMem_laws (arrive_parameters now p_ params router lower))).limit4_eq
        now_eq := by rw [hnow', IpLayerTop.latest_append, latest_singleton_none _ _ rfl, ← atSt.now_eq, Nat.max_zero]
        aged := by rw [hnow']; exact atSt.aged }
  · let six1 : Configured6 := { host.six with router := p_.router }
    have low : c₀.mtu.val < 1280 → assignedFrom six1 0 = [] := fun lt => by
      show assignedFrom host.six 0 = []
      rw [hsix1]; exact atSt.lt1280NoV6 lt
    have mtuOk : installedAssigned6 { s with host := host } six1 ≠ [] → 1280 ≤ c.mtu.val := fun held => by
      by_contra lt
      rw [atSt.mtu_eq_base] at lt
      exact held (by unfold installedAssigned6; rw [low (by omega)]; exact List.take_nil)
    obtain ⟨s2, post⟩ := apply6_static_trunc_spec
      { s with host := { host with six := six1 } } (callNow now) r6
      inv1.shadowRouted.memLaws inv1.sixLen inv1.sixValid inv1.shadowRouted.routes6Take
      q'.owed inv1.shadowRouted.owed inv1.shadowRouted.icmpCountHalf
    have router : Ip.router6 (ipMem R MB) { s with host := host } (callNow now) p_.router = ok s2 := by
      unfold Ip.router6
      have changed : (host.six.router != p_.router) = true := by simpa using same
      simp only [changed, ↓reduceIte]; exact post.run
    exact atSt.reconfig6_arrives_quiet htail { s with host := host } q' inv1 hnow1 rfl rfl hredir1 rfl six1 rfl rfl
      mtuOk low { st.q.six with router := seen.router } inv1.six.configured inv1.six.gateway rfl (.linkMtu seen)
      rfl hlim1
      (Or.inl ⟨seen, rfl, by dsimp only [q']; rw [atSt.hostConfig_eq, hostOf_mtu6]⟩)
      rfl s2 post (fun _ _ _ => router_differs inv1.six.router same) (fun _ lower => arrive_parameters now p_ params router lower)

/-- Link parameters on the unified relation. With an unchanged router only the IPv6
link MTU changes; a new router runs `Ip.apply6`. Below 1280 no IPv6 address is
assigned, so no MTU premise is needed. -/
theorem ipNativeUnifiedRel_notice_parameters
    {c₀ e4₀ g4 g6 six₀ ctor s l h}
    (now : U64) (p_ : fictionet_interface_packets.LinkParameters)
    (rel : IpNativeUnifiedRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor s l h) :
    IpNativeUnifiedArrives c₀ e4₀ g4 g6 six₀ ctor s l h now (.Parameters p_) :=
  (ipNativeUnifiedRel_notice_parameters_quiet (l₀ := l) now p_ ⟨rel, .refl⟩).imp (·.1)

#print axioms ipNativeUnifiedRel_notice_parameters_quiet
#print axioms ipNativeUnifiedRel_notice_parameters

end StackGlue.Poll
