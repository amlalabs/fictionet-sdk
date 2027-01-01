import IpLayer.Lemmas.SpecFields.WholeAnyIds4
import IpLayer.Top.Rfc.NoticeDoneReconfig
import IpLayer.Top.Rfc.NoticeReconfig
import IpLayer.Effect.Apply6
import IpLayer.Effect.Router6
import IpLayer.Lemmas.SpecFields.HostStep

/-! # The link's parameters naming a new default router, exactly (`notice_parameters_new_done`)

`notice_parameters_new_done`: the link's parameters naming a default router other than the one it
named before (`ToIp::Parameters`, RFC 4861 6.3.4, 6.3.6): IP answers `Done` and the RFC host takes
exactly `linkMtu` of the parameters (`NoticeDone`). IP's IPv6 link MTU follows the parameters
(`Host::link_parameters`), its table names the new router, and `Ip::router6` reconfigures IP from
it with `Ip::apply6` (`Apply6Post`: the addresses the link reported unique held, the preferred
ones before the deprecated ones, the new IPv6 gateway, the owed messages revalidated); the RFC
state becomes exactly the reconfigured one for the new router (`reconfigured_done`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerReassemble
open IpLayerSend IpLayerV4 IpLayerV6
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- The link's parameters naming a new default router, exactly. With `q1` the RFC state with the
IPv6 link MTU the parameters give, and `six1` IP's table naming the new router: IP's host after
`Host::link_parameters` is `host` (the old one but for the IPv6 link MTU and payload limit),
`Ip::apply6` reconfigures IP from `six1` to `s2`, IP answers `Done` with `s2` but for the deferral,
and the RFC state is exactly `q1` reconfigured for the new router. -/
theorem notice_parameters_new_done (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (H : Whole.Hosts)
    (c₀ : Config) (e4 : List Cidr4) (g4 : List U32) (g6 : List U128) {ct : Whole.State → Prop}
    (hH : HostsOf H c₀ e4 g4 g6) {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {l : List Whole.Ev}
    {h : List IpEv} {c : Config} {e6 : Addresses6} (hc : GatewayOf c₀ c) {q : Whole.State}
    (hrq : IpRelAt mem H c e4 e6 g4 g6 ct (V6ZeroStored (protocolConfig6 (hostOf c e4 e6 g4 g6))) s l h q)
    (now : U64) (p_ : fictionet_interface_packets.LinkParameters) (hnew : p_.router ≠ s.host.six.router) :
    let q1 : Whole.State :=
      { q with linkMtu6 := linkMtuAfter c.mtu.val q.linkMtu6 (RfcFormIpReading.ipLinkParametersOf p_) }
    let v : Whole.Six := { q.six with router := (RfcFormIpReading.ipLinkParametersOf p_).router }
    let six1 : Configured6 := { s.host.six with router := p_.router }
    ∃ (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (s2 s' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6),
      Host.link_parameters mem s.host p_ = ok host ∧
      host = { s.host with link_mtu6 := host.link_mtu6, payload_max := (s.host.payload_max.1, host.payload_max.2) } ∧
      IpLayerSix.Apply6Post mem { s with host := { host with six := six1 } } (callNow now) q.owed s2 ∧
      NoticeDone mem H { c with gateway6 := IpLayerSix.gatewayOf six1 } e4
        ⟨IpLayerSix.assignedFrom six1 0, IpLayerHost.configuredCidrs six1, IpLayerHost.duplicateCidrs six1⟩ g4 g6 ct s l h now (.Parameters p_)
        (.linkMtu (RfcFormIpReading.ipLinkParametersOf p_)) s'
        { q1 with
          six := { v with held := v.assigned }
          paths := { q1.paths with routes := q1.paths.routes.filter (fun e => !e.key.ipv6) }
          owed := IpLayerTop.recheckAll
            (IpLayerDropTo.revalidate_frame6 (IpLayerSix.gatewayOf six1)
              ⟨IpLayerSix.assignedFrom six1 0, IpLayerHost.configuredCidrs six1, IpLayerHost.duplicateCidrs six1⟩) q1.owed } ∧
      s' = { s2 with deferred_at := s'.deferred_at, retry := s'.retry } := by
  intro q1 v six1
  have hinv := hrq.inv
  obtain ⟨host, q', hlp⟩ := link_parameters_inv mem c e4 e6 g4 g6 s q hinv p_
  have native := hlp.run
  have hnow1 := hlp.now_eq
  have hstep := hlp.step
  have hinv1 := hlp.inv
  have hq'six : q'.six = q.six := Whole.step_six hstep
  have hq' : q' = q1 := by
    simpa only [Whole.Step, IpLayerHost.hostOf_mtu6] using hstep
  obtain ⟨lo, hi⟩ := hostOf_mtu4_ge_576 hinv.cfgOk
  obtain ⟨host2, run2, fields⟩ := host_link_parameters_spec mem s.host p_
    (by rw [hinv.cfgEq]; omega) (by rw [hinv.cfgEq]; exact hi)
  have hh : host2 = host := by
    rw [native, ok.injEq] at run2
    exact run2.symm
  subst hh
  have hhost2 : host2 =
      { s.host with link_mtu6 := host2.link_mtu6, payload_max := (s.host.payload_max.1, host2.payload_max.2) } := by
    by_cases valid : 1280 ≤ p_.link_mtu.val
    · obtain ⟨-, -, shape⟩ := ite_eq_left valid ▸ fields
      rw [shape]
    · have same : host2 = s.host := by simpa only [ite_eq_right valid] using fields
      rw [same]
  have hsix : host2.six = s.host.six := by rw [hhost2]
  have hne : host2.six.router ≠ p_.router := by rw [hsix]; exact fun e => hnew e.symm
  obtain ⟨s6, hs6, -, -⟩ := hinv1.addr6
  obtain ⟨s2, post⟩ := IpLayerSix.apply6_spec mem hinv1.memLaws
    { s with host := { host2 with six := { host2.six with router := p_.router } } } (callNow now)
    hinv1.sixLen ⟨hinv1.sixFit.valid, hinv1.sixFit.limit, hinv1.sixFit.arena, hinv1.sixFit.mtu⟩
    s6 hs6 hinv1.routes6Empty q'.owed hinv1.owed hinv1.icmpCountHalf
  have hr6 : Ip.router6 mem { s with host := host2 } (callNow now) p_.router = ok s2 :=
    (IpLayerSix.router6_new hne).trans post.run
  have hq1 : ({ q with linkMtu6 := linkMtuAfter (H.now q).mtu6 q.linkMtu6 (RfcFormIpReading.ipLinkParametersOf p_) } : Whole.State) = q' := by
    rw [hrq.host.now]; exact hstep.symm
  have hrouter : (RfcFormIpReading.ipLinkParametersOf p_).router ≠ q.six.router := by
    rw [← hq'six, hinv1.six.router]
    intro hr
    exact hne (routerOf_inj (a := p_.router) hr).symm
  have haged : q'.aged = q.aged := by
    rcases IpLayerRuns.step_aged hstep with hq | hq
    · exact hq
    · cases hq
  obtain ⟨s', done, shape⟩ := reconfigured_done mem H c₀ e4 g4 g6 hH (now := now) (b := .Parameters p_) hc hrq
    { s with host := host2 } q'
    hinv1 hnow1 hlp.ident4_eq haged (IpLayerRuns.step_frame hstep (fun h => h)).1
    (by rw [← hq1]) { host2.six with router := p_.router } rfl rfl
    { q'.six with router := (RfcFormIpReading.ipLinkParametersOf p_).router }
    hinv1.six.configured hinv1.six.gateway rfl (.linkMtu (RfcFormIpReading.ipLinkParametersOf p_))
    (fun q'' hr => Or.inr ⟨hrouter, by rw [hq1, ← hq'six]; exact hr⟩) rfl
    (by simp [Machines.Calls.tookBelow, Machines.Calls.answer, RfcFormIpReading.ipReading, Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps])
    (by simp [Machines.Calls.tookAbove, Machines.Calls.answer, Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps])
    (by simp [Machines.Calls.ups, Machines.Calls.answer, Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps])
    (by simp [Machines.Calls.downs, Machines.Calls.answer, Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps])
    s2 post (fun s3 hl => by
      show Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32LeadingFrameU32SendRefusalOptionRefused.arrive mem s now (.Parameters p_) = ok (.Done, s3)
      unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32LeadingFrameU32SendRefusalOptionRefused.arrive
      rw [call_time_eq, bind_ok]
      change (do
        let h ← Host.link_parameters mem s.host p_
        let s1 ← Ip.router6 mem { s with host := h } (callNow now) p_.router
        let s2 ← Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.lower_progress mem s1
        ok (fictionet_core.layer.Arrival.Done, s2)) = _
      rw [native, bind_tc_ok, hr6, bind_tc_ok, hl, bind_tc_ok])
  have hsix1 : ({ host2.six with router := p_.router } : Configured6) = six1 := by
    show ({ host2.six with router := p_.router } : Configured6) = { s.host.six with router := p_.router }
    rw [hsix]
  rw [hsix1] at done post
  subst hq'
  refine ⟨host2, s2, s', native, hhost2, post, ?_, shape⟩
  have hv : ({ q1.six with router := (RfcFormIpReading.ipLinkParametersOf p_).router } : Whole.Six) = v := rfl
  rw [hv] at done
  exact done

end IpLayerTop
