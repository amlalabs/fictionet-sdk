import IpLayer.Top.Rfc.NoticeReconfig
import IpLayer.Top.Rfc.IpReadingBridge
import IpLayer.Step.DropTo
import IpLayer.Lemmas.SpecFields.HostStep
import IpLayer.Effect.Apply6

/-! # The link's notices of a failed frame, an unresolved next hop, and its parameters

Each meets `Machines.Calls.MeetsRfc`'s `arrive` clause (`IpArrives`): a frame the link could not
send (`notice_failure`), a next hop it could not resolve (`notice_unreachable`), and its
parameters (`notice_parameters`): the IPv6 link MTU, and a default router; a new router
reconfigures IP (`reconfigured_arrives`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerReassemble
open IpLayerSend IpLayerV4 IpLayerV6
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
open scoped Classical

/-- A frame the link could not send (`IpInput::Failure`). -/
theorem notice_failure (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (H : Whole.Hosts)
    (c₀ : Config) (e4 : List Cidr4) (g4 : List U32) (g6 : List U128) {ct : Whole.State → Prop}
    (hH : HostsOf H c₀ e4 g4 g6) {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {l : List Whole.Ev}
    {h : List IpEv} (now : U64) (f : fictionet_interface_packets.LinkFailure)
    (hrel : IpRelHosts mem H c₀ e4 g4 g6 ct s l h) :
    IpArrives mem H c₀ e4 g4 g6 ct s l h now (.Packet (.Failure f)) := by
  obtain ⟨c, e6, hc, q, hrq⟩ := hrel
  have timed : IpLayerRuns.Timed H := hostsOf_timed hH
  have hrun := hrq.runsInit
  have hinv := hrq.inv
  have hinv6 := hrq.v6_entries
  have hkept := hrq.kept
  have hnow_eq := hrq.now_eq
  unfold IpArrives
  let f' : StackBoundary.LinkFailure :=
    { ipv6 := match f.destination with | .V6 _ => true | .V4 _ => false
      source := RfcFormIpReading.ipAddrOf f.source
      destination := RfcFormIpReading.ipAddrOf f.destination
      tos := f.tos.val
      nextHop := RfcFormIpReading.ipAddrOf f.next_hop }
  have hstep : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q (.linkFailure f') q :=
    ⟨q.paths, Or.inl rfl, rfl⟩
  obtain ⟨hrun'C, hrun'CH⟩ := hrq.snoc hstep (by not_reconfig)
  have hrun' := runs_start_imp (fun _ h => h.1) hrun'C
  have hkept' := kept_step (xs := .below (.Packet (.Failure f)) :: Machines.Calls.answer .Done) hrun' hkept
    (by simp [Machines.Calls.tookBelow, Machines.Calls.answer, RfcFormIpReading.ipReading, Whole.whole, Machines.Rfc.ofSteps, f']; rfl)
    (by simp [Machines.Calls.tookAbove, Machines.Calls.answer, Whole.whole, Machines.Rfc.ofSteps])
    (by simp [Machines.Calls.ups, Machines.Calls.answer, Whole.whole, Machines.Rfc.ofSteps])
    (by simp [Machines.Calls.downs, Machines.Calls.answer, Whole.whole, Machines.Rfc.ofSteps])
  refine ⟨.Done, s, (by
    show Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive mem s now (.Packet (.Failure f)) = ok (.Done, s)
    unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive
    rw [call_time_eq, bind_ok]), trivial, Or.inl ⟨[.linkFailure f'],
    fun _ => ⟨c, e6, hc, q, { runs := hrun'C, host := hrun'CH, inv := hinv, v6_entries := hinv6, kept := hkept', now_eq := ?_, aged := hrq.aged }⟩,
    (fun x hx _ ht' => by simp only [List.mem_singleton] at hx; subst hx; cases ht'),
    (onTime_of_runs mem H timed c e4 e6 g4 g6 s s l _ q q hrun hinv (by assumption) hrun' hinv _
        (fun x hx _ ht' => by simp only [List.mem_singleton] at hx; subst hx; cases ht')),
    (fun h => by cases h), (fun _ h => by cases h)⟩⟩
  rw [latest_append, latest_singleton_none _ _ rfl, ← hnow_eq]; simp

/-- A next hop the link could not resolve (`ToIp::Unreachable`). -/
theorem notice_unreachable (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (H : Whole.Hosts)
    (c₀ : Config) (e4 : List Cidr4) (g4 : List U32) (g6 : List U128) {ct : Whole.State → Prop}
    (hH : HostsOf H c₀ e4 g4 g6) {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {l : List Whole.Ev}
    {h : List IpEv} (now : U64) (u_ : fictionet_interface_packets.AddressUnreachable (Slice U8))
    (hrel : IpRelHosts mem H c₀ e4 g4 g6 ct s l h) :
    IpArrives mem H c₀ e4 g4 g6 ct s l h now (.Unreachable u_) := by
  obtain ⟨c, e6, hc, q, hrq⟩ := hrel
  have timed : IpLayerRuns.Timed H := hostsOf_timed hH
  set m := Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused mem
  have hrun := hrq.runsInit
  have hinv := hrq.inv
  have hinv6 := hrq.v6_entries
  have hkept := hrq.kept
  have hnow_eq := hrq.now_eq
  unfold IpArrives
  obtain ⟨s1, hunr, hnow1, hinv1⟩ :=
    IpLayerDropTo.unreachable_spec mem c e4 e6 g4 g6 s q hinv u_.next_hop u_.resolution
  obtain ⟨s', hlower, hhost, hinv'⟩ := ipInv_lower_progress hinv1
  have hnow' : s'.host.now = s.host.now := by rw [hhost]; exact hnow1
  have hfil : q.owed.filter (IpLayerDropTo.Keep u_.next_hop) =
      q.owed.filter (fun f => decide (f.nextHop ≠ RfcFormIpReading.ipAddrOf u_.next_hop)) := by
    rw [ipAddrOf_eq]; rfl
  have hstep : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q
      (.linkUnreachable (RfcFormIpReading.ipAddrOf u_.next_hop))
      { q with owed := q.owed.filter (IpLayerDropTo.Keep u_.next_hop) } := by
    show _ = _
    exact congrArg (fun o => ({ q with owed := o } : Whole.State)) hfil
  obtain ⟨hrun'C, hrun'CH⟩ := hrq.snoc hstep (by not_reconfig)
  have hrun' := runs_start_imp (fun _ h => h.1) hrun'C
  have harr : m.arrive s now (.Unreachable u_) = ok (.Done, s') := by
    show Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive mem s now (.Unreachable u_) = ok (.Done, s')
    unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive
    rw [call_time_eq, bind_ok]
    change (do
      let s1 ← Ip.unreachable mem s u_.next_hop u_.resolution
      let s2 ← Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.lower_progress mem s1
      ok (fictionet_core.layer.Arrival.Done, s2)) = _
    rw [hunr, bind_tc_ok, hlower, bind_tc_ok]
  refine ⟨.Done, s', harr, trivial, Or.inl ⟨[.linkUnreachable (RfcFormIpReading.ipAddrOf u_.next_hop)],
    fun _ => ⟨c, e6, hc, _, { aged := by show q.aged = s'.host.now.val; rw [hnow']; exact hrq.aged, runs := hrun'C, host := hrun'CH, inv := hinv', v6_entries := hinv6, kept := ?_, now_eq := ?_ }⟩,
    (fun x hx _ ht' => by simp only [List.mem_singleton] at hx; subst hx; cases ht'),
    (onTime_of_runs mem H timed c e4 e6 g4 g6 s s' l _ q _ hrun hinv (by assumption) hrun' hinv' _
        (fun x hx _ ht' => by simp only [List.mem_singleton] at hx; subst hx; cases ht')),
    (fun h => by cases h), (fun _ h => by cases h)⟩⟩
  · exact kept_step hrun' hkept
      (by simp [Machines.Calls.tookBelow, Machines.Calls.answer, RfcFormIpReading.ipReading, Whole.whole, Machines.Rfc.ofSteps])
      (by simp [Machines.Calls.tookAbove, Machines.Calls.answer, Whole.whole, Machines.Rfc.ofSteps])
      (by simp [Machines.Calls.ups, Machines.Calls.answer, Whole.whole, Machines.Rfc.ofSteps])
      (by simp [Machines.Calls.downs, Machines.Calls.answer, Whole.whole, Machines.Rfc.ofSteps])
  · rw [hnow', latest_append, latest_singleton_none _ _ rfl, ← hnow_eq]; simp

/-- The link's parameters (`ToIp::Parameters`, RFC 4861 6.3.4, 6.3.6). -/
theorem notice_parameters (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (H : Whole.Hosts)
    (c₀ : Config) (e4 : List Cidr4) (g4 : List U32) (g6 : List U128) {ct : Whole.State → Prop}
    (hH : HostsOf H c₀ e4 g4 g6) {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {l : List Whole.Ev}
    {h : List IpEv} (now : U64) (p_ : fictionet_interface_packets.LinkParameters)
    (hrel : IpRelHosts mem H c₀ e4 g4 g6 ct s l h) :
    IpArrives mem H c₀ e4 g4 g6 ct s l h now (.Parameters p_) := by
  obtain ⟨c, e6, hc, q, hrq⟩ := hrel
  have timed : IpLayerRuns.Timed H := hostsOf_timed hH
  set m := Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused mem
  have hHq := hrq.host
  have hrunC := hrq.runs
  have hrun := hrq.runsInit
  have hinv := hrq.inv
  have hinv6 := hrq.v6_entries
  have hkept := hrq.kept
  have hnow_eq := hrq.now_eq
  unfold IpArrives
  obtain ⟨host, q', hlp⟩ := link_parameters_inv mem c e4 e6 g4 g6 s q hinv p_
  have native := hlp.run
  have hnow1 := hlp.now_eq
  have hstep := hlp.step
  have hinv1 := hlp.inv
  have hq'six : q'.six = q.six := Whole.step_six hstep
  by_cases hsame : host.six.router = p_.router
  · -- The link names the router it named before: `router6` changes nothing.
    have hr6 : Ip.router6 mem { s with host := host } (callNow now) p_.router = ok { s with host := host } := by
      unfold Ip.router6
      simp [hsame]
    obtain ⟨s', hlower, hhost, hinv'⟩ := ipInv_lower_progress hinv1
    have hnow' : s'.host.now = s.host.now := by rw [hhost]; exact hnow1
    have hrouter : (RfcFormIpReading.ipLinkParametersOf p_).router = q.six.router := by
      rw [← hq'six, hinv1.six.router]
      show (if p_.router = 0#u128 then none else some (natBytes 16 p_.router.val)) = routerOf host.six.router
      rw [hsame]; rfl
    have hstepH : Whole.HostStep H ipChoices q (.linkMtu (RfcFormIpReading.ipLinkParametersOf p_)) q' :=
      Or.inl ⟨hrouter, by rw [hHq]; exact hstep⟩
    have hrun'C := Machines.Rfc.Runs.snoc hrunC hstepH
    have hrun'CH : H.now q'.six = hostOf c e4 e6 g4 g6 := by rw [hq'six]; exact hHq
    have hrun' := runs_start_imp (fun _ h => h.1) hrun'C
    have hqr : q'.reasm = q.reasm := (IpLayerRuns.step_frame hstep (fun h => h)).1
    have harr : m.arrive s now (.Parameters p_) = ok (.Done, s') := by
      show Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive mem s now (.Parameters p_) = ok (.Done, s')
      unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive
      rw [call_time_eq, bind_ok]
      change (do
        let h ← Host.link_parameters mem s.host p_
        let s1 ← Ip.router6 mem { s with host := h } (callNow now) p_.router
        let s2 ← Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.lower_progress mem s1
        ok (fictionet_core.layer.Arrival.Done, s2)) = _
      rw [native, bind_tc_ok, hr6, bind_tc_ok, hlower, bind_tc_ok]
    have hagedP' : q'.aged = s'.host.now.val := by
      rcases IpLayerRuns.step_aged hstep with hq | hq
      · rw [hq, hnow']; exact hrq.aged
      · cases hq
    refine ⟨.Done, s', harr, trivial, Or.inl ⟨[.linkMtu (RfcFormIpReading.ipLinkParametersOf p_)],
      fun _ => ⟨c, e6, hc, q', { aged := hagedP', runs := hrun'C, host := hrun'CH, inv := hinv', v6_entries := by rw [hqr]; exact hinv6, kept := ?_, now_eq := ?_ }⟩,
      (fun x hx _ ht' => by simp only [List.mem_singleton] at hx; subst hx; cases ht'),
      (onTime_of_runs mem H timed c e4 e6 g4 g6 s s' l _ q q' hrun hinv (by assumption) hrun' hinv' _
          (fun x hx _ ht' => by simp only [List.mem_singleton] at hx; subst hx; cases ht')),
      (fun h => by cases h), (fun _ h => by cases h)⟩⟩
    · exact kept_step hrun' hkept
        (by simp [Machines.Calls.tookBelow, Machines.Calls.answer, RfcFormIpReading.ipReading, Whole.whole, Machines.Rfc.ofSteps])
        (by simp [Machines.Calls.tookAbove, Machines.Calls.answer, Whole.whole, Machines.Rfc.ofSteps])
        (by simp [Machines.Calls.ups, Machines.Calls.answer, Whole.whole, Machines.Rfc.ofSteps])
        (by simp [Machines.Calls.downs, Machines.Calls.answer, Whole.whole, Machines.Rfc.ofSteps])
    · rw [hnow', latest_append, latest_singleton_none _ _ rfl, ← hnow_eq]; simp
  · -- The link names a new default router: `Ip.router6` reconfigures IP (`Ip.apply6`).
    have hne : host.six.router ≠ p_.router := hsame
    obtain ⟨s6, hs6, -, -⟩ := hinv1.addr6
    obtain ⟨s2, post⟩ := IpLayerSix.apply6_spec mem hinv1.memLaws
      { s with host := { host with six := { host.six with router := p_.router } } } (callNow now)
      hinv1.sixLen ⟨hinv1.sixFit.valid, hinv1.sixFit.limit, hinv1.sixFit.arena, hinv1.sixFit.mtu⟩
      s6 hs6 hinv1.routes6Empty hinv1.any_off q'.owed hinv1.owed hinv1.icmpCountHalf
    have hr6 : Ip.router6 mem { s with host := host } (callNow now) p_.router = ok s2 := by
      unfold Ip.router6
      have hb : (host.six.router != p_.router) = true := by simpa using hne
      simp only [hb, ↓reduceIte]
      exact post.run
    have hq1 : ({ q with linkMtu6 := linkMtuAfter (H.now q.six).mtu6 q.linkMtu6 (RfcFormIpReading.ipLinkParametersOf p_) } : Whole.State) = q' := by
      rw [hHq]; exact hstep.symm
    have hrouter : (RfcFormIpReading.ipLinkParametersOf p_).router ≠ q.six.router := by
      rw [← hq'six, hinv1.six.router]
      intro hr
      exact hne (routerOf_inj (a := p_.router) hr).symm
    have haged : q'.aged = q.aged := by
      rcases IpLayerRuns.step_aged hstep with hq | hq
      · exact hq
      · cases hq
    refine reconfigured_arrives mem H c₀ e4 g4 g6 hH hc hrq { s with host := host } q' hinv1 hnow1 haged
      (IpLayerRuns.step_frame hstep (fun h => h)).1 { host.six with router := p_.router } rfl rfl
      { q'.six with router := (RfcFormIpReading.ipLinkParametersOf p_).router }
      hinv1.six.configured hinv1.six.gateway rfl (.linkMtu (RfcFormIpReading.ipLinkParametersOf p_))
      (fun q'' hr => Or.inr ⟨hrouter, by rw [hq1, ← hq'six]; exact hr⟩) rfl
      (by simp [Machines.Calls.tookBelow, Machines.Calls.answer, RfcFormIpReading.ipReading, Whole.whole, Machines.Rfc.ofSteps])
      (by simp [Machines.Calls.tookAbove, Machines.Calls.answer, Whole.whole, Machines.Rfc.ofSteps])
      (by simp [Machines.Calls.ups, Machines.Calls.answer, Whole.whole, Machines.Rfc.ofSteps])
      (by simp [Machines.Calls.downs, Machines.Calls.answer, Whole.whole, Machines.Rfc.ofSteps])
      s2 post (fun s3 hl => ?_)
    show Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive mem s now (.Parameters p_) = ok (.Done, s3)
    unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive
    rw [call_time_eq, bind_ok]
    change (do
      let h ← Host.link_parameters mem s.host p_
      let s1 ← Ip.router6 mem { s with host := h } (callNow now) p_.router
      let s2 ← Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.lower_progress mem s1
      ok (fictionet_core.layer.Arrival.Done, s2)) = _
    rw [native, bind_tc_ok, hr6, bind_tc_ok, hl, bind_tc_ok]

end IpLayerTop
