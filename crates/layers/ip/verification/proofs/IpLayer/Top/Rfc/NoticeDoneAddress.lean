import IpLayer.Lemmas.SpecFields.WholeAnyIds4
import IpLayer.Top.Rfc.NoticeDoneReconfig
import IpLayer.Effect.AddressReport
import IpLayer.Effect.Apply6
import IpLayer.Lemmas.SpecFields.HostStep

/-! # The link's reports on IP's configured IPv6 addresses, exactly (`notice_address_done`)

A report of the link on a configured IPv6 address (`ToIp::Address`: unique, a duplicate, invalid,
deprecated or preferred again; RFC 4862 5.4, 5.4.5, 2, 5.5.4) is answered `Done`, and the RFC host
takes exactly `linkAddress` of the report (`NoticeDone`):
* when the report leaves what the link last reported of every configured address as it was, the
  RFC state stays exactly as it was, and IP changes nothing but which of the addresses the link
  refused and the deferral `lower_progress` may clear;
* otherwise IP's configured table becomes `six1` (the table with only the report's marks set),
  `Ip::apply6` reconfigures IP from it (`Apply6Post`: the addresses the link reported unique held,
  the preferred ones before the deprecated ones, the new IPv6 gateway, the owed messages
  revalidated), and the RFC state becomes exactly the reconfigured one (`reconfigured_done`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerReassemble
open IpLayerSend IpLayerV4 IpLayerV6
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- A report of the link leaves the configured default router as it is. -/
theorem report_gateway (v : Whole.Six) (r : StackBoundary.AddressReport) : (v.report r).gateway = v.gateway := by
  cases r <;> rfl

/-- A report of the link leaves the default router the link named as it is. -/
theorem report_router (v : Whole.Six) (r : StackBoundary.AddressReport) : (v.report r).router = v.router := by
  cases r <;> rfl

/-- The invariant does not read which addresses the link refused. -/
private theorem ipInv_with_refused {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6} {g4 : List U32} {g6 : List U128}
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q : Whole.State} (hinv : IpInv mem c e4 e6 g4 g6 s q)
    (refused : Std.Array Bool 8#usize) :
    IpInv mem c e4 e6 g4 g6
      { s with host := { s.host with six := { s.host.six with refused } } } q :=
  IpInvFrame.inv_frame hinv [.six] [] (by ip_frame_same) (by ip_frame_same)
    (by ip_frame_rest; exacts [hinv.sixLen, { hinv.six with }, { hinv.sixFit with }])

/-- What `notice_address_done` says of a report `r_`, from the related state `(s, q)`. -/
def AddressDone (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (H : Whole.Hosts)
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32) (g6 : List U128)
    (ct : Whole.State → Prop) (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (l : List Whole.Ev)
    (h : List IpEv) (q : Whole.State) (now : U64) (r_ : fictionet_interface_packets.AddressReport) : Prop :=
  let r := RfcFormIpReading.ipAddressReportOf r_
  ((q.six.report r).configured = q.six.configured →
    ∃ s', NoticeDone mem H c e4 e6 g4 g6 ct s l h now (.Address r_) (.linkAddress r) s' q ∧
      s' = { s with
        host := { s.host with six := { s.host.six with refused := s'.host.six.refused } }
        deferred_at := s'.deferred_at, retry := s'.retry }) ∧
  ((q.six.report r).configured ≠ q.six.configured →
    ∃ (six1 : Configured6) (s2 s' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6),
      six1.addresses = s.host.six.addresses ∧ six1.len = s.host.six.len ∧
      six1.gateway = s.host.six.gateway ∧ six1.router = s.host.six.router ∧
      six1.changes = s.host.six.changes ∧
      (q.six.report r).configured = IpLayerSend.configuredOf six1 ∧
      IpLayerSix.Apply6Post mem { s with host := { s.host with six := six1 } } (callNow now) q.owed s2 ∧
      NoticeDone mem H { c with gateway6 := IpLayerSix.gatewayOf six1 } e4
        ⟨IpLayerSix.assignedFrom six1 0, IpLayerHost.configuredCidrs six1, IpLayerHost.duplicateCidrs six1⟩ g4 g6 ct s l h now (.Address r_) (.linkAddress r) s'
        { q with
          six := { q.six.report r with held := (q.six.report r).assigned }
          paths := { q.paths with routes := q.paths.routes.filter (fun e => !e.key.ipv6) }
          owed := IpLayerTop.recheckAll
            (IpLayerDropTo.revalidate_frame6 (IpLayerSix.gatewayOf six1)
              ⟨IpLayerSix.assignedFrom six1 0, IpLayerHost.configuredCidrs six1, IpLayerHost.duplicateCidrs six1⟩) q.owed } ∧
      s' = { s2 with deferred_at := s'.deferred_at, retry := s'.retry })

/-- **A report of the link on a configured IPv6 address, exactly** (`ToIp::Address`): IP answers
`Done` and the RFC host takes exactly `linkAddress` of the report; when the report changes
nothing `rfc/ip` reads, the RFC state stays exactly `q` and IP changes nothing but the refused
marks and the deferral;
otherwise IP's table takes the report's marks, `Ip::apply6` reconfigures IP from it, and the RFC
state is exactly the reconfigured one (`AddressDone`). -/
theorem notice_address_done (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (H : Whole.Hosts)
    (c₀ : Config) (e4 : List Cidr4) (g4 : List U32) (g6 : List U128) {ct : Whole.State → Prop}
    (hH : HostsOf H c₀ e4 g4 g6) {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {l : List Whole.Ev}
    {h : List IpEv} {c : Config} {e6 : Addresses6} (hc : GatewayOf c₀ c) {q : Whole.State}
    (hrq : IpRelAt mem H c e4 e6 g4 g6 ct (V6ZeroStored (protocolConfig6 (hostOf c e4 e6 g4 g6))) s l h q)
    (now : U64) (r_ : fictionet_interface_packets.AddressReport) :
    AddressDone mem H c e4 e6 g4 g6 ct s l h q now r_ := by
  obtain ⟨six1, ch, haddr, hlen, hgw, hrt, hcg, hrun, reads, quiet, moved⟩ :=
    IpLayerSix.address6_report mem s (callNow now) r_ hrq.inv.sixLen
  have hconf := reads q.six hrq.inv.six.configured
  have differs : ch = true →
      (q.six.report (RfcFormIpReading.ipAddressReportOf r_)).configured ≠ q.six.configured :=
    fun changed => by rw [hconf, hrq.inv.six.configured]; exact moved changed
  have hrunI := hrq.runsInit
  have hinv := hrq.inv
  have harrive : ∀ s1 s3, Ip.address6 mem s (callNow now) r_ = ok s1 →
      Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.lower_progress mem s1 = ok s3 →
      (Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32LeadingFrameU32SendRefusalOptionRefused mem).arrive s now (.Address r_) = ok (.Done, s3) := by
    intro s1 s3 h6 hl
    show Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32LeadingFrameU32SendRefusalOptionRefused.arrive mem s now (.Address r_) = ok (.Done, s3)
    unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32LeadingFrameU32SendRefusalOptionRefused.arrive
    rw [call_time_eq, bind_ok]
    change (do
      let s1 ← Ip.address6 mem s (callNow now) r_
      let s2 ← Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.lower_progress mem s1
      ok (fictionet_core.layer.Arrival.Done, s2)) = _
    rw [h6, bind_tc_ok, hl, bind_tc_ok]
  have hbelow : [Whole.Ev.linkAddress (RfcFormIpReading.ipAddressReportOf r_)].flatMap (Whole.wholeAnyIds4 H ipChoices).below =
      Machines.Calls.tookBelow RfcFormIpReading.ipReading h
        (.below (.Address r_) :: Machines.Calls.answer .Done : List IpEv) := by
    simp [Machines.Calls.tookBelow, Machines.Calls.answer, RfcFormIpReading.ipReading, Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps]
  have habove : [Whole.Ev.linkAddress (RfcFormIpReading.ipAddressReportOf r_)].flatMap (Whole.wholeAnyIds4 H ipChoices).above =
      Machines.Calls.tookAbove RfcFormIpReading.ipReading h
        (.below (.Address r_) :: Machines.Calls.answer .Done : List IpEv) := by
    simp [Machines.Calls.tookAbove, Machines.Calls.answer, Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps]
  have hups : List.Forall₂ RfcFormIpReading.ipReading.up
      (Machines.Calls.ups (.below (.Address r_) :: Machines.Calls.answer .Done : List IpEv))
      ([Whole.Ev.linkAddress (RfcFormIpReading.ipAddressReportOf r_)].flatMap (Whole.wholeAnyIds4 H ipChoices).up) := by
    simp [Machines.Calls.ups, Machines.Calls.answer, Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps]
  have hdowns : List.Forall₂ RfcFormIpReading.ipReading.down
      (Machines.Calls.downs (.below (.Address r_) :: Machines.Calls.answer .Done : List IpEv))
      ([Whole.Ev.linkAddress (RfcFormIpReading.ipAddressReportOf r_)].flatMap (Whole.wholeAnyIds4 H ipChoices).down) := by
    simp [Machines.Calls.downs, Machines.Calls.answer, Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps]
  refine ⟨fun heq => ?_, fun hne => ?_⟩
  · -- No mark `rfc/ip` reads changes: IP is not configured again.
    have hch : ch = false := by
      cases ch
      · rfl
      · exact absurd heq (differs rfl)
    subst hch
    have hinv1 : IpInv mem c e4 e6 g4 g6 { s with host := { s.host with six := six1 } } q := by
      rw [quiet rfl]; exact ipInv_with_refused hinv _
    obtain ⟨s', hlower, hhost, hinv'⟩ := ipInv_lower_progress hinv1
    have hnow' : s'.host.now = s.host.now := by rw [hhost]
    have hstepH : Whole.HostStep H ipChoices q
        (.linkAddress (RfcFormIpReading.ipAddressReportOf r_)) q := Or.inl ⟨heq, rfl⟩
    have hrun'C := hrq.runs.snoc (Whole.hostStepAnyIds4_of_hostStep hstepH) (IpLayerId4.IdsStep.kept rfl (by rw [hhost]) hnow')
    have hrun' := hrun'C.runs
    refine ⟨s', { arrive := harrive _ s' hrun hlower, at_ := ?_, onTime := ?_, rel := ?_ },
      by rw [hhost]; exact (lower_progress_shape mem hlower).trans (by rw [quiet rfl])⟩
    · exact fun x hx _ ht' => by simp only [List.mem_singleton] at hx; subst hx; cases ht'
    · exact onTime_of_runs mem H c e4 e6 g4 g6 s s' l _ q q hrunI hinv hrq.host.now hrun' hinv' _
        (fun x hx _ ht' => by simp only [List.mem_singleton] at hx; subst hx; cases ht')
    · exact
        { aged := by rw [hnow']; exact hrq.aged
          runs := hrun'C
          host := hrq.host
          inv := hinv'
          v6_entries := hrq.v6_entries
          kept := kept_step hrun' hrq.kept hbelow habove hups hdowns
          now_eq := by rw [hnow', latest_append, latest_singleton_none _ _ rfl, ← hrq.now_eq]; simp }
  · -- A mark changes: the scan reports it, and `Ip::apply6` reconfigures IP from `six1`.
    have hch : ch = true := by
      cases ch
      · exact absurd (hconf.trans (by rw [quiet rfl]; exact hinv.six.configured.symm)) hne
      · rfl
    subst hch
    obtain ⟨s6, hs6, -, -⟩ := hinv.addr6
    have hfit : SixFit mem { s.host with six := six1 } := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · show ∀ e ∈ six1.addresses.val.take six1.len.val, _
        rw [haddr, hlen]; exact hinv.sixFit.valid
      · show six1.len.val ≤ s.host.address_limits.2.val
        rw [hlen]; exact hinv.sixFit.limit
      · intro s6' hs6'
        show six1.len.val ≤ s6'.length
        rw [hlen]; exact hinv.sixFit.arena s6' hs6'
      · show six1.len.val ≠ 0 → 1280 ≤ s.host.config.mtu.val
        rw [hlen]; exact hinv.sixFit.mtu
    obtain ⟨s2, post⟩ := IpLayerSix.apply6_spec mem hinv.memLaws
      { s with host := { s.host with six := six1 } } (callNow now)
      (by show six1.len.val ≤ 8; rw [hlen]; exact hinv.sixLen) hfit
      s6 hs6 hinv.routes6Empty q.owed hinv.owed hinv.icmpCountHalf
    have h6 : Ip.address6 mem s (callNow now) r_ = ok s2 := by
      rw [hrun]; exact post.run
    obtain ⟨s', done, shape⟩ := reconfigured_done mem H c₀ e4 g4 g6 hH hc hrq s q hinv rfl rfl rfl rfl rfl
      six1 haddr hlen _ hconf (by rw [report_gateway, hgw]; exact hinv.six.gateway)
      (by rw [report_router, hrt]; exact hinv.six.router)
      (.linkAddress (RfcFormIpReading.ipAddressReportOf r_)) (fun q'' hr => Or.inr ⟨hne, hr⟩) rfl
      hbelow habove hups hdowns s2 post (fun s3 hl => harrive s2 s3 h6 hl)
    exact ⟨six1, s2, s', haddr, hlen, hgw, hrt, hcg, hconf, post, done, shape⟩

end IpLayerTop
