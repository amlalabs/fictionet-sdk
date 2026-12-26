import IpLayer.Lemmas.SpecFields.WholeAnyIds4
import IpLayer.Top.Rfc.NoticeReconfig
import IpLayer.Effect.Address6Marks
import IpLayer.Effect.Deprecate6
import IpLayer.Lemmas.SpecFields.HostStep
import IpLayer.Effect.Apply6
import IpLayer.Lemmas.Arrive.HostMoves
import IpLayer.Lemmas.Arrive.ReportMoves
import IpLayer.Lemmas.Host.IsDirect4Loop
import IpLayer.Lemmas.Host.StaticRouteLifetime
import IpLayer.Lemmas.V6.Arrive.V6ArriveCarried
import IpLayer.Step.V4.Arrive

/-! # The link's reports on IP's configured IPv6 addresses

`notice_address`: a report (`ToIp::Address`, RFC 4862 5.4, 5.4.5, 5.5.4) meets
`Machines.Calls.MeetsRfc`'s `arrive` clause (`IpArrives`). A report that changes what the link
last reported of a configured address (unique or not, deprecated or preferred) reconfigures IP
(`reconfigured_arrives`); any other changes nothing. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerReassemble
open IpLayerSend IpLayerV4 IpLayerV6
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
open scoped Classical

/-- A report of the link on a configured IPv6 address (`ToIp::Address`). -/
theorem notice_address (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (H : Whole.Hosts)
    (c₀ : Config) (e4 : List Cidr4) (g4 : List U32) (g6 : List U128) {ct : Whole.State → Prop}
    (hH : HostsOf H c₀ e4 g4 g6) {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {l : List Whole.Ev}
    {h : List IpEv} (now : U64) (r_ : fictionet_interface_packets.AddressReport)
    (hrel : IpRelHosts mem H c₀ e4 g4 g6 ct s l h) :
    IpArrives mem H c₀ e4 g4 g6 ct s l h now (.Address r_) := by
  obtain ⟨c, e6, hc, q, hrq⟩ := hrel
  set m := Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused mem
  have hHq := hrq.host
  have hrunC := hrq.runs
  have hrun := hrq.runsInit
  have hinv := hrq.inv
  have hinv6 := hrq.v6_entries
  have hkept := hrq.kept
  have hnow_eq := hrq.now_eq
  unfold IpArrives
  cases r_ with
  | Deprecated a =>
    obtain ⟨asg, ch, hloop⟩ := IpLayerSix.deprecate6_loop_ok a true _ s.host.six false 0#usize hinv.sixLen rfl
    cases ch with
    | true =>
      -- The report changes a mark: `Ip.apply6` reconfigures IP.
      obtain ⟨hm, hch⟩ := IpLayerSix.deprecate6_loop_marks a true _ s.host.six false 0#usize hinv.sixLen rfl
        _ _ _ _ _ _ _ _ hloop
      obtain ⟨s6, hs6, -, -⟩ := hinv.addr6
      obtain ⟨s2, post⟩ := IpLayerSix.apply6_spec mem hinv.memLaws
        { s with host := { s.host with six := { s.host.six with deprecated := asg } } } (callNow now)
        hinv.sixLen ⟨hinv.sixFit.valid, hinv.sixFit.limit, hinv.sixFit.arena, hinv.sixFit.mtu⟩
        s6 hs6 hinv.routes6Empty q.owed hinv.owed hinv.icmpCountHalf
      have hmark := IpLayerSix.configuredOf_deprecated (six := s.host.six) (dep := asg) (a := a) (b := true)
        hinv.sixLen (fun j => hm j)
      have hconf : (q.six.report (RfcFormIpReading.ipAddressReportOf (.Deprecated a))).configured =
          IpLayerSend.configuredOf { s.host.six with deprecated := asg } := by
        show (q.six.configured.map fun e => if e.cidr.1 = natBytes 16 a.val then { e with deprecated := true } else e) = _
        rw [hinv.six.configured, hmark]
      have hchg : (q.six.report (RfcFormIpReading.ipAddressReportOf (.Deprecated a))).configured ≠
          q.six.configured := by
        show (q.six.configured.map fun e => if e.cidr.1 = natBytes 16 a.val then { e with deprecated := true } else e) ≠
          q.six.configured
        rw [hinv.six.configured]
        rcases hch rfl with h0 | ⟨j, -, hj, hja, hjb⟩
        · cases h0
        · exact IpLayerSix.configuredOf_deprecate_changes hinv.sixLen hj hja hjb
      refine reconfigured_arrives mem H c₀ e4 g4 g6 hH hc hrq s q hinv rfl rfl rfl rfl
        { s.host.six with deprecated := asg } rfl rfl _ hconf hinv.six.gateway hinv.six.router
        (.linkAddress (RfcFormIpReading.ipAddressReportOf (.Deprecated a)))
        (fun q'' hr => Or.inr ⟨hchg, hr⟩) rfl
        (by simp [Machines.Calls.tookBelow, Machines.Calls.answer, RfcFormIpReading.ipReading, Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps])
        (by simp [Machines.Calls.tookAbove, Machines.Calls.answer, Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps])
        (by simp [Machines.Calls.ups, Machines.Calls.answer, Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps])
        (by simp [Machines.Calls.downs, Machines.Calls.answer, Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps])
        s2 post (fun s3 hl => ?_)
      have h6 : Ip.address6 mem s (callNow now) (.Deprecated a) = ok s2 := (IpLayerSix.address6_deprecated hloop).trans post.run
      show Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive mem s now (.Address (.Deprecated a)) = ok (.Done, s3)
      unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive
      rw [call_time_eq, bind_ok]
      change (do
        let s1 ← Ip.address6 mem s (callNow now) (.Deprecated a)
        let s2 ← Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.lower_progress mem s1
        ok (fictionet_core.layer.Arrival.Done, s2)) = _
      rw [h6, bind_tc_ok, hl, bind_tc_ok]
    | false =>
      obtain ⟨-, hasg, hmarks⟩ :=
        IpLayerSix.deprecate6_loop_unchanged a true _ s.host.six false 0#usize hinv.sixLen rfl _ _ _ _ _ _ _ hloop
      subst hasg
      obtain ⟨s', hlower, hhost, hinv'⟩ := ipInv_lower_progress hinv
      have hnow' : s'.host.now = s.host.now := by rw [hhost]
      have hconf : (q.six.report (RfcFormIpReading.ipAddressReportOf (.Deprecated a))).configured =
          q.six.configured := by
        show (q.six.configured.map fun e => if e.cidr.1 = natBytes 16 a.val then { e with deprecated := true } else e) =
          q.six.configured
        rw [hinv.six.configured]
        exact IpLayerSix.configuredOf_deprecate_same hinv.sixLen
          (fun j hj haddr => hmarks j hj (Nat.zero_le _) haddr)
      have hstepH : Whole.HostStep H ipChoices q
          (.linkAddress (RfcFormIpReading.ipAddressReportOf (.Deprecated a))) q :=
        Or.inl ⟨hconf, rfl⟩
      have hrun'C := hrunC.snoc (Whole.hostStepAnyIds4_of_hostStep hstepH) (by owed_atomic)
      have hrun' := hrun'C.runs
      have h6 : Ip.address6 mem s (callNow now) (.Deprecated a) = ok s := IpLayerSix.address6_deprecated hloop
      have harr : m.arrive s now (.Address (.Deprecated a)) = ok (.Done, s') := by
        show Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive mem s now (.Address (.Deprecated a)) = ok (.Done, s')
        unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive
        rw [call_time_eq, bind_ok]
        change (do
          let s1 ← Ip.address6 mem s (callNow now) (.Deprecated a)
          let s2 ← Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.lower_progress mem s1
          ok (fictionet_core.layer.Arrival.Done, s2)) = _
        rw [h6, bind_tc_ok, hlower, bind_tc_ok]
      refine ⟨.Done, s', harr, trivial, Or.inl ⟨[.linkAddress (RfcFormIpReading.ipAddressReportOf (.Deprecated a))],
        ⟨fun _ => ⟨c, e6, hc, q, { aged := by rw [hnow']; exact hrq.aged, runs := hrun'C, host := hHq, inv := hinv', v6_entries := hinv6, kept := ?_, now_eq := ?_ }⟩,
        (fun x hx _ ht' => by simp only [List.mem_singleton] at hx; subst hx; cases ht'),
        (onTime_of_runs mem H c e4 e6 g4 g6 s s' l _ q q hrun hinv hHq.now hrun' hinv' _
            (fun x hx _ ht' => by simp only [List.mem_singleton] at hx; subst hx; cases ht')),
        (fun h => by cases h), (fun _ h => by cases h), (fun h => by cases h)⟩⟩⟩
      · exact kept_step hrun' hkept
          (by simp [Machines.Calls.tookBelow, Machines.Calls.answer, RfcFormIpReading.ipReading, Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps])
          (by simp [Machines.Calls.tookAbove, Machines.Calls.answer, Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps])
          (by simp [Machines.Calls.ups, Machines.Calls.answer, Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps])
          (by simp [Machines.Calls.downs, Machines.Calls.answer, Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps])
      · rw [hnow', latest_append, latest_singleton_none _ _ rfl, ← hnow_eq]; simp
  | Preferred a =>
    obtain ⟨asg, ch, hloop⟩ := IpLayerSix.deprecate6_loop_ok a false _ s.host.six false 0#usize hinv.sixLen rfl
    cases ch with
    | true =>
      -- The report changes a mark: `Ip.apply6` reconfigures IP.
      obtain ⟨hm, hch⟩ := IpLayerSix.deprecate6_loop_marks a false _ s.host.six false 0#usize hinv.sixLen rfl
        _ _ _ _ _ _ _ _ hloop
      obtain ⟨s6, hs6, -, -⟩ := hinv.addr6
      obtain ⟨s2, post⟩ := IpLayerSix.apply6_spec mem hinv.memLaws
        { s with host := { s.host with six := { s.host.six with deprecated := asg } } } (callNow now)
        hinv.sixLen ⟨hinv.sixFit.valid, hinv.sixFit.limit, hinv.sixFit.arena, hinv.sixFit.mtu⟩
        s6 hs6 hinv.routes6Empty q.owed hinv.owed hinv.icmpCountHalf
      have hmark := IpLayerSix.configuredOf_deprecated (six := s.host.six) (dep := asg) (a := a) (b := false)
        hinv.sixLen (fun j => hm j)
      have hconf : (q.six.report (RfcFormIpReading.ipAddressReportOf (.Preferred a))).configured =
          IpLayerSend.configuredOf { s.host.six with deprecated := asg } := by
        show (q.six.configured.map fun e => if e.cidr.1 = natBytes 16 a.val then { e with deprecated := false } else e) = _
        rw [hinv.six.configured, hmark]
      have hchg : (q.six.report (RfcFormIpReading.ipAddressReportOf (.Preferred a))).configured ≠
          q.six.configured := by
        show (q.six.configured.map fun e => if e.cidr.1 = natBytes 16 a.val then { e with deprecated := false } else e) ≠
          q.six.configured
        rw [hinv.six.configured]
        rcases hch rfl with h0 | ⟨j, -, hj, hja, hjb⟩
        · cases h0
        · exact IpLayerSix.configuredOf_deprecate_changes hinv.sixLen hj hja hjb
      refine reconfigured_arrives mem H c₀ e4 g4 g6 hH hc hrq s q hinv rfl rfl rfl rfl
        { s.host.six with deprecated := asg } rfl rfl _ hconf hinv.six.gateway hinv.six.router
        (.linkAddress (RfcFormIpReading.ipAddressReportOf (.Preferred a)))
        (fun q'' hr => Or.inr ⟨hchg, hr⟩) rfl
        (by simp [Machines.Calls.tookBelow, Machines.Calls.answer, RfcFormIpReading.ipReading, Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps])
        (by simp [Machines.Calls.tookAbove, Machines.Calls.answer, Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps])
        (by simp [Machines.Calls.ups, Machines.Calls.answer, Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps])
        (by simp [Machines.Calls.downs, Machines.Calls.answer, Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps])
        s2 post (fun s3 hl => ?_)
      have h6 : Ip.address6 mem s (callNow now) (.Preferred a) = ok s2 := (IpLayerSix.address6_preferred hloop).trans post.run
      show Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive mem s now (.Address (.Preferred a)) = ok (.Done, s3)
      unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive
      rw [call_time_eq, bind_ok]
      change (do
        let s1 ← Ip.address6 mem s (callNow now) (.Preferred a)
        let s2 ← Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.lower_progress mem s1
        ok (fictionet_core.layer.Arrival.Done, s2)) = _
      rw [h6, bind_tc_ok, hl, bind_tc_ok]
    | false =>
      obtain ⟨-, hasg, hmarks⟩ :=
        IpLayerSix.deprecate6_loop_unchanged a false _ s.host.six false 0#usize hinv.sixLen rfl _ _ _ _ _ _ _ hloop
      subst hasg
      obtain ⟨s', hlower, hhost, hinv'⟩ := ipInv_lower_progress hinv
      have hnow' : s'.host.now = s.host.now := by rw [hhost]
      have hconf : (q.six.report (RfcFormIpReading.ipAddressReportOf (.Preferred a))).configured =
          q.six.configured := by
        show (q.six.configured.map fun e => if e.cidr.1 = natBytes 16 a.val then { e with deprecated := false } else e) =
          q.six.configured
        rw [hinv.six.configured]
        exact IpLayerSix.configuredOf_deprecate_same hinv.sixLen
          (fun j hj haddr => hmarks j hj (Nat.zero_le _) haddr)
      have hstepH : Whole.HostStep H ipChoices q
          (.linkAddress (RfcFormIpReading.ipAddressReportOf (.Preferred a))) q :=
        Or.inl ⟨hconf, rfl⟩
      have hrun'C := hrunC.snoc (Whole.hostStepAnyIds4_of_hostStep hstepH) (by owed_atomic)
      have hrun' := hrun'C.runs
      have h6 : Ip.address6 mem s (callNow now) (.Preferred a) = ok s := IpLayerSix.address6_preferred hloop
      have harr : m.arrive s now (.Address (.Preferred a)) = ok (.Done, s') := by
        show Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive mem s now (.Address (.Preferred a)) = ok (.Done, s')
        unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive
        rw [call_time_eq, bind_ok]
        change (do
          let s1 ← Ip.address6 mem s (callNow now) (.Preferred a)
          let s2 ← Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.lower_progress mem s1
          ok (fictionet_core.layer.Arrival.Done, s2)) = _
        rw [h6, bind_tc_ok, hlower, bind_tc_ok]
      refine ⟨.Done, s', harr, trivial, Or.inl ⟨[.linkAddress (RfcFormIpReading.ipAddressReportOf (.Preferred a))],
        ⟨fun _ => ⟨c, e6, hc, q, { aged := by rw [hnow']; exact hrq.aged, runs := hrun'C, host := hHq, inv := hinv', v6_entries := hinv6, kept := ?_, now_eq := ?_ }⟩,
        (fun x hx _ ht' => by simp only [List.mem_singleton] at hx; subst hx; cases ht'),
        (onTime_of_runs mem H c e4 e6 g4 g6 s s' l _ q q hrun hinv hHq.now hrun' hinv' _
            (fun x hx _ ht' => by simp only [List.mem_singleton] at hx; subst hx; cases ht')),
        (fun h => by cases h), (fun _ h => by cases h), (fun h => by cases h)⟩⟩⟩
      · exact kept_step hrun' hkept
          (by simp [Machines.Calls.tookBelow, Machines.Calls.answer, RfcFormIpReading.ipReading, Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps])
          (by simp [Machines.Calls.tookAbove, Machines.Calls.answer, Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps])
          (by simp [Machines.Calls.ups, Machines.Calls.answer, Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps])
          (by simp [Machines.Calls.downs, Machines.Calls.answer, Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps])
      · rw [hnow', latest_append, latest_singleton_none _ _ rfl, ← hnow_eq]; simp
  | Assigned a =>
    obtain ⟨asg, ch, hloop⟩ := IpLayerSix.address6_loop0_ok a _ s.host.six false 0#usize hinv.sixLen rfl
    cases ch with
    | true =>
      -- The report changes a mark: `Ip.apply6` reconfigures IP.
      obtain ⟨hm, hch⟩ := IpLayerSix.address6_loop0_marks a _ s.host.six false 0#usize hinv.sixLen rfl
        _ _ _ _ _ _ _ _ hloop
      obtain ⟨s6, hs6, -, -⟩ := hinv.addr6
      obtain ⟨s2, post⟩ := IpLayerSix.apply6_spec mem hinv.memLaws
        { s with host := { s.host with six := { s.host.six with assigned := asg } } } (callNow now)
        hinv.sixLen ⟨hinv.sixFit.valid, hinv.sixFit.limit, hinv.sixFit.arena, hinv.sixFit.mtu⟩
        s6 hs6 hinv.routes6Empty q.owed hinv.owed hinv.icmpCountHalf
      have hmark := IpLayerSix.configuredOf_marked (six := s.host.six) (asg := asg) (a := a) (b := true)
        hinv.sixLen (fun j => hm j)
      have hconf : (q.six.report (RfcFormIpReading.ipAddressReportOf (.Assigned a))).configured =
          IpLayerSend.configuredOf { s.host.six with assigned := asg } := by
        show (q.six.configured.map fun e => if e.cidr.1 = natBytes 16 a.val then { e with assigned := true } else e) = _
        rw [hinv.six.configured, hmark]
      have hchg : (q.six.report (RfcFormIpReading.ipAddressReportOf (.Assigned a))).configured ≠
          q.six.configured := by
        show (q.six.configured.map fun e => if e.cidr.1 = natBytes 16 a.val then { e with assigned := true } else e) ≠
          q.six.configured
        rw [hinv.six.configured]
        rcases hch rfl with h0 | ⟨j, -, hj, hja, hjb⟩
        · cases h0
        · exact IpLayerSix.configuredOf_mark_changes hinv.sixLen hj hja hjb
      refine reconfigured_arrives mem H c₀ e4 g4 g6 hH hc hrq s q hinv rfl rfl rfl rfl
        { s.host.six with assigned := asg } rfl rfl _ hconf hinv.six.gateway hinv.six.router
        (.linkAddress (RfcFormIpReading.ipAddressReportOf (.Assigned a)))
        (fun q'' hr => Or.inr ⟨hchg, hr⟩) rfl
        (by simp [Machines.Calls.tookBelow, Machines.Calls.answer, RfcFormIpReading.ipReading, Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps])
        (by simp [Machines.Calls.tookAbove, Machines.Calls.answer, Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps])
        (by simp [Machines.Calls.ups, Machines.Calls.answer, Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps])
        (by simp [Machines.Calls.downs, Machines.Calls.answer, Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps])
        s2 post (fun s3 hl => ?_)
      have h6 : Ip.address6 mem s (callNow now) (.Assigned a) = ok s2 := (IpLayerSix.address6_assigned hloop).trans post.run
      show Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive mem s now (.Address (.Assigned a)) = ok (.Done, s3)
      unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive
      rw [call_time_eq, bind_ok]
      change (do
        let s1 ← Ip.address6 mem s (callNow now) (.Assigned a)
        let s2 ← Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.lower_progress mem s1
        ok (fictionet_core.layer.Arrival.Done, s2)) = _
      rw [h6, bind_tc_ok, hl, bind_tc_ok]
    | false =>
      obtain ⟨-, hasg, hmarks⟩ :=
        IpLayerSix.address6_loop0_unchanged a _ s.host.six false 0#usize hinv.sixLen rfl _ _ _ _ _ _ _ hloop
      subst hasg
      obtain ⟨s', hlower, hhost, hinv'⟩ := ipInv_lower_progress hinv
      have hnow' : s'.host.now = s.host.now := by rw [hhost]
      have hconf : (q.six.report (RfcFormIpReading.ipAddressReportOf (.Assigned a))).configured =
          q.six.configured := by
        show (q.six.configured.map fun e => if e.cidr.1 = natBytes 16 a.val then { e with assigned := true } else e) =
          q.six.configured
        rw [hinv.six.configured]
        exact IpLayerSix.configuredOf_mark_same hinv.sixLen
          (fun j hj haddr => hmarks j hj (Nat.zero_le _) haddr)
      have hstepH : Whole.HostStep H ipChoices q
          (.linkAddress (RfcFormIpReading.ipAddressReportOf (.Assigned a))) q :=
        Or.inl ⟨hconf, rfl⟩
      have hrun'C := hrunC.snoc (Whole.hostStepAnyIds4_of_hostStep hstepH) (by owed_atomic)
      have hrun' := hrun'C.runs
      have h6 : Ip.address6 mem s (callNow now) (.Assigned a) = ok s := IpLayerSix.address6_assigned hloop
      have harr : m.arrive s now (.Address (.Assigned a)) = ok (.Done, s') := by
        show Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive mem s now (.Address (.Assigned a)) = ok (.Done, s')
        unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive
        rw [call_time_eq, bind_ok]
        change (do
          let s1 ← Ip.address6 mem s (callNow now) (.Assigned a)
          let s2 ← Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.lower_progress mem s1
          ok (fictionet_core.layer.Arrival.Done, s2)) = _
        rw [h6, bind_tc_ok, hlower, bind_tc_ok]
      refine ⟨.Done, s', harr, trivial, Or.inl ⟨[.linkAddress (RfcFormIpReading.ipAddressReportOf (.Assigned a))],
        ⟨fun _ => ⟨c, e6, hc, q, { aged := by rw [hnow']; exact hrq.aged, runs := hrun'C, host := hHq, inv := hinv', v6_entries := hinv6, kept := ?_, now_eq := ?_ }⟩,
        (fun x hx _ ht' => by simp only [List.mem_singleton] at hx; subst hx; cases ht'),
        (onTime_of_runs mem H c e4 e6 g4 g6 s s' l _ q q hrun hinv hHq.now hrun' hinv' _
            (fun x hx _ ht' => by simp only [List.mem_singleton] at hx; subst hx; cases ht')),
        (fun h => by cases h), (fun _ h => by cases h), (fun h => by cases h)⟩⟩⟩
      · exact kept_step hrun' hkept
          (by simp [Machines.Calls.tookBelow, Machines.Calls.answer, RfcFormIpReading.ipReading, Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps])
          (by simp [Machines.Calls.tookAbove, Machines.Calls.answer, Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps])
          (by simp [Machines.Calls.ups, Machines.Calls.answer, Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps])
          (by simp [Machines.Calls.downs, Machines.Calls.answer, Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps])
      · rw [hnow', latest_append, latest_singleton_none _ _ rfl, ← hnow_eq]; simp
  | Duplicate a d =>
    obtain ⟨asg, ch, hloop⟩ := IpLayerSix.address6_loop1_ok a _ s.host.six false 0#usize hinv.sixLen rfl
    cases ch with
    | true =>
      -- The report changes a mark: `Ip.apply6` reconfigures IP.
      obtain ⟨hm, hch⟩ := IpLayerSix.address6_loop1_marks a _ s.host.six false 0#usize hinv.sixLen rfl
        _ _ _ _ _ _ _ _ hloop
      obtain ⟨s6, hs6, -, -⟩ := hinv.addr6
      obtain ⟨s2, post⟩ := IpLayerSix.apply6_spec mem hinv.memLaws
        { s with host := { s.host with six := { s.host.six with assigned := asg } } } (callNow now)
        hinv.sixLen ⟨hinv.sixFit.valid, hinv.sixFit.limit, hinv.sixFit.arena, hinv.sixFit.mtu⟩
        s6 hs6 hinv.routes6Empty q.owed hinv.owed hinv.icmpCountHalf
      have hmark := IpLayerSix.configuredOf_marked (six := s.host.six) (asg := asg) (a := a) (b := false)
        hinv.sixLen (fun j => hm j)
      have hconf : (q.six.report (RfcFormIpReading.ipAddressReportOf (.Duplicate a d))).configured =
          IpLayerSend.configuredOf { s.host.six with assigned := asg } := by
        show (q.six.configured.map fun e => if e.cidr.1 = natBytes 16 a.val then { e with assigned := false } else e) = _
        rw [hinv.six.configured, hmark]
      have hchg : (q.six.report (RfcFormIpReading.ipAddressReportOf (.Duplicate a d))).configured ≠
          q.six.configured := by
        show (q.six.configured.map fun e => if e.cidr.1 = natBytes 16 a.val then { e with assigned := false } else e) ≠
          q.six.configured
        rw [hinv.six.configured]
        rcases hch rfl with h0 | ⟨j, -, hj, hja, hjb⟩
        · cases h0
        · exact IpLayerSix.configuredOf_mark_changes hinv.sixLen hj hja hjb
      refine reconfigured_arrives mem H c₀ e4 g4 g6 hH hc hrq s q hinv rfl rfl rfl rfl
        { s.host.six with assigned := asg } rfl rfl _ hconf hinv.six.gateway hinv.six.router
        (.linkAddress (RfcFormIpReading.ipAddressReportOf (.Duplicate a d)))
        (fun q'' hr => Or.inr ⟨hchg, hr⟩) rfl
        (by simp [Machines.Calls.tookBelow, Machines.Calls.answer, RfcFormIpReading.ipReading, Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps])
        (by simp [Machines.Calls.tookAbove, Machines.Calls.answer, Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps])
        (by simp [Machines.Calls.ups, Machines.Calls.answer, Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps])
        (by simp [Machines.Calls.downs, Machines.Calls.answer, Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps])
        s2 post (fun s3 hl => ?_)
      have h6 : Ip.address6 mem s (callNow now) (.Duplicate a d) = ok s2 := (IpLayerSix.address6_duplicate hloop).trans post.run
      show Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive mem s now (.Address (.Duplicate a d)) = ok (.Done, s3)
      unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive
      rw [call_time_eq, bind_ok]
      change (do
        let s1 ← Ip.address6 mem s (callNow now) (.Duplicate a d)
        let s2 ← Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.lower_progress mem s1
        ok (fictionet_core.layer.Arrival.Done, s2)) = _
      rw [h6, bind_tc_ok, hl, bind_tc_ok]
    | false =>
      obtain ⟨-, hasg, hmarks⟩ :=
        IpLayerSix.address6_loop1_unchanged a _ s.host.six false 0#usize hinv.sixLen rfl _ _ _ _ _ _ _ hloop
      subst hasg
      obtain ⟨s', hlower, hhost, hinv'⟩ := ipInv_lower_progress hinv
      have hnow' : s'.host.now = s.host.now := by rw [hhost]
      have hconf : (q.six.report (RfcFormIpReading.ipAddressReportOf (.Duplicate a d))).configured =
          q.six.configured := by
        show (q.six.configured.map fun e => if e.cidr.1 = natBytes 16 a.val then { e with assigned := false } else e) =
          q.six.configured
        rw [hinv.six.configured]
        exact IpLayerSix.configuredOf_mark_same hinv.sixLen
          (fun j hj haddr => hmarks j hj (Nat.zero_le _) haddr)
      have hstepH : Whole.HostStep H ipChoices q
          (.linkAddress (RfcFormIpReading.ipAddressReportOf (.Duplicate a d))) q :=
        Or.inl ⟨hconf, rfl⟩
      have hrun'C := hrunC.snoc (Whole.hostStepAnyIds4_of_hostStep hstepH) (by owed_atomic)
      have hrun' := hrun'C.runs
      have h6 : Ip.address6 mem s (callNow now) (.Duplicate a d) = ok s := IpLayerSix.address6_duplicate hloop
      have harr : m.arrive s now (.Address (.Duplicate a d)) = ok (.Done, s') := by
        show Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive mem s now (.Address (.Duplicate a d)) = ok (.Done, s')
        unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive
        rw [call_time_eq, bind_ok]
        change (do
          let s1 ← Ip.address6 mem s (callNow now) (.Duplicate a d)
          let s2 ← Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.lower_progress mem s1
          ok (fictionet_core.layer.Arrival.Done, s2)) = _
        rw [h6, bind_tc_ok, hlower, bind_tc_ok]
      refine ⟨.Done, s', harr, trivial, Or.inl ⟨[.linkAddress (RfcFormIpReading.ipAddressReportOf (.Duplicate a d))],
        ⟨fun _ => ⟨c, e6, hc, q, { aged := by rw [hnow']; exact hrq.aged, runs := hrun'C, host := hHq, inv := hinv', v6_entries := hinv6, kept := ?_, now_eq := ?_ }⟩,
        (fun x hx _ ht' => by simp only [List.mem_singleton] at hx; subst hx; cases ht'),
        (onTime_of_runs mem H c e4 e6 g4 g6 s s' l _ q q hrun hinv hHq.now hrun' hinv' _
            (fun x hx _ ht' => by simp only [List.mem_singleton] at hx; subst hx; cases ht')),
        (fun h => by cases h), (fun _ h => by cases h), (fun h => by cases h)⟩⟩⟩
      · exact kept_step hrun' hkept
          (by simp [Machines.Calls.tookBelow, Machines.Calls.answer, RfcFormIpReading.ipReading, Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps])
          (by simp [Machines.Calls.tookAbove, Machines.Calls.answer, Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps])
          (by simp [Machines.Calls.ups, Machines.Calls.answer, Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps])
          (by simp [Machines.Calls.downs, Machines.Calls.answer, Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps])
      · rw [hnow', latest_append, latest_singleton_none _ _ rfl, ← hnow_eq]; simp
  | Invalid a =>
    obtain ⟨asg, ch, hloop⟩ := IpLayerSix.address6_loop2_ok a _ s.host.six false 0#usize hinv.sixLen rfl
    cases ch with
    | true =>
      -- The report changes a mark: `Ip.apply6` reconfigures IP.
      obtain ⟨hm, hch⟩ := IpLayerSix.address6_loop2_marks a _ s.host.six false 0#usize hinv.sixLen rfl
        _ _ _ _ _ _ _ _ hloop
      obtain ⟨s6, hs6, -, -⟩ := hinv.addr6
      obtain ⟨s2, post⟩ := IpLayerSix.apply6_spec mem hinv.memLaws
        { s with host := { s.host with six := { s.host.six with assigned := asg } } } (callNow now)
        hinv.sixLen ⟨hinv.sixFit.valid, hinv.sixFit.limit, hinv.sixFit.arena, hinv.sixFit.mtu⟩
        s6 hs6 hinv.routes6Empty q.owed hinv.owed hinv.icmpCountHalf
      have hmark := IpLayerSix.configuredOf_marked (six := s.host.six) (asg := asg) (a := a) (b := false)
        hinv.sixLen (fun j => hm j)
      have hconf : (q.six.report (RfcFormIpReading.ipAddressReportOf (.Invalid a))).configured =
          IpLayerSend.configuredOf { s.host.six with assigned := asg } := by
        show (q.six.configured.map fun e => if e.cidr.1 = natBytes 16 a.val then { e with assigned := false } else e) = _
        rw [hinv.six.configured, hmark]
      have hchg : (q.six.report (RfcFormIpReading.ipAddressReportOf (.Invalid a))).configured ≠
          q.six.configured := by
        show (q.six.configured.map fun e => if e.cidr.1 = natBytes 16 a.val then { e with assigned := false } else e) ≠
          q.six.configured
        rw [hinv.six.configured]
        rcases hch rfl with h0 | ⟨j, -, hj, hja, hjb⟩
        · cases h0
        · exact IpLayerSix.configuredOf_mark_changes hinv.sixLen hj hja hjb
      refine reconfigured_arrives mem H c₀ e4 g4 g6 hH hc hrq s q hinv rfl rfl rfl rfl
        { s.host.six with assigned := asg } rfl rfl _ hconf hinv.six.gateway hinv.six.router
        (.linkAddress (RfcFormIpReading.ipAddressReportOf (.Invalid a)))
        (fun q'' hr => Or.inr ⟨hchg, hr⟩) rfl
        (by simp [Machines.Calls.tookBelow, Machines.Calls.answer, RfcFormIpReading.ipReading, Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps])
        (by simp [Machines.Calls.tookAbove, Machines.Calls.answer, Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps])
        (by simp [Machines.Calls.ups, Machines.Calls.answer, Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps])
        (by simp [Machines.Calls.downs, Machines.Calls.answer, Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps])
        s2 post (fun s3 hl => ?_)
      have h6 : Ip.address6 mem s (callNow now) (.Invalid a) = ok s2 := (IpLayerSix.address6_invalid hloop).trans post.run
      show Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive mem s now (.Address (.Invalid a)) = ok (.Done, s3)
      unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive
      rw [call_time_eq, bind_ok]
      change (do
        let s1 ← Ip.address6 mem s (callNow now) (.Invalid a)
        let s2 ← Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.lower_progress mem s1
        ok (fictionet_core.layer.Arrival.Done, s2)) = _
      rw [h6, bind_tc_ok, hl, bind_tc_ok]
    | false =>
      obtain ⟨-, hasg, hmarks⟩ :=
        IpLayerSix.address6_loop2_unchanged a _ s.host.six false 0#usize hinv.sixLen rfl _ _ _ _ _ _ _ hloop
      subst hasg
      obtain ⟨s', hlower, hhost, hinv'⟩ := ipInv_lower_progress hinv
      have hnow' : s'.host.now = s.host.now := by rw [hhost]
      have hconf : (q.six.report (RfcFormIpReading.ipAddressReportOf (.Invalid a))).configured =
          q.six.configured := by
        show (q.six.configured.map fun e => if e.cidr.1 = natBytes 16 a.val then { e with assigned := false } else e) =
          q.six.configured
        rw [hinv.six.configured]
        exact IpLayerSix.configuredOf_mark_same hinv.sixLen
          (fun j hj haddr => hmarks j hj (Nat.zero_le _) haddr)
      have hstepH : Whole.HostStep H ipChoices q
          (.linkAddress (RfcFormIpReading.ipAddressReportOf (.Invalid a))) q :=
        Or.inl ⟨hconf, rfl⟩
      have hrun'C := hrunC.snoc (Whole.hostStepAnyIds4_of_hostStep hstepH) (by owed_atomic)
      have hrun' := hrun'C.runs
      have h6 : Ip.address6 mem s (callNow now) (.Invalid a) = ok s := IpLayerSix.address6_invalid hloop
      have harr : m.arrive s now (.Address (.Invalid a)) = ok (.Done, s') := by
        show Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive mem s now (.Address (.Invalid a)) = ok (.Done, s')
        unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive
        rw [call_time_eq, bind_ok]
        change (do
          let s1 ← Ip.address6 mem s (callNow now) (.Invalid a)
          let s2 ← Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.lower_progress mem s1
          ok (fictionet_core.layer.Arrival.Done, s2)) = _
        rw [h6, bind_tc_ok, hlower, bind_tc_ok]
      refine ⟨.Done, s', harr, trivial, Or.inl ⟨[.linkAddress (RfcFormIpReading.ipAddressReportOf (.Invalid a))],
        ⟨fun _ => ⟨c, e6, hc, q, { aged := by rw [hnow']; exact hrq.aged, runs := hrun'C, host := hHq, inv := hinv', v6_entries := hinv6, kept := ?_, now_eq := ?_ }⟩,
        (fun x hx _ ht' => by simp only [List.mem_singleton] at hx; subst hx; cases ht'),
        (onTime_of_runs mem H c e4 e6 g4 g6 s s' l _ q q hrun hinv hHq.now hrun' hinv' _
            (fun x hx _ ht' => by simp only [List.mem_singleton] at hx; subst hx; cases ht')),
        (fun h => by cases h), (fun _ h => by cases h), (fun h => by cases h)⟩⟩⟩
      · exact kept_step hrun' hkept
          (by simp [Machines.Calls.tookBelow, Machines.Calls.answer, RfcFormIpReading.ipReading, Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps])
          (by simp [Machines.Calls.tookAbove, Machines.Calls.answer, Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps])
          (by simp [Machines.Calls.ups, Machines.Calls.answer, Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps])
          (by simp [Machines.Calls.downs, Machines.Calls.answer, Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps])
      · rw [hnow', latest_append, latest_singleton_none _ _ rfl, ← hnow_eq]; simp

end IpLayerTop

/-! ### What these calls may do to IP -/

namespace IpLayerMoves

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
variable {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {ip ip' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64}

/-- What the arrival `below` may have done to the Redirect in force on `h`: an IPv4 packet brought one, or a report of
the link ended it. -/
abbrev bringsRedirect (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) :
    fictionet_interface_packets.ToIp (Slice U8) → Prop
  | .Packet (.Ipv4 p _) => IpLayerTop.BringsRedirect4 (wire p.val) h
  | .Packet _ => False
  | _ => IpLayerHost.redirOf h = none

/-- The arrival `below` may have opened an IPv4 reassembly: only an IPv4 fragment does. -/
abbrev bringsFragment4 : fictionet_interface_packets.ToIp (Slice U8) → Prop
  | .Packet (.Ipv4 p _) => ¬ Whole4 (wire p.val)
  | _ => False

theorem ip_arrive_moves (laws : MemLaws mem) {below : fictionet_interface_packets.ToIp (Slice U8)} {out}
    (ran : Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive
      mem ip now below = ok out) :
    LinkMoves mem (Machines.callNow now) ip out.2 (bringsRedirect out.2.host below ∧ out.1 = .Done) (bringsFragment4 below) ∧
      match below with
      | .Packet _ => IpMoves mem (Machines.callNow now) ip out.2 (bringsRedirect out.2.host below ∧ out.1 = .Done)
          (bringsFragment4 below)
      | _ => out.1 = .Done ∧ ∀ hop, out.2.retry ≠ some (hop, .OnLowerProgress) := by
  have both : ∀ {b learns opens4}, IpMoves mem (Machines.callNow now) ip b learns opens4 →
      LinkMoves mem (Machines.callNow now) ip b learns opens4 ∧ IpMoves mem (Machines.callNow now) ip b learns opens4 :=
    fun moves => ⟨moves.link, moves⟩
  unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive at ran
  rw [Machines.call_time_eq, bind_ok] at ran
  have clocked : ∀ {c : Bool} {h} {opens4 : Prop}, (if c then Host.set_now mem ip.host (Machines.callNow now) else ok ip.host) = ok h →
      IpMoves mem (Machines.callNow now) ip { ip with host := h } False opens4 := by
    intro c h opens4 ran
    split at ran
    · exact .of_host (host_set_now_moves ran) rfl
    · cases Library.ok_inj ran; exact .refl _
  split at ran
  · split at ran
    · obtain ⟨_, clock, ran⟩ := Library.bind_ok_inv ran
      exact both ((clocked clock).trans (v4_arrive_moves laws ran))
    · obtain ⟨_, clock, ran⟩ := Library.bind_ok_inv ran
      obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
      exact both ((clocked clock).trans ((v6_arrive_moves laws ran).imp False.elim id))
    · cases Library.ok_inj ran; exact both (.refl _)
  · obtain ⟨_, first, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨_, next, ran⟩ := Library.bind_ok_inv ran
    cases Library.ok_inj ran
    exact ⟨(ip_address6_moves first).after (ip_lower_progress_moves next), rfl, IpEffect.ip_lower_progress_timed next⟩
  · obtain ⟨_, first, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨_, next, ran⟩ := Library.bind_ok_inv ran
    cases Library.ok_inj ran
    exact ⟨(((ip_unreachable_moves first).progressed (learns := (IpLayerHost.redirOf · = none)) next).imp (⟨·, rfl⟩) id).link,
      rfl, IpEffect.ip_lower_progress_timed next⟩
  · obtain ⟨h, link, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨_, first, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨_, next, ran⟩ := Library.bind_ok_inv ran
    cases Library.ok_inj ran
    exact ⟨(LinkMoves.before (.of_host (b := { ip with host := h }) (host_link_parameters_moves link) rfl)
      (ip_router6_moves first)).after
      (ip_lower_progress_moves next), rfl, IpEffect.ip_lower_progress_timed next⟩

end IpLayerMoves
