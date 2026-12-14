import IpLayer.Top.Rfc.NoticeDone
import IpLayer.Top.Rfc.IpRelDeferred
import IpLayer.Top.Rfc.IpReadingBridge
import IpLayer.Step.DropTo
import IpLayer.Step.Send
import IpLayer.Lemmas.SpecFields.HostStep

/-! # The link's notices of a failed frame, an unresolved next hop, and its parameters, exactly

Each theorem names what the notice does (`NoticeDone`): IP answers it `Done`, and the RFC host
takes exactly one event, given as a term of the notice, and reaches exactly the RFC state given as
a term of the state before it; the IP state after it is given field by field (native
`Takes::arrive` for `ToIp::Packet(IpInput::Failure)`, `ToIp::Unreachable` and `ToIp::Parameters`).
* `notice_failure_done`: a frame the link could not send changes nothing.
* `notice_unreachable_done`: a next hop the link could not resolve (`Ip::unreachable`, RFC 4861
  7.2.2): IP owes what it owed less the messages to that hop, and only its ICMP queue changes.
* `notice_parameters_same_done`: the link's parameters naming the default router IP has
  (`Host::link_parameters`, RFC 4861 6.3.4): the IPv6 link MTU becomes the notice's, capped by the
  configured MTU, when it is at least 1280 octets, and nothing else changes. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerReassemble
open IpLayerSend IpLayerV4 IpLayerV6
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
open scoped Classical

/-- A frame the link could not send, as `rfc/ip` reads it (`RfcFormIpReading.ipReading`). -/
def linkFailureOf (f : fictionet_interface_packets.LinkFailure) : StackBoundary.LinkFailure :=
  { ipv6 := match f.destination with | .V6 _ => true | .V4 _ => false
    source := RfcFormIpReading.ipAddrOf f.source
    destination := RfcFormIpReading.ipAddrOf f.destination
    tos := f.tos.val
    nextHop := RfcFormIpReading.ipAddrOf f.next_hop }

/-- A frame the link could not send (`IpInput::Failure`): IP answers `Done` and stays as it was;
the RFC host takes `linkFailure` and stays as it was. -/
theorem notice_failure_done (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (H : Whole.Hosts)
    (timed : IpLayerRuns.Timed H) {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {g4 : List U32}
    {g6 : List U128} {ct : Whole.State → Prop} {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {l : List Whole.Ev} {h : List IpEv} {q : Whole.State}
    (hrq : IpRelAt mem H c e4 e6 g4 g6 ct (V6ZeroStored (protocolConfig6 (hostOf c e4 e6 g4 g6))) s l h q)
    (now : U64) (f : fictionet_interface_packets.LinkFailure) :
    NoticeDone mem H c e4 e6 g4 g6 ct s l h now (.Packet (.Failure f)) (.linkFailure (linkFailureOf f)) s q := by
  have hrun := hrq.runsInit
  have hinv := hrq.inv
  have hstep : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q (.linkFailure (linkFailureOf f)) q :=
    ⟨q.paths, Or.inl rfl, rfl⟩
  obtain ⟨hrun'C, hrun'CH⟩ := hrq.snoc hstep (by not_reconfig)
  have hrun' := runs_start_imp (fun _ h => h.1) hrun'C
  refine
    { arrive := ?_
      at_ := fun x hx _ ht' => by simp only [List.mem_singleton] at hx; subst hx; cases ht'
      onTime := onTime_of_runs mem H timed c e4 e6 g4 g6 s s l _ q q hrun hinv hrun'CH hrun' hinv _
        (fun x hx _ ht' => by simp only [List.mem_singleton] at hx; subst hx; cases ht')
      rel :=
        { runs := hrun'C, host := hrun'CH, inv := hinv, v6_entries := hrq.v6_entries, aged := hrq.aged,
          kept := kept_step hrun' hrq.kept
            (by simp [Machines.Calls.tookBelow, Machines.Calls.answer, RfcFormIpReading.ipReading, Whole.whole, Machines.Rfc.ofSteps, linkFailureOf]; rfl)
            (by simp [Machines.Calls.tookAbove, Machines.Calls.answer, Whole.whole, Machines.Rfc.ofSteps])
            (by simp [Machines.Calls.ups, Machines.Calls.answer, Whole.whole, Machines.Rfc.ofSteps])
            (by simp [Machines.Calls.downs, Machines.Calls.answer, Whole.whole, Machines.Rfc.ofSteps])
          now_eq := by rw [latest_append, latest_singleton_none _ _ rfl, ← hrq.now_eq]; simp } }
  show Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive mem s now (.Packet (.Failure f)) = ok (.Done, s)
  unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive
  rw [call_time_eq, bind_ok]

/-- A next hop the link could not resolve (`ToIp::Unreachable`, RFC 4861 7.2.2): IP answers
`Done`; the RFC host takes `linkUnreachable` of the hop, and owes exactly what it owed less the
messages to that hop; IP changes only its ICMP queue, and the deferral `lower_progress` may clear. -/
theorem notice_unreachable_done (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (H : Whole.Hosts) (timed : IpLayerRuns.Timed H) {c : Config} {e4 : List Cidr4}
    {e6 : List Cidr6} {g4 : List U32} {g6 : List U128} {ct : Whole.State → Prop}
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {l : List Whole.Ev} {h : List IpEv} {q : Whole.State}
    (hrq : IpRelAt mem H c e4 e6 g4 g6 ct (V6ZeroStored (protocolConfig6 (hostOf c e4 e6 g4 g6))) s l h q)
    (now : U64) (u_ : fictionet_interface_packets.AddressUnreachable (Slice U8)) :
    ∃ s', NoticeDone mem H c e4 e6 g4 g6 ct s l h now (.Unreachable u_)
        (.linkUnreachable (RfcFormIpReading.ipAddrOf u_.next_hop)) s'
        { q with owed := q.owed.filter (IpLayerDropTo.Keep u_.next_hop) } ∧
      s' = { s with
        host := { s.host with icmp := s'.host.icmp }
        deferred_at := s'.deferred_at
        retry := s'.retry
        failed_v6 := match u_.next_hop with
          | .V4 _ => s.failed_v6
          | .V6 _ => u_.resolution } := by
  have hrun := hrq.runsInit
  have hinv := hrq.inv
  obtain ⟨s1, hunr, hnow1, hinv1⟩ :=
    IpLayerDropTo.unreachable_spec mem c e4 e6 g4 g6 s q hinv u_.next_hop u_.resolution
  obtain ⟨s', hlower, hhost, hinv'⟩ := ipInv_lower_progress hinv1
  have hnow' : s'.host.now = s.host.now := by rw [hhost]; exact hnow1
  let failure := match u_.next_hop with | .V4 _ => s.failed_v6 | .V6 _ => u_.resolution
  have hs1 : s1 = { s with host := { s.host with icmp := s1.host.icmp }, failed_v6 := failure } := by
    obtain ⟨i, post⟩ := IpLayerDropTo.drop_to_spec mem hinv.memLaws s.host.icmp q.owed u_.next_hop
      hinv.owed hinv.icmpCountHalf
    have hu : Ip.unreachable mem s u_.next_hop u_.resolution =
        ok { s with host := { s.host with icmp := i }, failed_v6 := failure } := by
      unfold Ip.unreachable
      rw [post.run, bind_ok]
      cases nextHop : u_.next_hop <;> simp [failure, nextHop, bind_ok]
    rw [hunr, ok.injEq] at hu
    rw [hu]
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
  refine ⟨s', { arrive := ?_, at_ := ?_, onTime := ?_, rel := ?_ }, ?_⟩
  · show Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive mem s now (.Unreachable u_) = ok (.Done, s')
    unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive
    rw [call_time_eq, bind_ok]
    change (do
      let s1 ← Ip.unreachable mem s u_.next_hop u_.resolution
      let s2 ← Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.lower_progress mem s1
      ok (fictionet_core.layer.Arrival.Done, s2)) = _
    rw [hunr, bind_tc_ok, hlower, bind_tc_ok]
  · exact fun x hx _ ht' => by simp only [List.mem_singleton] at hx; subst hx; cases ht'
  · exact onTime_of_runs mem H timed c e4 e6 g4 g6 s s' l _ q _ hrun hinv hrun'CH hrun' hinv' _
      (fun x hx _ ht' => by simp only [List.mem_singleton] at hx; subst hx; cases ht')
  · refine
      { runs := hrun'C
        host := hrun'CH
        inv := hinv'
        v6_entries := hrq.v6_entries
        aged := (by show q.aged = s'.host.now.val; rw [hnow']; exact hrq.aged)
        kept := ?_
        now_eq := ?_ }
    · exact kept_step hrun' hrq.kept
        (by simp [Machines.Calls.tookBelow, Machines.Calls.answer, RfcFormIpReading.ipReading, Whole.whole, Machines.Rfc.ofSteps])
        (by simp [Machines.Calls.tookAbove, Machines.Calls.answer, Whole.whole, Machines.Rfc.ofSteps])
        (by simp [Machines.Calls.ups, Machines.Calls.answer, Whole.whole, Machines.Rfc.ofSteps])
        (by simp [Machines.Calls.downs, Machines.Calls.answer, Whole.whole, Machines.Rfc.ofSteps])
    · rw [hnow', latest_append, latest_singleton_none _ _ rfl, ← hrq.now_eq]; simp
  · have hs' := lower_progress_shape mem hlower
    rw [hs', hs1]

/-- Immediately after IP takes an IPv6 unreachable notice, taking the
pending failure reads that notice's token and records it on the same history. -/
theorem notice_unreachable_take_failed (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (H : Whole.Hosts) (timed : IpLayerRuns.Timed H)
    {c₀ c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {g4 : List U32} {g6 : List U128}
    {ct : Whole.State → Prop} {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {l : List Whole.Ev} {h : List IpEv} {q : Whole.State}
    (related : IpRelAt mem H c e4 e6 g4 g6 ct (V6ZeroStored (protocolConfig6 (hostOf c e4 e6 g4 g6))) s l h q)
    (gateway : GatewayOf c₀ c) (now : U64)
    (notice : fictionet_interface_packets.AddressUnreachable (Slice U8))
    {address : Std.Array U8 16#usize} (hop : notice.next_hop = .V6 address)
    (nonzero : notice.resolution ≠ 0#u64) :
    let record := fictionet_interface_packets.ToIp.Unreachable notice
    let event := Whole.Ev.linkUnreachable (RfcFormIpReading.ipAddrOf notice.next_hop)
    ∃ received next,
      NoticeDone mem H c e4 e6 g4 g6 ct s l h now record event received
        { q with owed := q.owed.filter (IpLayerDropTo.Keep notice.next_hop) } ∧
      Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.take_failed_v6 mem received =
        ok (some notice.resolution, next) ∧
      IpRelHosts mem H c₀ e4 g4 g6 ct next (l ++ [event])
        ((h ++ .below record :: Machines.Calls.answer .Done) ++
          [.failedUp notice.resolution.val]) := by
  dsimp only
  obtain ⟨received, taken, fields⟩ := notice_unreachable_done mem H timed related now notice
  have slot : received.failed_v6 = notice.resolution := by
    simpa only [hop] using congrArg Ip.failed_v6 fields
  have read := IpEffect.ip_take_failed_v6_effect mem received
  rw [slot, ite_eq_right nonzero] at read
  obtain ⟨token, next, found, kept⟩ := (taken.hosts gateway).take_failed_v6
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (read.symm.trans found)
  exact ⟨received, _, taken, read, kept⟩

#print axioms notice_unreachable_take_failed

/-- The link's parameters naming the default router IP has (`ToIp::Parameters`, RFC 4861 6.3.4;
`Ip::router6` then changes nothing): IP answers `Done`; the RFC host takes `linkMtu` of the
parameters, and its IPv6 link MTU becomes `linkMtuAfter` of the configured MTU, the one it had, and
the parameters, and nothing else changes. IP's IPv6 link MTU becomes the least of the configured MTU
and the notice's when the notice's is at least 1280 octets (`Host::link_parameters`), with the IPv6
payload limit 40 octets below it; IP changes nothing else but the deferral `lower_progress` may
clear. -/
theorem notice_parameters_same_done (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (H : Whole.Hosts) (timed : IpLayerRuns.Timed H) {c : Config} {e4 : List Cidr4}
    {e6 : List Cidr6} {g4 : List U32} {g6 : List U128} {ct : Whole.State → Prop}
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {l : List Whole.Ev} {h : List IpEv} {q : Whole.State}
    (hrq : IpRelAt mem H c e4 e6 g4 g6 ct (V6ZeroStored (protocolConfig6 (hostOf c e4 e6 g4 g6))) s l h q)
    (now : U64) (p_ : fictionet_interface_packets.LinkParameters) (hsame : p_.router = s.host.six.router) :
    ∃ s', NoticeDone mem H c e4 e6 g4 g6 ct s l h now (.Parameters p_)
        (.linkMtu (RfcFormIpReading.ipLinkParametersOf p_)) s'
        { q with linkMtu6 := linkMtuAfter c.mtu.val q.linkMtu6 (RfcFormIpReading.ipLinkParametersOf p_) } ∧
      s' = { s with
          host := { s.host with link_mtu6 := s'.host.link_mtu6, payload_max := (s.host.payload_max.1, s'.host.payload_max.2) }
          deferred_at := s'.deferred_at
          retry := s'.retry } ∧
      (1280 ≤ p_.link_mtu.val → s'.host.link_mtu6.val = min s.host.config.mtu.val p_.link_mtu.val ∧
        s'.host.payload_max.2.val = s'.host.link_mtu6.val - 40) ∧
      (p_.link_mtu.val < 1280 → s'.host = s.host) := by
  have hrun := hrq.runsInit
  have hinv := hrq.inv
  obtain ⟨host, q', hlp⟩ := link_parameters_inv mem c e4 e6 g4 g6 s q hinv p_
  have hinv1 := hlp.inv
  have hstep := hlp.step
  have hq' : q' = { q with linkMtu6 := linkMtuAfter c.mtu.val q.linkMtu6 (RfcFormIpReading.ipLinkParametersOf p_) } := by
    simpa only [Whole.Step, IpLayerHost.hostOf_mtu6] using hstep
  obtain ⟨lo, hi⟩ := hostOf_mtu4_ge_576 hinv.cfgOk
  obtain ⟨host2, run2, fields⟩ := host_link_parameters_spec mem s.host p_
    (by rw [hinv.cfgEq]; exact lo) (by rw [hinv.cfgEq]; exact hi)
  have hh : host2 = host := by
    rw [hlp.run, ok.injEq] at run2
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
  have hr6 : Ip.router6 mem { s with host := host2 } (callNow now) p_.router = ok { s with host := host2 } := by
    unfold Ip.router6
    simp [hsix, hsame]
  obtain ⟨s', hlower, hhost, hinv'⟩ := ipInv_lower_progress hinv1
  have hnow' : s'.host.now = s.host.now := by rw [hhost]; exact hlp.now_eq
  have hq'six : q'.six = q.six := Whole.step_six hstep
  have hrouter : (RfcFormIpReading.ipLinkParametersOf p_).router = q.six.router := by
    rw [← hq'six, hinv1.six.router]
    show (if p_.router = 0#u128 then none else some (natBytes 16 p_.router.val)) = routerOf host2.six.router
    rw [hsix, ← hsame]; rfl
  have hstepH : Whole.HostStep H ipChoices q (.linkMtu (RfcFormIpReading.ipLinkParametersOf p_)) q' :=
    Or.inl ⟨hrouter, by rw [hrq.host]; exact hstep⟩
  have hrun'C := Machines.Rfc.Runs.snoc hrq.runs hstepH
  have hrun'CH : H.now q'.six = hostOf c e4 e6 g4 g6 := by rw [hq'six]; exact hrq.host
  have hrun' := runs_start_imp (fun _ h => h.1) hrun'C
  have hqr : q'.reasm = q.reasm := (IpLayerRuns.step_frame hstep (fun h => h)).1
  have hagedP' : q'.aged = s'.host.now.val := by
    rcases IpLayerRuns.step_aged hstep with hq | hq
    · rw [hq, hnow']; exact hrq.aged
    · cases hq
  have done : NoticeDone mem H c e4 e6 g4 g6 ct s l h now (.Parameters p_)
      (.linkMtu (RfcFormIpReading.ipLinkParametersOf p_)) s' q' := by
    refine { arrive := ?_, at_ := ?_, onTime := ?_, rel := ?_ }
    · show Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive mem s now (.Parameters p_) = ok (.Done, s')
      unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive
      rw [call_time_eq, bind_ok]
      change (do
        let h ← Host.link_parameters mem s.host p_
        let s1 ← Ip.router6 mem { s with host := h } (callNow now) p_.router
        let s2 ← Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.lower_progress mem s1
        ok (fictionet_core.layer.Arrival.Done, s2)) = _
      rw [hlp.run, bind_tc_ok, hr6, bind_tc_ok, hlower, bind_tc_ok]
    · exact fun x hx _ ht' => by simp only [List.mem_singleton] at hx; subst hx; cases ht'
    · exact onTime_of_runs mem H timed c e4 e6 g4 g6 s s' l _ q q' hrun hinv hrun'CH hrun' hinv' _
        (fun x hx _ ht' => by simp only [List.mem_singleton] at hx; subst hx; cases ht')
    · refine
        { runs := hrun'C
          host := hrun'CH
          inv := hinv'
          aged := hagedP'
          v6_entries := (by rw [hqr]; exact hrq.v6_entries)
          kept := ?_
          now_eq := ?_ }
      · exact kept_step hrun' hrq.kept
          (by simp [Machines.Calls.tookBelow, Machines.Calls.answer, RfcFormIpReading.ipReading, Whole.whole, Machines.Rfc.ofSteps])
          (by simp [Machines.Calls.tookAbove, Machines.Calls.answer, Whole.whole, Machines.Rfc.ofSteps])
          (by simp [Machines.Calls.ups, Machines.Calls.answer, Whole.whole, Machines.Rfc.ofSteps])
          (by simp [Machines.Calls.downs, Machines.Calls.answer, Whole.whole, Machines.Rfc.ofSteps])
      · rw [hnow', latest_append, latest_singleton_none _ _ rfl, ← hrq.now_eq]; simp
  have e : s'.host = host2 := hhost
  refine ⟨s', hq' ▸ done, ?_, ?_, ?_⟩
  · rw [e, ← hhost2]
    exact lower_progress_shape mem hlower
  · intro valid
    obtain ⟨mtu, payload, -⟩ := ite_eq_left valid ▸ fields
    rw [e]
    exact ⟨mtu, payload⟩
  · intro small
    have same : host2 = s.host := by simpa only [ite_eq_right (Nat.not_le.mpr small)] using fields
    rw [e, same]

end IpLayerTop
