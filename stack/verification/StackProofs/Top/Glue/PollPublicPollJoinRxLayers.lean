import StackProofs.Lemmas.LinkedRecords
import StackProofs.Top.Glue.PollPublicPollJoinNoUnit
import StackProofs.Top.Glue.PollPublicPollJoinRxIp
import StackProofs.Top.Glue.PollPublicPollJoinRxTcp
import StackProofs.Top.Glue.PollPublicPollJoinParts
import StackProofs.Top.Glue.PollConfiguredBundlePacks
import StackProofs.Top.Glue.PollNativeUnifiedIpAdmitted
import StackProofs.Top.Glue.PollEntryLinkNoticeReachability

/-! # The composition of the four layers from the state where a native step began

Each layer keeps the log and history it had when the step began in front
(`PublicJoinedSince`), and every call is at the time `T` of the stack. These are the
facts the composition asks for, for Link with IP and for both with TCP and UDP. Parts D
to F read their native step through them. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Calls
open StackHeadlineJoin StackIpTold StackIpLessons StackTcpQuiet
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes networkTakes networkTold transportsTakes transportsLearns)
open fictionet_interface_datagrams (IpSend)

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} (m : PublicModel p) (T : U64)

/-! The four layers at a model. -/

abbrev PublicLinkSince : StackDriven.LinkState → List PollLinkEv → Prop :=
  LayerSince (LinkNormalFrom m.base.link.Rel₁ m.linkLog) m.linkLog m.linkEvents

/-- IP's clock is at most the time of the calls, and no transport gave IP a unit. -/
abbrev PublicAtMost (p : PublicProfile) (T : U64) (ip : StackDriven.IpState p.R p.MB) (h : List PollIpEv) : Prop :=
  ip.host.now.val ≤ callTime T ∧ NoUnitAbove h

/-- IP, with its clock at most `T`, and nothing to send. -/
abbrev PublicIpSince (s : StackDriven.IpState p.R p.MB) (h : List PollIpEv) : Prop :=
  LayerSince (PublicIpKept m) m.ipLog m.ipEvents s h ∧ PublicAtMost p T s h

abbrev PublicTcpSince : fictionet_layer_tcp.Tcp p.TM p.B p.G p.C p.O → List TcpLayerTopJoin.LayerEvSettle → Prop :=
  LayerTimed (TcpLayerTopJoin.OpenResolutionRelWithSettle p.tcp.fictionet_layer_tcpmemoryMemoryInst
    p.storage.tcpLayer m.base.tcpCfg m.base.tcpKey m.base.cookieKey m.base.mtu) m.tcpRules T m.tcpLog m.tcpEvents

local notation "PTcp" => p.tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "PUdp" => p.udp.fictionet_layer_udpmemoryMemoryInst
local notation "NetInv" => ChainInv linkTakes (ipStill p.R p.MB) (PublicLinkSince m) (PublicIpSince m T)
local notation "TransportInv" => PairInv ipUpRouted (PublicTcpSince m T) (PublicUdpOn m)

variable {m T}

theorem publicTcp_lawful : Lawful (tcpTakes PTcp) (TcpLayerTopJoin.tcpHostApiWithSettleOn PTcp m.base.mtu)
    TcpProtoSpec.maxIpPayload TcpProtoSpec.HostCalls.tcpBack (fun _ _ => True) (PublicTcpSince m T) (fun _ _ => True)
    (fun rq len => len = rq.payload.val) (fun now => now = T) (fun _ _ => False)
    (evidenceOk (some (TcpProtoSpec.HostCalls.tcpArrivalEvidence m.base.mtu))) :=
  StackGlue.Poll.MeetsRfc.lawful_timed (meetsRfc_strengthen_sizedDown_noUnit
    TcpLayerTopJoin.tcp_meets_open_resolution_with_settle TcpLayerTopJoin.tcpReadingWithSettle_down_len) T _ _

theorem publicTcp_answers : Answers (tcpTakes PTcp) (fun _ _ => True) (PublicTcpSince m T) (fun now => now = T)
    (evidenceOk (some (TcpProtoSpec.HostCalls.tcpArrivalEvidence m.base.mtu))) :=
  StackGlue.Poll.MeetsRfc.answers_timed TcpLayerTopJoin.tcp_meets_open_resolution_with_settle T _ _

theorem publicLink_lawful : Lawful linkTakes linkApi (_root_.Link.Calls.linkMaxFrameFor m.base.mtu) (fun _ _ => True)
    RfcFormIpReading.ipBack (PublicLinkSince m) _root_.Link.Calls.linkSized
    (_root_.Link.Calls.linkSizedDownFor m.base.mtu) (fun _ => True) (fun _ _ => False) (evidenceOk none) :=
  StackGlue.Poll.MeetsRfc.lawful_since (m.base.normalLinkPack m.linkLog).m₁ _ _

theorem publicLink_answers : Answers linkTakes RfcFormIpReading.ipBack (PublicLinkSince m) (fun _ => True)
    (evidenceOk none) :=
  StackGlue.Poll.MeetsRfc.answers_since (m.base.normalLinkPack m.linkLog).m₁ _ _

/-- Reading the lookup a request waits for changes nothing in Link. -/
theorem publicLink_resolving {s : StackDriven.LinkState} {h : List PollLinkEv}
    (rq : fictionet_interface_packets.Frame U32) (at_ : PublicLinkSince m s h) :
    ∃ token, linkTakes.LayerInst.resolving_v6 s rq = ok (token, s) ∧
      PublicLinkSince m s (h ++ token.toList.map fun t => Ev.resolving t.val) := by
  obtain ⟨es, rel⟩ := at_
  obtain ⟨token, run, next⟩ := (m.base.normalLinkPack m.linkLog).resolving rq rel
  have next : LinkNormalFrom m.base.link.Rel₁ m.linkLog s _ _ := next
  exact ⟨token, run, es, by simpa only [List.append_assoc] using next⟩

/-! Link with IP -/

theorem publicInner_lessons : JoinLessons linkTakes (ipStill p.R p.MB) linkTold (ipLearns (ipMem p.R p.MB))
    (PublicLinkSince m) (PublicIpSince m T) RfcFormIpReading.ipBack (pairBack TcpProtoSpec.HostCalls.tcpBack)
    (fun now => now = T) (fun _ => False) :=
  JoinLessons.of_stutter (ipLearns_stutter (ipMem p.R p.MB))

theorem publicInner_calls : JoinCalls linkTakes.LayerInst (ipStill p.R p.MB).LayerInst (PublicIpSince m T) where
  want := link_want_retry
  defer := fun deferred ⟨⟨l, rel⟩, clock⟩ retry => by
    obtain ⟨v, run, kept⟩ := (publicIpBoundary m).still.deferredFor retry deferred rel
    exact ⟨v, run, ⟨l, kept⟩, by rw [ip_deferred_for_keeps_now run, ← ip_deferred_keeps_now deferred]; exact clock.1, clock.2⟩
  progress := fun ⟨⟨l, rel⟩, clock⟩ => by
    obtain ⟨v, run, kept⟩ := (publicIpBoundary m).still.lowerProgress rel
    exact ⟨v, run, ⟨l, kept⟩, by rw [ip_lower_progress_keeps_now run]; exact clock.1, clock.2⟩

theorem publicInner_lookups : JoinResolution linkTakes (ipStill p.R p.MB) (PublicLinkSince m) (PublicIpSince m T)
    (fun now => now = T) where
  takeFailed rel := ⟨none, _, rfl, by simpa using rel⟩
  failed token _ _ _ := fun ⟨⟨l, rel⟩, clock⟩ =>
    ⟨_, rfl, ⟨l, by simpa only [List.append_assoc] using (publicIpBoundary m).still.recordFailed token rel⟩, clock.1,
      clock.2.append (by simp [NoUnitAbove])⟩
  resolving rq := fun rel => by
    obtain ⟨token, run, kept⟩ := publicLink_resolving rq rel
    exact ⟨token, _, run, kept⟩
  waiting token _ _ _ deferred := fun ⟨⟨l, rel⟩, clock⟩ _ _ _ =>
    ⟨_, _, rfl, deferred, ⟨l, by
      rw [← List.append_assoc] at rel ⊢
      exact (publicIpBoundary m).still.recordWaiting token rel⟩, clock.1,
      fun asked octets here => clock.2 asked octets (by simpa using here)⟩

section Ip

variable (spec : PublicIpSpec p) (linkMtu : m.base.linkCfg.deviceMtu = m.base.mtu.val) (cap : T.val < U64.max)

/-- A reached IP has an MTU that IP can have. -/
theorem publicIp_mtu {s : StackDriven.IpState p.R p.MB} {h : List PollIpEv} (at_ : LayerSince (PublicIpKept m) m.ipLog m.ipEvents s h) :
    m.base.mtu.val ≤ 65535 := by
  obtain ⟨l, ⟨⟨c, _, _, _, _, _, rel⟩, _⟩, _⟩ := at_
  have small := rel.inv.shadowRouted.cfgOk.mtu_le
  rw [rel.cfgBase] at small
  rw [← m.base.ipMtu]
  exact small

include spec cap in
theorem publicIp_lawful : Lawful (ipStill p.R p.MB) (ipApi (ipMem p.R p.MB)) RfcFormIpReading.ipMaxPacketLen
    RfcFormIpReading.ipBack (pairBack TcpProtoSpec.HostCalls.tcpBack) (PublicIpSince m T)
    (fun rq n => n = rq.payload.val) _root_.Link.Calls.linkSized (fun now => now = T) (fun _ _ => False)
    (evidenceOk (some (linkSixNoticeMtuOk m.base.mtu))) (some (fun _ => False)) := by
  have laws := lawful_no_unit <| lawful_still (out := ipOwedOutputs m.ipLog) (spec m).kept (fun _ _ => (spec m).lawful_since cap) m.ipLog m.ipEvents
  rwa [ipBackUp_eq_pairBack] at laws

include spec cap in
theorem publicIp_answers : Answers (ipStill p.R p.MB) (pairBack TcpProtoSpec.HostCalls.tcpBack) (PublicIpSince m T)
    (fun now => now = T) (evidenceOk (some (linkSixNoticeMtuOk m.base.mtu))) := by
  have laws := answers_no_unit <| answers_still (out := ipOwedOutputs m.ipLog) (spec m).kept (fun _ _ => (spec m).answers_since cap) m.ipLog m.ipEvents
  rwa [ipBackUp_eq_pairBack] at laws

include spec cap in
/-- A path report told to IP is a call in its history. -/
theorem publicIp_told {s : StackDriven.IpState p.R p.MB} {h : List PollIpEv}
    (report : fictionet_interface_datagrams.TooBig) (at_ : PublicIpSince m T s h) :
    ∃ s' q a, (ipTold (ipMem p.R p.MB)).told s T report = ok s' ∧
      PublicIpSince m T s' (h ++ [.above (.call q), .up (.answer a)]) ∧ ipLessonCall q = true ∧
      ipLessonAnswer a = true := by
  obtain ⟨x, s', called, kept⟩ := (publicIp_lawful spec cap).call T rfl (.pathTooBig report) trivial at_
  change (do let written ← fictionet_layer_ip.Ip.path_too_big (ipMem p.R p.MB) s T report; ok (.taken, written)) =
    ok (x, s') at called
  obtain ⟨w, told, same⟩ := Library.bind_ok_inv called
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj same
  exact ⟨w, _, _, told, kept, rfl, rfl⟩

include linkMtu in
/-- Link hands up a notice only on a device that can carry IPv6. -/
theorem publicLink_hands : HandsOff (PublicLinkSince m) (evidenceOk (some (linkSixNoticeMtuOk m.base.mtu))) := by
  rintro s h x ⟨es, rel⟩ here
  have rel₁ := rel.1
  rw [m.base.linkRel] at rel₁
  exact configuredLinkRelForMedium_hands_six_notice_mtu m.base.medium linkMtu s _ x ⟨_, rel₁⟩
    (List.mem_append_right _ here)

include spec linkMtu cap in
/-- Link with IP. The header of a transport's unit is not read here. -/
theorem publicNet_lawful : Lawful (networkStill p.R p.MB) (chainApi (ipApi (ipMem p.R p.MB)))
    (_root_.Link.Calls.linkMaxFrameFor m.base.mtu + RfcFormIpReading.ipMaxPacketLen) (fun _ _ => True)
    (pairBack TcpProtoSpec.HostCalls.tcpBack) NetInv (fun rq n => n = rq.payload.val)
    (_root_.Link.Calls.linkSizedDownFor m.base.mtu) (fun now => now = T)
    (ChainInside linkTakes (ipStill p.R p.MB) (fun _ _ => False) (fun _ _ => False)) (fun _ => True)
    (some (fun _ => False)) := by
  have link := Lawful.weaken_okT (okT' := fun now => now = T) (fun _ _ => trivial) (publicLink_lawful (m := m))
  have answers := Answers.weaken_okT (okT' := fun now => now = T) (fun _ _ => trivial) (publicLink_answers (m := m))
  have ip := publicIp_lawful (m := m) spec cap
  have hands := publicLink_hands linkMtu
  have lessons := publicInner_lessons (m := m) (T := T)
  have decision : ∀ {s h} (rq : IpSend U32 Unit), PublicIpSince m T s h →
      ∃ answer prepared, (ipStill p.R p.MB).LayerInst.header s rq = ok (answer, prepared) ∧
        PublicIpSince m T prepared h := fun rq at_ => by
    obtain ⟨answer, run⟩ := (spec m).header_since rq (l₀ := m.ipLog) (h₀ := m.ipEvents) ⟨at_.1.imp fun _ rel => rel.1, at_.2.1⟩
    exact ⟨answer, _, run, at_⟩
  refine ⟨chain_arrive lessons.toHeldLessons link answers ip hands,
    chain_pull lessons.toHeldLessons.toLessons publicInner_lookups link answers ip hands,
    chain_call ip, fun _ _ impossible => impossible.elim,
    chain_want_of_header_decision (tells := linkTold) (learns := ipLearns (ipMem p.R p.MB)) link ip decision,
    fun {s h} now ok inv => ?_, ?_, chain_wake link ip⟩
  · have small := publicIp_mtu (m := m) inv.choose_spec.choose_spec.2.1.1
    exact chain_prepare (tells := linkTold) (learns := ipLearns (ipMem p.R p.MB)) publicInner_calls publicInner_lookups
      link ip ((Nat.le_add_right _ _).trans (iface_bounds_le_usize_max m.base.mtu small)) now ok inv
  rintro s h ⟨h₁, h₂, i₁, i₂, lk, eb, ev, ed, eu, ea, eh, dk⟩
  obtain ⟨next, ran, kept⟩ := ip.unblocked i₂
  change fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unblocked
    (ipMem p.R p.MB) s.upper = ok next at ran
  exact ⟨{ s with upper := next },
    by simp [layer.Chain.Insts.Fictionet_coreLayerLayer.unblocked, ran],
    h₁, h₂, i₁, kept, lk, eb, ev, ed, eu, ea, eh, dk⟩

include spec linkMtu cap in
theorem publicNet_answers : Answers (networkStill p.R p.MB) (pairBack TcpProtoSpec.HostCalls.tcpBack) NetInv
    (fun now => now = T) :=
  chain_answers (tells := linkTold) (learns := ipLearns (ipMem p.R p.MB)) publicInner_lessons publicInner_lookups
    (Lawful.weaken_okT (fun _ _ => trivial) publicLink_lawful) (Answers.weaken_okT (fun _ _ => trivial) publicLink_answers)
    (publicIp_lawful spec cap) (publicIp_answers spec cap) (publicLink_hands linkMtu)

theorem publicNet_take_failed {s : Network p.R p.MB} {H} (related : NetInv s H) :
    ∃ token next, (networkStill p.R p.MB).LayerInst.take_failed_v6 s = ok (token, next) ∧
      NetInv next (H ++ token.toList.map fun t => Ev.failedUp t.val) :=
  chain_take_failed (tells := linkTold) (learns := ipLearns (ipMem p.R p.MB))
    (fun ⟨⟨l, rel⟩, clock⟩ => by
      obtain ⟨token, next, took, kept⟩ := (publicIpBoundary m).still.takeFailedV6 rel
      have same : next.host.now = _ := congrArg (·.now) (ip_take_failed_v6_keeps_now took)
      exact ⟨token, next, took, ⟨l, by simpa only [List.append_assoc] using kept⟩, by rw [same]; exact clock.1,
        clock.2.append (by cases token <;> simp [NoUnitAbove])⟩)
    related

include spec in
theorem publicNet_resolving {s : Network p.R p.MB} {H} (rq : IpSend U32 Unit) (related : NetInv s H) :
    ∃ token next, (networkStill p.R p.MB).LayerInst.resolving_v6 s rq = ok (token, next) ∧
      NetInv next (H ++ token.toList.map fun t => Ev.resolving t.val) := by
  obtain ⟨h₁, h₂, r₁, r₂, lk, eb, ev, ed, eu, ea, eh, dk⟩ := related
  obtain ⟨so, ehd⟩ := (spec m).header_since rq (l₀ := m.ipLog) (h₀ := m.ipEvents) ⟨r₂.1.imp fun _ rel => rel.1, r₂.2.1⟩
  change fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.header
    (ipMem p.R p.MB) s.upper rq = ok (so, s.upper) at ehd
  cases so with
  | Now inner =>
    obtain ⟨o, er, after⟩ := publicLink_resolving inner.requested r₁
    change fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.resolving_v6
      StackEffect.Tx.linkMem s.lower inner.requested = ok (o, s.lower) at er
    refine ⟨o, { s with lower := s.lower, upper := s.upper }, ?_, _, h₂, after, r₂, ?_⟩
    · simp only [layer.Chain.Insts.Fictionet_coreLayerLayer.resolving_v6, ehd, er, bind_ok, uncurry_apply_pair]
    cases o with
    | none => simpa using (⟨lk, eb, ev, ed, eu, ea, eh, dk⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _)
    | some t =>
      refine ⟨⟨?_, ?_, ?_, ?w⟩, ?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?r, ?_⟩⟩
      case w => intro x hx; simp [lk.waiting hx]
      case r =>
        intro x hx; simp at hx
        rcases hx with hx | rfl
        · have hx' := dk.resolving hx; simp at hx'; rcases hx' with hx' | hx' <;> simp [hx']
        · simp
      all_goals simp [lk.up, lk.down, lk.failed, eb, ev, ed, eu, ea, eh, dk.lower, dk.upper, dk.failed]
  | Later =>
    refine ⟨none, s, ?_, h₁, h₂, r₁, r₂, ?_⟩
    · simp only [layer.Chain.Insts.Fictionet_coreLayerLayer.resolving_v6, ehd,
        layer.Layer.resolving_v6.default, bind_ok, uncurry_apply_pair]
    · simpa using (⟨lk, eb, ev, ed, eu, ea, eh, dk⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _)
  | Never _ =>
    refine ⟨none, s, ?_, h₁, h₂, r₁, r₂, ?_⟩
    · simp only [layer.Chain.Insts.Fictionet_coreLayerLayer.resolving_v6, ehd, bind_ok, uncurry_apply_pair]
    · simpa using (⟨lk, eb, ev, ed, eu, ea, eh, dk⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _)

/-! Both with TCP and UDP -/

variable (udpLaws : PublicUdpLawfulSince p)

include spec cap udpLaws in
theorem publicOuter_lessons : JoinLessons (networkStill p.R p.MB) (transportsTakes PTcp PUdp)
    (networkTold p.R p.MB) (transportsLearns PTcp PUdp) (Unlessoned ipLessonCall ipLessonAnswer NetInv) TransportInv
    (pairBack TcpProtoSpec.HostCalls.tcpBack) (pairBackUp (fun _ _ => True) (fun _ _ => True))
    (fun now => now = T) (fun _ => True) := by
  have whole : JoinLessons (StackDriven.Prepare.networkTakes p.R p.MB) (transportsTakes PTcp PUdp)
      (networkTold p.R p.MB) (transportsLearns PTcp PUdp) (Unlessoned ipLessonCall ipLessonAnswer
        (ChainInv linkTakes (StackDriven.Prepare.ipTakes p.R p.MB) (PublicLinkSince m) (PublicIpSince m T))) TransportInv
      (pairBack TcpProtoSpec.HostCalls.tcpBack) (pairBackUp (fun _ _ => True) (fun _ _ => True))
      (fun now => now = T) (fun _ => True) :=
    link_ip_lessons_below (ipMem p.R p.MB) (valid := fun _ => True)
      (LearnsQuiet.pair
        (tcp_learns_quiet_of (fun ⟨l, rel, stamped⟩ => ⟨l, rel.with_too_big none, stamped⟩) (fun _ _ _ => trivial))
        (configured_udp_learns_quiet PUdp (fun at_ => (udpLaws m).2.2.2.2 at_) (fun _ _ _ => trivial)))
      (by rintro s h now x rfl at_ -; exact publicIp_told spec cap x at_)
  exact { whole with release := fun time held ran reached ok => whole.release time ⟨held.drop, held.held⟩ ran reached ok }

include spec udpLaws in
theorem publicOuter_lookups : JoinResolution (networkStill p.R p.MB) (transportsTakes PTcp PUdp) NetInv TransportInv
    (fun now => now = T) := by
  apply JoinResolution.pairUpperResolving
  · intro _ _ related; exact publicNet_take_failed related
  · intro _ _ rq related; exact publicNet_resolving spec rq related
  · rintro _ _ _ _ _ now token _ took time ⟨l, rel, stamped⟩
    obtain rfl : now = T := time
    obtain ⟨next, es, run, kept, timed, onTime⟩ := TcpLayerTopJoin.tcp_resolution_failed_with_settle now token
      (link_ip_failed_token (ipMem p.R p.MB) linkTold (ipLearns (ipMem p.R p.MB)) took).2 rel
    exact ⟨next, run, .grow stamped kept timed onTime⟩
  · intro _ _ _ _ _ now token _ _ _ related
    exact (udpLaws m).2.2.1 now token related
  · rintro _ _ _ _ _ _ _ _ now hd token _ receipt time ⟨_, before, _⟩ prepared ⟨l, ready, stamped⟩ _
    obtain rfl : now = T := time
    obtain ⟨marked, next, es, marks, defers, kept, timed, onTime⟩ :=
      TcpLayerTopJoin.tcp_resolution_waiting_with_settle TcpLayerTopJoin.tcp_prepare_keeps token
        (link_ip_resolution_token (ipMem p.R p.MB) linkTold (ipLearns (ipMem p.R p.MB)) hd.requested receipt).1
        ⟨_, before⟩ prepared ready
    exact ⟨marked, next, marks, defers, .grow stamped kept timed onTime⟩
  · intro _ _ _ _ _ _ _ _ _ hd token _ receipt _ before prepared ready _
    exact (udpLaws m).2.2.2.1 token before prepared
      (link_ip_resolution_token (ipMem p.R p.MB) linkTold (ipLearns (ipMem p.R p.MB)) hd.requested receipt).2 ready

theorem publicOuter_retries : JoinCalls (networkStill p.R p.MB).LayerInst (transportsTakes PTcp PUdp).LayerInst
    TransportInv :=
  JoinCalls.defaults (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)

include udpLaws in
theorem publicTransports_lawful : Lawful (transportsTakes PTcp PUdp)
    (pairApi (TcpLayerTopJoin.tcpHostApiWithSettleOn PTcp m.base.mtu) (publicUdpPollApi p))
    (max TcpProtoSpec.maxIpPayload Udp.maxLength) (pairBack TcpProtoSpec.HostCalls.tcpBack)
    (pairBackUp (fun _ _ => True) (fun _ _ => True)) TransportInv (pairSized (fun _ _ => True) (fun _ _ => True))
    (fun rq len => len = rq.payload.val) (fun now => now = T)
    (PairInside (tcpTakes PTcp) (udpTakes PUdp) (fun _ _ => False) (fun _ _ => False))
    (fun b => evidenceOk (some (TcpProtoSpec.HostCalls.tcpArrivalEvidence m.base.mtu)) b ∧
      evidenceOk (some Udp.Host.udpArrivalEvidence) b) :=
  pair_lawful (num := ipUpRouted) publicTcp_lawful
    (Lawful.weaken_okT (fun _ _ => trivial) (udpLaws m).1) (fun _ _ => rfl) (fun _ _ => rfl) ipUpRouted_total

include udpLaws in
theorem publicTransports_answers : Answers (transportsTakes PTcp PUdp) (pairBackUp (fun _ _ => True) (fun _ _ => True))
    TransportInv (fun now => now = T)
    (fun b => evidenceOk (some (TcpProtoSpec.HostCalls.tcpArrivalEvidence m.base.mtu)) b ∧
      evidenceOk (some Udp.Host.udpArrivalEvidence) b) :=
  pair_answers (num := ipUpRouted) publicTcp_lawful
    (Lawful.weaken_okT (fun _ _ => trivial) (udpLaws m).1)
    publicTcp_answers
    (Answers.weaken_okT (fun _ _ => trivial) (udpLaws m).2.1) ipUpRouted_total

/-- What IP hands up, TCP and UDP can take: the evidence for a datagram is in the whole
history of IP and, on a device too small for IPv6, of Link. `linked` is what passed
between the two before the step began. -/
theorem publicNet_hands (linked : LinkedRecords m.linkEvents m.ipEvents) :
    HandsOff NetInv (fun x => evidenceOk (some (TcpProtoSpec.HostCalls.tcpArrivalEvidence m.base.mtu)) x ∧
      evidenceOk (some Udp.Host.udpArrivalEvidence) x) := by
  rintro s H x ⟨h₁, h₂, ⟨linkLog, link⟩, ⟨⟨ipLog, ip, -⟩, -⟩, lk, -, -, -, upIp, -⟩ here
  have inner : Ev.up (.record x) ∈ h₂ := by
    have out : Told.record x ∈ outs H := List.mem_filterMap.mpr ⟨_, here, rfl⟩
    rw [upIp] at out
    obtain ⟨e, he, ee⟩ := List.mem_filterMap.mp out
    cases e <;> simp only [Ev.asUp, Option.some.injEq, reduceCtorEq] at ee
    subst ee
    exact he
  have whole : Ev.up (.record x) ∈ m.ipEvents ++ h₂ := List.mem_append_right _ inner
  have udpOk := ip_hands_udp_evidence_of_kept (Rel₂ := IpNativeUnifiedRel (R := p.R) (MB := p.MB) m.base.ipCfg [] [] []
    publicInitialSix m.base.ipStart) (fun rel => rel.kept) _ _ x ⟨_, ip.1⟩ whole
  refine ⟨?_, udpOk⟩
  cases x with
  | ProbeDue _ _ => trivial
  | Upward value =>
    cases value with
    | Error _ _ => trivial
    | Transport protocol datagram =>
      cases ends : datagram.endpoints with
      | V4 _ _ => simp [evidenceOk, TcpProtoSpec.HostCalls.tcpArrivalEvidence, ends]
      | V6 a b =>
        simp only [evidenceOk, TcpProtoSpec.HostCalls.tcpArrivalEvidence, ends, TcpProtoSpec.HostCalls.tcpV6Device]
        by_cases large : 1280 ≤ m.base.mtu.val
        · exact .inr large
        obtain ⟨bytes, mc, took⟩ := ip.1.v6_transport_from_below whole ends
        have records : LinkedRecords (m.linkEvents ++ h₁) (m.ipEvents ++ h₂) := LinkedRecords.append linked lk.records
        have up := StackJoinParts.handed_up_of_came records (List.mem_filterMap.mpr ⟨_, took, rfl⟩)
        exact .inr (m.base.link.handsV6 (Nat.lt_of_not_ge large) _ _ _ ⟨_, link.1⟩ up bytes mc rfl)

end Ip

#print axioms publicNet_lawful
#print axioms publicNet_answers
#print axioms publicOuter_lessons
#print axioms publicOuter_lookups
#print axioms publicTransports_lawful
#print axioms publicTransports_answers
#print axioms publicNet_hands

end StackGlue.Poll
