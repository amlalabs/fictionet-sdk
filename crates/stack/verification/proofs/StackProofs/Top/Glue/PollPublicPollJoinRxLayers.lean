import StackProofs.Lemmas.LinkedRecords
import StackProofs.Top.Glue.PollPublicPollJoinLinkArpLaws
import StackProofs.Top.Glue.PollPublicPollJoinNoUnit
import StackProofs.Top.Glue.PollPublicPollJoinRxIp
import StackProofs.Top.Glue.PollPublicPollJoinRxTcp
import StackProofs.Top.Glue.PollPublicPollJoinParts
import StackProofs.Top.Glue.PollConfiguredBundlePacks
import StackProofs.Top.Glue.PollNativeUnifiedIpAdmitted
import StackProofs.Top.Glue.PollNativeUnifiedIpWrapOutside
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

variable {p : PublicProfile} (m : PublicModel p) {host : fictionet_layer_tcp.Tcp p.TM p.B p.G p.C p.O} (T : U64)

/-! The four layers at a model. -/

/-- IP's clock is at most the time of the calls, and no transport gave IP a unit. -/
abbrev PublicAtMost (p : PublicProfile) (T : U64) (ip : StackDriven.IpState p.ip) (h : List PollIpEv) : Prop :=
  ip.host.now.val ≤ callTime T ∧ NoUnitAbove h

/-- IP, with its clock at most `T`, and nothing to send. -/
abbrev PublicIpSince (s : StackDriven.IpState p.ip) (h : List PollIpEv) : Prop :=
  LayerTimed (PublicIpKept m) m.ipClockRules T m.ipLog m.ipEvents s h ∧ PublicAtMost p T s h

local notation "PTcp" => p.tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "PUdp" => p.udp.fictionet_layer_udpmemoryMemoryInst
local notation:max "NetInv" takes:max => ChainInv p.link.takes (ipStill p.ip) (PublicLinkSince m T takes) (PublicIpSince m T)
local notation "PairSince" => PairInv ipUpRouted (PublicTcpSince m host T) (PublicUdpSince m)

variable {m T} {takes : Prop} {links : p.link.State → List PollLinkEv → Prop}

/-- Link related to its log, at the events of the model with those since the step began. -/
theorem PublicLinkSince.related {link : p.link.State} {h : List PollLinkEv} :
    PublicLinkSince m T takes link h → ∃ s l, m.base.link.Rel₁ s l (m.linkEvents ++ h) :=
  fun ⟨_, ⟨rel, _⟩, _⟩ => ⟨_, _, rel.1.1⟩

theorem publicTcp_lawful : Lawful (tcpTakes PTcp) (TcpLayerTopJoin.tcpHostApiWithSettleOn PTcp (fun _ => none) m.base.mtu).noCalls
    TcpProtoSpec.maxIpPayload TcpProtoSpec.HostCalls.tcpBack (fun _ _ => True) (PublicTcpSince m host T) (fun _ _ => True)
    (fun rq len => len = rq.payload.val) (fun now => now = T) (fun _ _ => False)
    (evidenceOk (some (TcpProtoSpec.HostCalls.tcpArrivalEvidence m.base.mtu))) :=
  lawful_no_call (fun rq => nomatch rq) (StackGlue.Poll.MeetsRfc.lawful_timed (meetsRfc_strengthen_sizedDown_noUnit
    tcp_since_meets_rfc TcpLayerTopJoin.tcpReadingWithSettle_down_len) T _ _)

/-- Reading the lookup a request waits for changes nothing in Link. -/
theorem publicLink_resolving {s : p.link.State} {h : List PollLinkEv}
    (rq : fictionet_interface_packets.Frame U32) (at_ : PublicLinkSince m T takes s h) :
    ∃ token, p.link.takes.LayerInst.resolving_v6 s rq = ok (token, s) ∧
      PublicLinkSince m T takes s (h ++ token.toList.map fun t => Ev.resolving t.val) := by
  obtain ⟨es, ⟨rel, arp, placed⟩, st⟩ := at_
  obtain ⟨token, run, next⟩ := (m.base.leftNormalLinkPack m.linkLog).resolving rq rel
  have next : LinkLeftNormalFrom m.base.medium m.base.link.r₁ m.base.link.Rel₁ m.linkLog s _ _ := next
  exact ⟨token, run, es, ⟨by simpa only [List.append_assoc] using next, arp, placed⟩, st⟩

/-! Link with IP -/

theorem publicInner_lessons : JoinLessons (receiving p.link.takes) (ipStill p.ip) linkTold (ipLearns (ipMem p.ip))
    (PublicLinkSince m T takes) (PublicIpSince m T) RfcFormIpReading.ipBack (pairBack TcpProtoSpec.HostCalls.tcpBack)
    (fun now => now = T) (fun _ => False) :=
  JoinLessons.of_stutter (ipLearns_stutter (ipMem p.ip))

theorem publicInner_lookups : JoinResolution (receiving p.link.takes) (ipStill p.ip) (PublicLinkSince m T takes) (PublicIpSince m T)
    (fun now => now = T) where
  takeFailed rel := ⟨none, _, rfl, by simpa using rel⟩
  failed token _ _ _ := fun ⟨⟨l, rel, st⟩, clock⟩ =>
    ⟨_, rfl, ⟨l, by simpa only [List.append_assoc] using (publicIpBoundary m).still.recordFailed token rel, st⟩, clock.1,
      clock.2.append (by simp [NoUnitAbove])⟩
  resolving rq := fun rel => by
    obtain ⟨token, run, kept⟩ := publicLink_resolving rq rel
    exact ⟨token, _, run, kept⟩
  waiting token _ _ _ deferred := fun ⟨⟨l, rel, st⟩, clock⟩ _ _ _ =>
    ⟨_, _, rfl, deferred, ⟨l, by
      rw [← List.append_assoc] at rel ⊢
      exact (publicIpBoundary m).still.recordWaiting token rel, st⟩, clock.1,
      fun asked octets here => clock.2.1 asked octets (by simpa using here),
      fun asked here => clock.2.2 asked (by simpa using here)⟩

section Ip

variable (spec : PublicIpSpec p) (linkMtu : m.base.linkCfg.deviceMtu = m.base.mtu.val) (cap : T.val < U64.max)

/-- A reached IP has an MTU that IP can have. -/
theorem publicIp_mtu {s : StackDriven.IpState p.ip} {h : List PollIpEv}
    (at_ : LayerTimed (PublicIpKept m) m.ipClockRules T m.ipLog m.ipEvents s h) :
    m.base.mtu.val ≤ 65535 := by
  obtain ⟨l, ⟨⟨⟨c, _, _, _, _, _, rel⟩, _⟩, _⟩, _⟩ := at_
  have small := rel.inv.cfgOk.mtu_le
  rw [rel.cfgBase] at small
  rw [← m.base.ipMtu]
  exact small

/-- What IP wraps for the link crosses nothing inside the host. -/
theorem publicIp_wraps {C : StackDriven.IpState p.ip → Prop} (ceiling : ∀ {s}, C s → s.host.now.val ≤ callTime T) :
    WrapsOutside m.ipClockRules T (PublicIpRel m) C (fun rq n => n = rq.payload.val) (fun now => now = T) := by
  rintro s prepared s' l h rq hd now out out' rel clock rfl header fits sized run
  obtain ⟨es, reached, outside, at_, onTime⟩ := IpNativeUnifiedRel.wrap_outside rel (ceiling clock) header fits sized run
  exact ⟨es, reached, outside, (Stamped.refl l now).grow at_ onTime⟩

/-- What the link refuses of a transport is none that IP owed. -/
theorem publicIp_refuses : RefusesOutside m.ipClockRules T (PublicIpRel m) (fun now => now = T) := by
  rintro s prepared l h rq hd now why g selected rel rfl header run
  obtain ⟨es, reached, silent, at_, onTime⟩ := IpNativeUnifiedRel.refuses_outside rel header run
  exact ⟨es, reached, silent, (Stamped.refl l now).grow at_ onTime⟩

include spec cap in
theorem publicIp_lawful : Lawful (ipStill p.ip) (ipApi (ipMem p.ip)) RfcFormIpReading.ipMaxPacketLen
    RfcFormIpReading.ipBack (pairBack TcpProtoSpec.HostCalls.tcpBack) (PublicIpSince m T)
    (fun rq n => n = rq.payload.val) _root_.Link.Calls.linkSized (fun now => now = T) (fun _ _ => False)
    (evidenceOk (some (linkSixNoticeMtuOk m.base.mtu))) (some (fun _ => False)) := by
  have laws := lawful_no_unit <| lawful_still (out := ipOffTurn m.ipLog) (fun rel => rel.1.kept)
      (fun _ _ => (spec m).lawful_since cap)
    (publicIp_wraps id) publicIp_refuses m.ipLog m.ipEvents
  rwa [ipBackUp_eq_pairBack] at laws

include spec cap in
theorem publicIp_answers : Answers (ipStill p.ip) (pairBack TcpProtoSpec.HostCalls.tcpBack) (PublicIpSince m T)
    (fun now => now = T) (evidenceOk (some (linkSixNoticeMtuOk m.base.mtu))) := by
  have laws := answers_no_unit <| answers_still (out := ipOffTurn m.ipLog) (fun rel => rel.1.kept)
      (fun _ _ => (spec m).answers_since cap)
    m.ipLog m.ipEvents
  rwa [ipBackUp_eq_pairBack] at laws

include spec cap in
/-- A path report told to IP is a call in its history. -/
theorem publicIp_told {s : StackDriven.IpState p.ip} {h : List PollIpEv}
    (report : fictionet_interface_datagrams.TooBig) (at_ : PublicIpSince m T s h) :
    ∃ s' q a, (ipTold (ipMem p.ip)).told s T report = ok s' ∧
      PublicIpSince m T s' (h ++ [.above (.call q), .up (.answer a)]) ∧ ipLessonCall q = true ∧
      ipLessonAnswer a = true := by
  obtain ⟨x, s', called, kept⟩ := (publicIp_lawful spec cap).call T rfl (.pathTooBig report) trivial at_
  change (do let written ← fictionet_layer_ip.Ip.path_too_big (ipMem p.ip) s T report; ok (.taken, written)) =
    ok (x, s') at called
  obtain ⟨w, told, same⟩ := Library.bind_ok_inv called
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj same
  exact ⟨w, _, _, told, kept, rfl, rfl⟩

include linkMtu in
/-- Link hands up a notice only on a device that can carry IPv6. -/
theorem publicLink_hands : HandsOff (PublicLinkSince m T takes) (evidenceOk (some (linkSixNoticeMtuOk m.base.mtu))) := by
  rintro s h x ⟨es, ⟨rel, _⟩, -⟩ here
  have rel₁ := rel.1.1
  rw [m.base.linkRel] at rel₁
  exact configuredLinkRelForMedium_hands_six_notice_mtu m.base.medium linkMtu s _ x ⟨_, rel₁⟩
    (List.mem_append_right _ here)

include spec linkMtu cap in
/-- Link with IP, in a step that only receives. -/
theorem publicNet_lawful : Lawful (receiving (networkStill p.link p.ip)) (chainApi (ipApi (ipMem p.ip))).noCalls
    (_root_.Link.Calls.linkMaxFrameFor m.base.mtu + RfcFormIpReading.ipMaxPacketLen) (fun _ _ => True)
    (pairBack TcpProtoSpec.HostCalls.tcpBack) (NetInv takes) (fun rq n => n = rq.payload.val)
    (_root_.Link.Calls.linkSizedDownFor m.base.mtu) (fun now => now = T) (fun _ _ => False) (fun _ => True)
    (some (fun _ => False)) := by
  have link := publicLink_receiving (m := m) (T := T) (takes := takes)
  have answers := receiving_answers (publicLink_answers (m := m) (T := T) (takes := takes))
  have ip := publicIp_lawful (m := m) spec cap
  have hands := publicLink_hands (m := m) (T := T) (takes := takes) linkMtu
  have lessons := (publicInner_lessons (m := m) (T := T) (takes := takes)).toHeldLessons
  refine receiving_lawful (fun now time b ok inv => ?_)
    (chain_pull lessons.toLessons publicInner_lookups link answers ip hands)
  obtain ⟨a, next, ran, hands, ⟨ls, kept, held⟩ | offered⟩ := chain_arrive lessons link answers ip hands now time b ok inv
  · exact ⟨a, next, ran, hands, .inl ⟨ls, kept, fun is => ⟨(held is).drop, (held is).held⟩⟩⟩
  · exact ⟨a, next, ran, hands, .inr offered⟩

include spec linkMtu cap in
theorem publicNet_answers : Answers (receiving (networkStill p.link p.ip)) (pairBack TcpProtoSpec.HostCalls.tcpBack)
    (NetInv takes) (fun now => now = T) :=
  receiving_answers <| by
    have whole := chain_answers (tells := linkTold) (learns := ipLearns (ipMem p.ip)) publicInner_lessons
      publicInner_lookups publicLink_receiving (receiving_answers (publicLink_answers (m := m) (T := T) (takes := takes)))
      (publicIp_lawful spec cap) (publicIp_answers spec cap) (publicLink_hands linkMtu)
    exact ⟨whole.refused, whole.pulled⟩

theorem publicNet_take_failed {s : Network p.link p.ip} {H} (related : NetInv takes s H) :
    ∃ token next, (networkStill p.link p.ip).LayerInst.take_failed_v6 s = ok (token, next) ∧
      NetInv takes next (H ++ token.toList.map fun t => Ev.failedUp t.val) :=
  chain_take_failed (tells := linkTold) (learns := ipLearns (ipMem p.ip))
    (fun ⟨⟨l, rel, st⟩, clock⟩ => by
      obtain ⟨token, next, took, kept⟩ := (publicIpBoundary m).still.takeFailedV6 rel
      have same : next.host.now = _ := congrArg (·.now) (ip_take_failed_v6_keeps_now took)
      exact ⟨token, next, took, ⟨l, by simpa only [List.append_assoc] using kept, st⟩, by rw [same]; exact clock.1,
        clock.2.append (by cases token <;> simp [NoUnitAbove])⟩)
    related

include spec in
theorem publicNet_resolving {s : Network p.link p.ip} {H} (rq : IpSend U32 Unit) (related : NetInv takes s H) :
    ∃ token next, (networkStill p.link p.ip).LayerInst.resolving_v6 s rq = ok (token, next) ∧
      NetInv takes next (H ++ token.toList.map fun t => Ev.resolving t.val) := by
  obtain ⟨h₁, h₂, r₁, r₂, lk, eb, ev, ed, eu, ea, eh, dk⟩ := related
  obtain ⟨so, ehd⟩ := (spec m).header_since rq r₂.1.choose_spec.1.1
  change fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.header
    (ipMem p.ip) s.upper rq = ok (so, s.upper) at ehd
  cases so with
  | Now inner =>
    obtain ⟨o, er, after⟩ := publicLink_resolving inner.requested r₁
    change fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.resolving_v6
      p.link.mem s.lower inner.requested = ok (o, s.lower) at er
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

/-! Both with TCP and UDP, which keep what they got from below -/

variable {heard : Prop}
local notation "TransportInv" => fun pair h => PairSince pair h ∧ FromBelow (TcpHears heard) h

variable (udpLaws : PublicUdpLawfulSince p)

variable {ips : StackDriven.IpState p.ip → List PollIpEv → Prop}

include udpLaws in
/-- A path report of TCP or UDP goes to IP, whatever is known of IP, if that is known of it again after the report. -/
theorem publicOuter_lessons (told : ∀ {s h} (report : fictionet_interface_datagrams.TooBig), ips s h →
      ∃ s' q a, (ipTold (ipMem p.ip)).told s T report = ok s' ∧ ips s' (h ++ [.above (.call q), .up (.answer a)]) ∧
        ipLessonCall q = true ∧ ipLessonAnswer a = true) : JoinLessons (receiving (networkStill p.link p.ip)) (transportsTakes PTcp PUdp)
    (networkTold p.link p.ip) (transportsLearns PTcp PUdp)
    (Unlessoned ipLessonCall ipLessonAnswer (ChainInv p.link.takes (ipStill p.ip) links ips)) TransportInv
    (pairBack TcpProtoSpec.HostCalls.tcpBack) (pairBackUp (fun _ _ => True) (fun _ _ => True))
    (fun now => now = T) (fun _ => True) := by
  have whole : JoinLessons (StackDriven.Prepare.networkTakes p.link p.ip) (transportsTakes PTcp PUdp)
      (networkTold p.link p.ip) (transportsLearns PTcp PUdp) (Unlessoned ipLessonCall ipLessonAnswer
        (ChainInv p.link.takes (StackDriven.Prepare.ipTakes p.ip) links ips)) PairSince
      (pairBack TcpProtoSpec.HostCalls.tcpBack) (pairBackUp (fun _ _ => True) (fun _ _ => True))
      (fun now => now = T) (fun _ => True) :=
    link_ip_lessons_below (ipMem p.ip) (valid := fun _ => True)
      (LearnsQuiet.pair
        (tcp_learns_quiet_of (fun ⟨⟨l, rel, stamped⟩, none_⟩ =>
          ⟨⟨l, ⟨⟨rel.1.1.with_too_big none, rel.1.2.1, rel.1.2.2.1, rel.1.2.2.2.of_rows rel.1.1 rfl rfl⟩, rel.2.1.trans rel.1.1
            (.of_call (fun _ => id) fun _ _ from_ => from_),
              rel.2.2.kept (.of_numbers (.of_rows rfl) (TcpLayerTopJoin.RunsKept.of_rows (by rfl)).holders)⟩,
            stamped⟩, none_⟩) (fun _ _ _ => trivial))
        (configured_udp_learns_quiet PUdp (fun at_ => (udpLaws m).2.2.2.2 at_) (fun _ _ _ => trivial)))
      (by rintro s h now x rfl at_ -; exact told x at_)
  exact JoinLessons.upperFromBelow { whole with }

include spec udpLaws in
theorem publicOuter_lookups : JoinResolution (receiving (networkStill p.link p.ip)) (transportsTakes PTcp PUdp) (NetInv takes) TransportInv
    (fun now => now = T) := by
  apply JoinResolution.upperFromBelow
  apply JoinResolution.pairUpperResolving
  · intro _ _ related; exact publicNet_take_failed related
  · intro _ _ rq related; exact publicNet_resolving spec rq related
  · rintro _ _ _ _ _ now token _ took time ⟨⟨l, rel, stamped⟩, none_⟩
    obtain rfl : now = T := time
    obtain ⟨next, es, run, kept, timed, onTime⟩ := tcp_lookup_failed_grows now token
      (link_ip_failed_token (ipMem p.ip) linkTold (ipLearns (ipMem p.ip)) took).2 rel
    exact ⟨next, run, .grow stamped kept timed onTime, none_.append (by simp [NoCallAbove, StackAccept.Answered])⟩
  · intro _ _ _ _ _ now token _ _ _ related
    exact (udpLaws m).2.2.1 now token related
  · rintro _ _ _ _ _ _ _ _ now hd token _ receipt time ⟨⟨_, before, _⟩, _⟩ prepared ⟨⟨l, ready, stamped⟩, none_⟩ _
    obtain rfl : now = T := time
    obtain ⟨marked, next, es, marks, defers, kept, timed, onTime⟩ := tcp_lookup_waiting_grows token
      (link_ip_resolution_token (ipMem p.ip) linkTold (ipLearns (ipMem p.ip)) hd.requested receipt).1
      before prepared ready
    exact ⟨marked, next, marks, defers, .grow stamped kept timed onTime,
      none_.append (by simp [NoCallAbove, StackAccept.Answered])⟩
  · intro _ _ _ _ _ _ _ _ _ hd token _ receipt _ before prepared ready _
    exact (udpLaws m).2.2.2.1 token before prepared
      (link_ip_resolution_token (ipMem p.ip) linkTold (ipLearns (ipMem p.ip)) hd.requested receipt).2 ready

include udpLaws in
theorem publicTransports_lawful : Lawful (transportsTakes PTcp PUdp)
    (pairApi (TcpLayerTopJoin.tcpHostApiWithSettleOn PTcp (fun _ => none) m.base.mtu).noCalls (publicUdpPollApi p))
    (max TcpProtoSpec.maxIpPayload Udp.maxLength) (pairBack TcpProtoSpec.HostCalls.tcpBack)
    (pairBackUp (fun _ _ => True) (fun _ _ => True)) TransportInv (pairSized (fun _ _ => True) (fun _ _ => True))
    (fun rq len => len = rq.payload.val) (fun now => now = T)
    (PairInside (tcpTakes PTcp) (udpTakes PUdp) (fun _ _ => False) (fun _ _ => False))
    (fun b => (evidenceOk (some (TcpProtoSpec.HostCalls.tcpArrivalEvidence m.base.mtu)) b ∧
      evidenceOk (some Udp.Host.udpArrivalEvidence) b) ∧ TcpHears heard b) :=
  Lawful.fromBelow <| pair_lawful (num := ipUpRouted) publicTcp_lawful
    (Lawful.weaken_okT (fun _ _ => trivial) (udpLaws m).1) (fun _ _ => rfl) (fun _ _ => rfl) ipUpRouted_total

/-- What is known of IP has its record: the calls are what the rules allow, and what stayed inside the host turned back. -/
def PublicIpReads (m : PublicModel p) (ips : StackDriven.IpState p.ip → List PollIpEv → Prop) : Prop :=
  ∀ {s h}, ips s h → ∃ l, Kept (IpLayerTop.ipNativeRoutedRfc m.base.ipCfg [] [] [] publicInitialSix) RfcFormIpReading.ipReading l
    (m.ipEvents ++ h) ∧
    ∃ was, Crossed m.base.ipCfg l was

theorem publicIp_reads : PublicIpReads m (PublicIpSince m T) :=
  fun ⟨⟨_, ⟨⟨rel, _⟩, _⟩, _⟩, _⟩ => ⟨_, rel.kept, _, rel.crossed⟩

/-- What IP hands up, TCP and UDP can take: the evidence for a datagram is in the whole
history of IP and, on a device too small for IPv6, of Link. `linked` is what passed
between the two before the step began. -/
theorem publicNet_hands (reads : PublicIpReads m ips) (linked : LinkedRecords m.linkEvents m.ipEvents)
    (related : ∀ {link h}, links link h → ∃ s l, m.base.link.Rel₁ s l (m.linkEvents ++ h)) :
    HandsOff (ChainInv p.link.takes (ipStill p.ip) links ips)
        (fun x => evidenceOk (some (TcpProtoSpec.HostCalls.tcpArrivalEvidence m.base.mtu)) x ∧
      evidenceOk (some Udp.Host.udpArrivalEvidence) x) := by
  rintro s H x ⟨h₁, h₂, link, ip, lk, -, -, -, upIp, -⟩ here
  have inner : Ev.up (.record x) ∈ h₂ := by
    have out : Told.record x ∈ outs H := List.mem_filterMap.mpr ⟨_, here, rfl⟩
    rw [upIp] at out
    obtain ⟨e, he, ee⟩ := List.mem_filterMap.mp out
    cases e <;> simp only [Ev.asUp, Option.some.injEq, reduceCtorEq] at ee
    subst ee
    exact he
  have whole : Ev.up (.record x) ∈ m.ipEvents ++ h₂ := List.mem_append_right _ inner
  obtain ⟨_, kept, _, crossed⟩ := reads ip
  have udpOk := ip_hands_udp_evidence_of_kept (S := Unit) (Rel₂ := fun _ => Kept _ RfcFormIpReading.ipReading) id () _ x ⟨_, kept⟩
      whole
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
        obtain ⟨bytes, mc, took⟩ | wide := ipNativeRouted_kept_v6_transport_from_below kept crossed whole ends
        swap
        · exact .inr (m.base.ipMtu ▸ wide)
        have records : LinkedRecords (m.linkEvents ++ h₁) (m.ipEvents ++ h₂) := LinkedRecords.append linked lk.records
        have up := StackJoinParts.handed_up_of_came records (List.mem_filterMap.mpr ⟨_, took, rfl⟩)
        obtain ⟨_, linked_⟩ := related link
        exact .inr (m.base.link.handsV6 (Nat.lt_of_not_ge large) _ _ _ linked_ up bytes mc rfl)

end Ip

#print axioms publicNet_lawful
#print axioms publicNet_answers
#print axioms publicOuter_lessons
#print axioms publicOuter_lookups
#print axioms publicTransports_lawful
#print axioms publicNet_hands

end StackGlue.Poll
