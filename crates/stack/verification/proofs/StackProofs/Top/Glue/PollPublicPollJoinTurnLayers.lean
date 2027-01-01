import IpLayer.Top.Join.Retries
import StackProofs.Top.Glue.PollPublicPollJoinRxLayers
import StackProofs.Top.Glue.PollPublicPollJoinSending
import StackProofs.Top.Glue.PollPublicPollJoinTurnIp
import StackProofs.Top.Glue.PollUpperRetry

/-! # The composition of the four layers in a transport turn

As `PollPublicPollJoinRxLayers`, with IP's route cache at the clock of the poll. So the
header that a transport asks for is a law here too. TCP and UDP are as there. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
open _root_.Link.Calls (LinkMemory)
open Machines Machines.Calls
open StackHeadlineJoin StackIpTold StackIpLessons StackTcpQuiet
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes networkTakes transportsTakes)
open fictionet_interface_datagrams (IpSend)

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} (m : PublicModel p) {host : fictionet_layer_tcp.Tcp p.TM p.B p.G p.C p.O} (T : U64) {heard : Prop}

/-- IP's clock and route cache are at `T`, whatever passed. -/
abbrev PublicAtClock (p : PublicProfile) (T : U64) (ip : StackDriven.IpState p.ip) (_ : List PollIpEv) : Prop :=
  IpEgressClockReadyAt T ip

/-- IP since the turn began, with its clock and route cache at `T`. -/
abbrev PublicIpTurn : StackDriven.IpState p.ip → List PollIpEv → Prop :=
  IpTurnSince m.ipClockRules (PublicIpKept m) m.ipLog m.ipEvents T

/-- Link since the turn began. It handed no record up. -/
abbrev PublicLinkTurn : p.link.State → List PollLinkEv → Prop :=
  fun s h => PublicLinkSince m T False s h ∧ NoRecordUp h

/-- Link, which only sends, with IP that has no packet of its own. -/
abbrev networkSending (lm : LinkMemory) (im : IpMemory) :=
  layer.Chain.Insts.Fictionet_coreLayerTakes (ipStill im) (ipStill im).LayerInst (sending lm.takes) linkTold
    (StackDriven.Prepare.ipLearns im)

local notation "PTcp" => p.tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "PUdp" => p.udp.fictionet_layer_udpmemoryMemoryInst
local notation "NetInv" => ChainInv (sending p.link.takes) (ipStill p.ip) (PublicLinkTurn m T) (PublicIpTurn m T)
local notation "TransportInv" => fun pair h =>
  PairInv ipUpRouted (PublicTcpSince m host T) (PublicUdpSince m) pair h ∧ FromBelow (TcpHears heard) h

variable {m T}

/-- A retry asks the layers below for no output of their own. -/
theorem UpperRetry.still {U Rq' : Type} {upper : layer.Layer U Rq' _ _} {goes} {s after} {tick : U64}
    (retry : UpperRetry (networkTakes p.link p.ip).LayerInst upper goes s tick after) :
    UpperRetry (networkSending p.link p.ip).LayerInst upper goes s tick after := by
  cases retry with
  | refused prepared header unsent goes => exact .refused prepared header unsent goes
  | waited prepared header asks resolving wait deferred =>
    exact .waited prepared header asks resolving wait deferred

theorem turnInner_calls : JoinCalls p.link.takes.LayerInst (ipStill p.ip).LayerInst (PublicIpTurn m T) where
  want := link_want_retry
  defer := fun deferred ⟨⟨l, rel, st⟩, clock⟩ retry => by
    obtain ⟨v, run, kept⟩ := (publicIpBoundary m).still.deferredFor retry deferred rel
    have same := congrArg (fun ip : StackDriven.IpState p.ip => ip.host)
      (IpLayerTop.deferred_shape (mem := ipMem p.ip) deferred)
    exact ⟨v, run, ⟨l, kept, st⟩, (clock.of_same_host same.symm).of_deferred_for run⟩
  progress := fun ⟨⟨l, rel, st⟩, clock⟩ => by
    obtain ⟨v, run, kept⟩ := (publicIpBoundary m).still.lowerProgress rel
    exact ⟨v, run, ⟨l, kept, st⟩, clock.of_lower_progress run⟩

theorem turnInner_lookups : JoinResolution (sending p.link.takes) (ipStill p.ip) (PublicLinkTurn m T) (PublicIpTurn m T)
    (fun now => now = T) where
  takeFailed rel := ⟨none, _, rfl, by simpa using rel⟩
  failed token _ _ _ := fun ⟨⟨l, rel, st⟩, clock⟩ =>
    ⟨_, rfl, ⟨l, by simpa only [List.append_assoc] using (publicIpBoundary m).still.recordFailed token rel, st⟩, clock⟩
  resolving rq := fun rel => by
    obtain ⟨token, run, kept⟩ := publicLink_resolving rq rel.1
    exact ⟨token, _, run, kept, rel.2.append (by simp [NoRecordUp])⟩
  waiting token _ _ _ deferred := fun ⟨⟨l, rel, st⟩, clock⟩ _ _ _ =>
    ⟨_, _, rfl, deferred, ⟨l, by
      rw [← List.append_assoc] at rel ⊢
      exact (publicIpBoundary m).still.recordWaiting token rel, st⟩, clock⟩

section Ip

variable (spec : PublicIpSpec p) (linkMtu : m.base.linkCfg.deviceMtu = m.base.mtu.val) (cap : T.val < U64.max)

include spec cap in
theorem turnIp_lawful : Lawful (ipStill p.ip) (ipApi (ipMem p.ip)) RfcFormIpReading.ipMaxPacketLen
    RfcFormIpReading.ipBack (pairBack TcpProtoSpec.HostCalls.tcpBack) (PublicIpTurn m T)
    (fun rq n => n = rq.payload.val) _root_.Link.Calls.linkSized (fun now => now = T) (fun _ _ => False)
    (evidenceOk (some (linkSixNoticeMtuOk m.base.mtu)))
    (fills := some fun rq => rq.options.len.val) := by
  have laws := lawful_still (out := ipOffTurn m.ipLog) (fun rel => rel.1.kept) (fun _ _ => (spec m).lawful_turn T cap)
    publicIp_wraps publicIp_refuses m.ipLog m.ipEvents
  rwa [ipBackUp_eq_pairBack] at laws

include spec cap in
/-- Link with IP, and the header of a transport's unit. -/
theorem turnNet_lawful (small : m.base.mtu.val ≤ 65535) :
    Lawful (networkSending p.link p.ip) (chainApi (ipApi (ipMem p.ip)))
    (_root_.Link.Calls.linkMaxFrameFor m.base.mtu + RfcFormIpReading.ipMaxPacketLen) (fun _ _ => True)
    (pairBack TcpProtoSpec.HostCalls.tcpBack) NetInv (fun rq n => n = rq.payload.val)
    (_root_.Link.Calls.linkSizedDownFor m.base.mtu) (fun now => now = T)
    (ChainInside (sending p.link.takes) (ipStill p.ip) (fun _ _ => False) (fun _ _ => False)) (fun _ => False)
    (fills := some fun rq => rq.options.len.val) :=
  chain_lawful (lo := sending p.link.takes) (tells := linkTold) (learns := ipLearns (ipMem p.ip))
    (JoinLessons.of_stutter (lo := sending p.link.takes) (backM := RfcFormIpReading.ipBack)
    (ipLearns_stutter (ipMem p.ip))).toHeldLessons
    turnInner_calls turnInner_lookups
    (sending_lawful publicLink_lawful) sending_answers
    (turnIp_lawful spec cap) (fun s s' rq hd _ run => IpLayerPads.pads_nothing (ipMem p.ip) s s' rq hd trivial run) .none
    ((Nat.le_add_right _ _).trans (iface_bounds_le_usize_max m.base.mtu small)) (fun _ _ x live here => (live.2 x here).elim)

theorem turnNet_take_failed {s : Network p.link p.ip} {H} (related : NetInv s H) :
    ∃ token next, (networkSending p.link p.ip).LayerInst.take_failed_v6 s = ok (token, next) ∧
      NetInv next (H ++ token.toList.map fun t => Ev.failedUp t.val) :=
  chain_take_failed (tells := linkTold) (learns := ipLearns (ipMem p.ip))
    (fun ⟨⟨l, rel, st⟩, clock⟩ => by
      obtain ⟨token, next, took, kept⟩ := (publicIpBoundary m).still.takeFailedV6 rel
      exact ⟨token, next, took, ⟨l, by simpa only [List.append_assoc] using kept, st⟩, clock.of_same_host
        (ip_take_failed_v6_keeps_now took)⟩)
    related

include spec in
theorem turnNet_resolving {s : Network p.link p.ip} {H} (rq : IpSend U32 fictionet_interface_datagrams.Leading) (related : NetInv s H) :
    ∃ token next, (networkSending p.link p.ip).LayerInst.resolving_v6 s rq = ok (token, next) ∧
      NetInv next (H ++ token.toList.map fun t => Ev.resolving t.val) := by
  obtain ⟨h₁, h₂, ⟨r₁, quiet⟩, r₂, lk, eb, ev, ed, eu, ea, eh, dk⟩ := related
  obtain ⟨so, ehd⟩ : ∃ so, (ipStill p.ip).LayerInst.header s.upper rq = ok (so, s.upper) := by
    exact (spec m).header_since rq r₂.1.choose_spec.1.1
  change fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.header
    (ipMem p.ip) s.upper rq = ok (so, s.upper) at ehd
  cases so with
  | Now inner =>
    obtain ⟨o, er, after⟩ := publicLink_resolving inner.requested r₁
    change fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.resolving_v6
      p.link.mem s.lower inner.requested = ok (o, s.lower) at er
    refine ⟨o, { s with lower := s.lower, upper := s.upper }, ?_, _, h₂, ⟨after, quiet.append (by simp [NoRecordUp])⟩, r₂, ?_⟩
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
    refine ⟨none, s, ?_, h₁, h₂, ⟨r₁, quiet⟩, r₂, ?_⟩
    · simp only [layer.Chain.Insts.Fictionet_coreLayerLayer.resolving_v6, ehd,
        layer.Layer.resolving_v6.default, bind_ok, uncurry_apply_pair]
    · simpa using (⟨lk, eb, ev, ed, eu, ea, eh, dk⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _)
  | Never _ =>
    refine ⟨none, s, ?_, h₁, h₂, ⟨r₁, quiet⟩, r₂, ?_⟩
    · simp only [layer.Chain.Insts.Fictionet_coreLayerLayer.resolving_v6, ehd, bind_ok, uncurry_apply_pair]
    · simpa using (⟨lk, eb, ev, ed, eu, ea, eh, dk⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _)

variable (udpLaws : PublicUdpLawfulSince p)

include spec udpLaws in
theorem turnOuter_lookups : JoinResolution (networkSending p.link p.ip) (transportsTakes PTcp PUdp) NetInv TransportInv
    (fun now => now = T) := by
  refine JoinResolution.upperFromBelow ?_
  apply JoinResolution.pairUpperResolving
  · intro _ _ related; exact turnNet_take_failed related
  · intro _ _ rq related; exact turnNet_resolving spec rq related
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

end Ip

#print axioms turnNet_lawful
#print axioms turnOuter_lookups

end StackGlue.Poll
