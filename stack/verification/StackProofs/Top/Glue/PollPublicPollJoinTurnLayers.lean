import StackProofs.Top.Glue.PollPublicPollJoinRxLayers
import StackProofs.Top.Glue.PollPublicPollJoinTurnIp

/-! # The composition of the four layers in a transport turn

As `PollPublicPollJoinRxLayers`, with IP's route cache at the clock of the poll. So the
header that a transport asks for is a law here too. TCP and UDP are as there. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Calls
open StackHeadlineJoin StackIpTold StackIpLessons StackTcpQuiet
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes networkTakes transportsTakes)
open fictionet_interface_datagrams (IpSend)

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} (m : PublicModel p) (T : U64) {heard : Prop}

/-- IP's clock and route cache are at `T`, whatever passed. -/
abbrev PublicAtClock (p : PublicProfile) (T : U64) (ip : StackDriven.IpState p.R p.MB) (_ : List PollIpEv) : Prop :=
  IpEgressClockReadyAt T ip

/-- IP since the turn began, with its clock and route cache at `T`. -/
abbrev PublicIpTurn : StackDriven.IpState p.R p.MB → List PollIpEv → Prop :=
  IpTurnSince m.ipRules (PublicIpKept m) m.ipLog m.ipEvents T

local notation "PTcp" => p.tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "PUdp" => p.udp.fictionet_layer_udpmemoryMemoryInst
local notation "NetInv" => ChainInv linkTakes (ipStill p.R p.MB) (PublicLinkSince m T) (PublicIpTurn m T)
local notation "TransportInv" => fun pair h =>
  PairInv ipUpRouted (PublicTcpSince m T) (PublicUdpOn m) pair h ∧ FromBelow (TcpHears heard) h

variable {m T}

private theorem ip_deferred_same_host {R MB : Usize} {s next : StackDriven.IpState R MB} {tick : U64}
    (ran : (ipTakes R MB).LayerInst.deferred s tick = ok next) : next.host = s.host := by
  change fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.deferred
    (ipMem R MB) s tick = ok next at ran
  unfold fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.deferred at ran
  obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  split at ran <;> (cases Library.ok_inj ran; rfl)

theorem turnInner_calls : JoinCalls linkTakes.LayerInst (ipStill p.R p.MB).LayerInst (PublicIpTurn m T) where
  want := link_want_retry
  defer := fun deferred ⟨⟨l, rel, st⟩, clock⟩ retry => by
    obtain ⟨v, run, kept⟩ := (publicIpBoundary m).still.deferredFor retry deferred rel
    exact ⟨v, run, ⟨l, kept, st⟩, (clock.of_same_host (ip_deferred_same_host deferred).symm).of_deferred_for run⟩
  progress := fun ⟨⟨l, rel, st⟩, clock⟩ => by
    obtain ⟨v, run, kept⟩ := (publicIpBoundary m).still.lowerProgress rel
    exact ⟨v, run, ⟨l, kept, st⟩, clock.of_lower_progress run⟩

theorem turnInner_lookups : JoinResolution linkTakes (ipStill p.R p.MB) (PublicLinkSince m T) (PublicIpTurn m T)
    (fun now => now = T) where
  takeFailed rel := ⟨none, _, rfl, by simpa using rel⟩
  failed token _ _ _ := fun ⟨⟨l, rel, st⟩, clock⟩ =>
    ⟨_, rfl, ⟨l, by simpa only [List.append_assoc] using (publicIpBoundary m).still.recordFailed token rel, st⟩, clock⟩
  resolving rq := fun rel => by
    obtain ⟨token, run, kept⟩ := publicLink_resolving rq rel
    exact ⟨token, _, run, kept⟩
  waiting token _ _ _ deferred := fun ⟨⟨l, rel, st⟩, clock⟩ _ _ _ =>
    ⟨_, _, rfl, deferred, ⟨l, by
      rw [← List.append_assoc] at rel ⊢
      exact (publicIpBoundary m).still.recordWaiting token rel, st⟩, clock⟩

section Ip

variable (spec : PublicIpSpec p) (linkMtu : m.base.linkCfg.deviceMtu = m.base.mtu.val) (cap : T.val < U64.max)

include spec cap in
theorem turnIp_lawful : Lawful (ipStill p.R p.MB) (ipApi (ipMem p.R p.MB)) RfcFormIpReading.ipMaxPacketLen
    RfcFormIpReading.ipBack (pairBack TcpProtoSpec.HostCalls.tcpBack) (PublicIpTurn m T)
    (fun rq n => n = rq.payload.val) _root_.Link.Calls.linkSized (fun now => now = T) (fun _ _ => False)
    (evidenceOk (some (linkSixNoticeMtuOk m.base.mtu))) := by
  have laws := lawful_still (out := ipOwedOutputs m.ipLog) (spec m).kept (fun _ _ => (spec m).lawful_turn T cap) m.ipLog m.ipEvents
  rwa [ipBackUp_eq_pairBack] at laws

include spec linkMtu cap in
/-- Link with IP, and the header of a transport's unit. -/
theorem turnNet_lawful (small : m.base.mtu.val ≤ 65535) :
    Lawful (networkStill p.R p.MB) (chainApi (ipApi (ipMem p.R p.MB)))
    (_root_.Link.Calls.linkMaxFrameFor m.base.mtu + RfcFormIpReading.ipMaxPacketLen) (fun _ _ => True)
    (pairBack TcpProtoSpec.HostCalls.tcpBack) NetInv (fun rq n => n = rq.payload.val)
    (_root_.Link.Calls.linkSizedDownFor m.base.mtu) (fun now => now = T)
    (ChainInside linkTakes (ipStill p.R p.MB) (fun _ _ => False) (fun _ _ => False)) :=
  chain_lawful (tells := linkTold) (learns := ipLearns (ipMem p.R p.MB))
    (JoinLessons.of_stutter (ipLearns_stutter (ipMem p.R p.MB))).toHeldLessons turnInner_calls turnInner_lookups
    publicLink_lawful publicLink_answers
    (turnIp_lawful spec cap) (fun s s' rq hd _ run => IpLayerPads.pads_nothing (ipMem p.R p.MB) s s' rq hd trivial run)
    ((Nat.le_add_right _ _).trans (iface_bounds_le_usize_max m.base.mtu small)) (publicLink_hands linkMtu)

theorem turnNet_take_failed {s : Network p.R p.MB} {H} (related : NetInv s H) :
    ∃ token next, (networkStill p.R p.MB).LayerInst.take_failed_v6 s = ok (token, next) ∧
      NetInv next (H ++ token.toList.map fun t => Ev.failedUp t.val) :=
  chain_take_failed (tells := linkTold) (learns := ipLearns (ipMem p.R p.MB))
    (fun ⟨⟨l, rel, st⟩, clock⟩ => by
      obtain ⟨token, next, took, kept⟩ := (publicIpBoundary m).still.takeFailedV6 rel
      exact ⟨token, next, took, ⟨l, by simpa only [List.append_assoc] using kept, st⟩, clock.of_same_host (ip_take_failed_v6_keeps_now took)⟩)
    related

include spec in
theorem turnNet_resolving {s : Network p.R p.MB} {H} (rq : IpSend U32 Unit) (related : NetInv s H) :
    ∃ token next, (networkStill p.R p.MB).LayerInst.resolving_v6 s rq = ok (token, next) ∧
      NetInv next (H ++ token.toList.map fun t => Ev.resolving t.val) := by
  obtain ⟨h₁, h₂, r₁, r₂, lk, eb, ev, ed, eu, ea, eh, dk⟩ := related
  obtain ⟨so, ehd⟩ : ∃ so, (ipStill p.R p.MB).LayerInst.header s.upper rq = ok (so, s.upper) := by
    exact (spec m).header_since rq r₂.1.choose_spec.1.1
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

variable (udpLaws : PublicUdpLawfulSince p)

include spec udpLaws in
theorem turnOuter_lookups : JoinResolution (networkStill p.R p.MB) (transportsTakes PTcp PUdp) NetInv TransportInv
    (fun now => now = T) := by
  refine JoinResolution.upperFromBelow ?_
  apply JoinResolution.pairUpperResolving
  · intro _ _ related; exact turnNet_take_failed related
  · intro _ _ rq related; exact turnNet_resolving spec rq related
  · rintro _ _ _ _ _ now token _ took time ⟨⟨l, rel, stamped⟩, none_⟩
    obtain rfl : now = T := time
    obtain ⟨next, es, run, kept, timed, onTime⟩ := TcpLayerTopJoin.tcp_resolution_failed_with_settle now token
      (link_ip_failed_token (ipMem p.R p.MB) linkTold (ipLearns (ipMem p.R p.MB)) took).2 rel.1
    exact ⟨next, run, .grow stamped ⟨kept, rel.2.append (by simp)⟩ timed onTime, none_.append (by simp [NoCallAbove])⟩
  · intro _ _ _ _ _ now token _ _ _ related
    exact (udpLaws m).2.2.1 now token related
  · rintro _ _ _ _ _ _ _ _ now hd token _ receipt time ⟨⟨_, before, _⟩, _⟩ prepared ⟨⟨l, ready, stamped⟩, none_⟩ _
    obtain rfl : now = T := time
    obtain ⟨marked, next, es, marks, defers, kept, timed, onTime⟩ :=
      TcpLayerTopJoin.tcp_resolution_waiting_with_settle TcpLayerTopJoin.tcp_prepare_keeps token
        (link_ip_resolution_token (ipMem p.R p.MB) linkTold (ipLearns (ipMem p.R p.MB)) hd.requested receipt).1
        ⟨_, before.1⟩ prepared ready.1
    exact ⟨marked, next, marks, defers, .grow stamped ⟨kept, ready.2.append (by simp)⟩ timed onTime, none_.append (by simp [NoCallAbove])⟩
  · intro _ _ _ _ _ _ _ _ _ hd token _ receipt _ before prepared ready _
    exact (udpLaws m).2.2.2.1 token before prepared
      (link_ip_resolution_token (ipMem p.R p.MB) linkTold (ipLearns (ipMem p.R p.MB)) hd.requested receipt).2 ready

end Ip

#print axioms turnNet_lawful
#print axioms turnOuter_lookups

end StackGlue.Poll
