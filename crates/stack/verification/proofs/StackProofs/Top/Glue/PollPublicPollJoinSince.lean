import StackProofs.Top.Glue.PollPublicPollJoinNoCall
import StackProofs.Top.Glue.PollPublicPollJoinLinkArpLaws
import StackProofs.Top.Glue.PollPublicPollJoinState
import StackProofs.Top.Glue.PollNativeIpArrivalClock
import StackProofs.Top.Glue.PollNetTraceUdpEnds
import StackProofs.Top.Glue.PollPublicPollJoinStill
import StackProofs.Top.Glue.PollNetTraceStepQuietLink
import StackProofs.Top.Glue.PollNetTraceTcpSince

/-! # The joined layers from the state where a native step began

The composition of Link, IP, TCP and UDP is proved for any invariants of the four
layers. Here each invariant is the layer's relation with the history it had when the
step began in front. So the composition starts anew at each native step, with nothing
passed yet, and what it says passed is exactly what the step adds to the model. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open UdpLayerSim UdpLayerTop UdpLayerRfc Machines Machines.Calls
open FictionetSpec.Ip.Host IpLayerTop
open StackDriven.Prepare (ipTakes networkTakes transportsTakes)
open StackHeadlineJoin (ipUpRouted)
open StackIpTold (ipLessonCall ipLessonAnswer)

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile}

/-- The device does not bring every packet back, so the host takes in itself what it sends to itself. -/
def PublicModel.Apart (m : PublicModel p) : Prop := ¬ (m.base.medium = .Ip ∧ m.base.ipCfg.loopback = true)

/-- IP at its relation, tracking that every IP event appended after `m.ipLog` is quiet. -/
def PublicIpRel (m : PublicModel p) (ip : StackDriven.IpState p.ip) (l : List IpNativeRoutedEv)
    (h : List IpEv) : Prop :=
  IpQuietFrom m.Apart (IpNativeUnifiedRel m.base.ipCfg [] [] [] publicInitialSix m.base.ipStart) m.ipLog ip l h

/-- The same, where the log has sent no owed message since `m`. -/
abbrev PublicIpKept (m : PublicModel p) : StackDriven.IpState p.ip → List IpNativeRoutedEv → List IpEv → Prop :=
  IpOwedSent (PublicIpRel m) (ipOffTurn m.ipLog)

/-- The same, where a datagram may have been refused inside the host. Nothing was set. -/
def PublicIpStayed (m : PublicModel p) : StackDriven.IpState p.ip → List IpNativeRoutedEv → List IpEv → Prop :=
  IpOwedSent (RelTailFrom IpEvSetsNothing (IpNativeUnifiedRel m.base.ipCfg [] [] [] publicInitialSix m.base.ipStart) m.ipLog)
    (ipOffTurn m.ipLog)

theorem PublicIpKept.stayed {m : PublicModel p} {ip : StackDriven.IpState p.ip} {l : List IpNativeRoutedEv} {h : List IpEv}
    (kept : PublicIpKept m ip l h) : PublicIpStayed m ip l h :=
  ⟨⟨kept.1.1, fun from_ e inside => (kept.1.2 from_ e inside).1⟩, kept.2⟩

/-- UDP's run went on from that of `m`, and the settings written since have the payload sizes of the interface's MTU. -/
def UdpRunOn (m : PublicModel p) (next : PublicSourceHistory) : Prop :=
  ∃ ordinary, next.ordinary = m.udp.ordinary ++ ordinary ∧ SizesWritten m.base.mtu.val ordinary

theorem UdpRunOn.more {m : PublicModel p} {next after : PublicSourceHistory} (run : UdpRunOn m next)
    {events : List RetainedUdpEvent} (logged : after.ordinary = next.ordinary ++ events)
    (written : SizesWritten m.base.mtu.val events) : UdpRunOn m after := by
  obtain ⟨ordinary, ran, before⟩ := run
  exact ⟨ordinary ++ events, by rw [logged, ran, List.append_assoc], before.append written⟩

/-- The UDP host `u` went on from `m.udp`, and `h` passed since. `next` is its history now,
`log` and `ends` are what was added. The rows may be in use or not. Each accepted datagram
keeps its number, and `owing` is the one whose report the native slot alone holds. -/
structure PublicUdpAt (m : PublicModel p) (u : fictionet_layer_udp.Udp p.UM p.U p.P p.Rows p.Addr)
    (h : List PublicUdpHistoryItem) (next : PublicSourceHistory) (log : PublicUdpLog)
    (accepted : List PublicUdpOrdinalEntry) (ends : List (Nat × UdpOutcome)) (owing : Option Nat) (q : RunWithConfig)
    (tagged : List (Usize × Udp.Host.PendingSend)) : Prop where
  run : UdpRunOn m next
  logged : next.log = m.udp.log ++ log
  /-- The program sent nothing. -/
  quiet : log.sends = []
  crossing : PublicUdpCrossing m.udp.log.sends log h
  ledger : UdpLedger accepted (m.ended ++ ends) owing
  owing : UdpOrdinaryOwing u accepted next.refusal owing
  read : UdpEndsRead accepted ends h
  lookups : PublicSourceLookupsLogged next.entries next.log.lookups
  state : PublicSourceState p.udp.fictionet_layer_udpmemoryMemoryInst m.base.udpCfg m.base.udpFacts
    m.udpRows u next.ordinary next.log.model q tagged next.entries next.refusal
  aligned : PublicUdpOrdinalAlignment accepted next tagged
  ledgerKept : UdpLedgerKept m.accepted accepted
  noUdpCall : ∀ item ∈ log.model, ¬ UdpUserEvent p.udp item

def PublicUdpOn (m : PublicModel p) (u : fictionet_layer_udp.Udp p.UM p.U p.P p.Rows p.Addr)
    (h : List PublicUdpHistoryItem) : Prop :=
  ∃ next log accepted ends owing q tagged, PublicUdpAt m u h next log accepted ends owing q tagged

/-- The UDP host went on so, and no socket called it. -/
abbrev PublicUdpSince (m : PublicModel p) (u : fictionet_layer_udp.Udp p.UM p.U p.P p.Rows p.Addr)
    (h : List PublicUdpHistoryItem) : Prop :=
  PublicUdpOn m u h ∧ NoCallAbove h

/-- Between calls UDP keeps the payload sizes of the interface's MTU. -/
theorem PublicUdpAt.sizes {m : PublicModel p} {u : fictionet_layer_udp.Udp p.UM p.U p.P p.Rows p.Addr}
    {h : List PublicUdpHistoryItem} {next : PublicSourceHistory} {log : PublicUdpLog}
    {accepted : List PublicUdpOrdinalEntry} {ends : List (Nat × UdpOutcome)} {owing : Option Nat} {q : RunWithConfig}
    {tagged : List (Usize × Udp.Host.PendingSend)} (since : PublicUdpAt m u h next log accepted ends owing q tagged)
    {state : p.State} (at_ : PublicPollAt p state m)
    (was : PayloadsAt m.base.mtu.val (udpSizes state.sockets.udp.udp)) : PayloadsAt m.base.mtu.val (udpSizes u) := by
  obtain ⟨_, ran, written⟩ := since.run
  obtain ⟨_, _, start, _⟩ := at_.udp.aligned
  have now := since.state
  rw [ran] at now
  exact start.sizes_kept now written was

/-- Without calls of TCP's API there are none of the program. -/
theorem NoCallAbove.noUser {h : List TcpLayerTopJoin.LayerEvSettle} (none_ : NoCallAbove h) :
    ∀ e ∈ h, ¬ TcpUserEvent e := fun e here user => by
  have quiet := none_.1 e here
  unfold TcpUserEvent at user
  split at user <;> first | exact quiet | exact user

/-- The TCP host went on from `host` at the log and history of `m`, and `h` passed since. No socket called it. -/
abbrev PublicTcpSince (m : PublicModel p) (host : fictionet_layer_tcp.Tcp p.TM p.B p.G p.C p.O) (T : U64) (t : fictionet_layer_tcp.Tcp p.TM p.B p.G p.C p.O)
    (h : List TcpLayerTopJoin.LayerEvSettle) : Prop :=
  LayerTimed (TcpSinceRel p.tcp.fictionet_layer_tcpmemoryMemoryInst
    p.storage.tcpLayer m.base.tcpCfg m.base.tcpKey m.base.cookieKey m.base.mtu host m.tcpLog) m.tcpRules T m.tcpLog m.tcpEvents t h ∧
    NoCallAbove h

/-- Nothing has passed yet at a TCP host that has the device MTU. -/
theorem PublicTcpReached.since {table : p.TcpTable} {m : PublicModel p} (tcp : PublicTcpReached p table m)
    (synced : table.host.device_mtu = m.base.mtu) (T : U64) :
    PublicTcpSince m (tcpAtMtu table.host m.base.mtu) T table.host [] := by
  unfold PublicTcpReached at tcp
  rw [show tcpAtMtu table.host m.base.mtu = table.host by rw [← synced]] at tcp ⊢
  exact ⟨.start ⟨tcp, .refl, .refl tcp.1.1⟩, .nil⟩

/-- The public UDP calls are no part of a poll. -/
def publicUdpPollApi (p : PublicProfile) :
    Api (fictionet_layer_udp.Udp p.UM p.U p.P p.Rows p.Addr) PublicUdpQuestion PublicUdpAnswer where
  admits := fun _ _ => False
  call := fun _ _ _ => fail .panic

/-- What the composition asks of IP: the admitted-clock laws it has. -/
def PublicIpSpec (p : PublicProfile) : Prop := ∀ m : PublicModel p,
  IpAdmittedClockSpec p.ip m.ipClockRules RfcFormIpReading.ipReading
    RfcFormIpReading.ipMaxPacketLen RfcFormIpReading.ipBack RfcFormIpReading.ipBackUp (PublicIpRel m)
    (fun rq n => n = rq.payload.val) _root_.Link.Calls.linkSized true (some (linkSixNoticeMtuOk m.base.mtu))

/-- What the composition asks of UDP, for any reached table. Lanes 171 to 173, 181 and
185 have each native call; this puts them in the form the composition takes. -/
def PublicUdpLawfulSince (p : PublicProfile) : Prop := ∀ m : PublicModel p,
  Lawful (StackHeadlineJoin.udpTakes p.udp.fictionet_layer_udpmemoryMemoryInst) (publicUdpPollApi p) Udp.maxLength
      TcpProtoSpec.HostCalls.tcpBack (fun _ _ => True) (PublicUdpSince m) (fun _ _ => True)
      (fun rq len => len = rq.payload.val) (fun _ => True) (fun _ _ => False)
      (evidenceOk (some Udp.Host.udpArrivalEvidence)) ∧
    Answers (StackHeadlineJoin.udpTakes p.udp.fictionet_layer_udpmemoryMemoryInst) (fun _ _ => True)
      (PublicUdpSince m) (fun _ => True) (evidenceOk (some Udp.Host.udpArrivalEvidence)) ∧
    (∀ {u h} (now : U64) (token : U128), PublicUdpSince m u h →
      ∃ u', (StackHeadlineJoin.udpTakes p.udp.fictionet_layer_udpmemoryMemoryInst).LayerInst.failed_v6 u now token =
        ok u' ∧ PublicUdpSince m u' (h ++ [.failed token.val])) ∧
    (∀ {u₀ u h₀ h now hd} (token : U128), PublicUdpSince m u₀ h₀ →
      (StackHeadlineJoin.udpTakes p.udp.fictionet_layer_udpmemoryMemoryInst).LayerInst.prepare u₀ now =
        ok (some hd, u) → (∃ a, hd.requested.destination = .V6 a) → PublicUdpSince m u h →
      ∃ w d, (StackHeadlineJoin.udpTakes p.udp.fictionet_layer_udpmemoryMemoryInst).LayerInst.waiting_for_v6 u token =
          ok w ∧
        (StackHeadlineJoin.udpTakes p.udp.fictionet_layer_udpmemoryMemoryInst).LayerInst.deferred w now = ok d ∧
        PublicUdpSince m d (h ++ [.waiting token.val, .deferred (callTime now)])) ∧
    ∀ {u h}, PublicUdpSince m u h → PublicUdpSince m { u with too_big := none } h

/-- A record IP hands up is TCP's only where `heard`. -/
abbrev TcpHears (heard : Prop) (record : fictionet_interface_datagrams.Up
    (fictionet_interface_datagrams.Datagram (Slice U8)) (fictionet_interface_datagrams.Errored (Slice U8))) : Prop :=
  ipUpRouted.protocol record = ok fictionet_layer_tcp.PROTOCOL → heard

/-- The four layers of the joined state `s` since a step began, where Link is as `links` says and IP as `ips` says. -/
def PublicJoinedAs (links : p.link.State → List PollLinkEv → Prop) (ips : StackDriven.IpState p.ip → List IpEv → Prop)
    (m : PublicModel p) (host : fictionet_layer_tcp.Tcp p.TM p.B p.G p.C p.O) (T : U64)
    (heard : Prop) (s : Joined p.link p.ip p.TM p.UM p.B p.G p.C p.O p.U p.P p.Rows p.Addr)
    (H : List (StackEv (fictionet_interface_frames.Wire (Slice U8))
      (fictionet_interface_streams.Notice fictionet_interface_streams.tcp.TcpRowReport
        fictionet_interface_streams.tcp.TcpError)
      (fictionet_interface_datagrams_with_ports.FromUdp Usize (Slice U8) fictionet_interface_datagrams.IcmpMessage)
      layer.NoUnit layer.NoUnit fictionet_interface_streams.tcp.TcpError
      fictionet_interface_datagrams_with_ports.RecvError fictionet_interface_frames.Device
      fictionet_interface_frames.Device TcpLayerTopJoin.TcpSettleCall TcpLayerTopJoin.TcpSettleAnswer
      PublicUdpQuestion PublicUdpAnswer fictionet_interface_datagrams.SendRefusal)) : Prop :=
  ChainInv (networkStill p.link p.ip)
    (transportsTakes p.tcp.fictionet_layer_tcpmemoryMemoryInst p.udp.fictionet_layer_udpmemoryMemoryInst)
    (Unlessoned ipLessonCall ipLessonAnswer
      (ChainInv p.link.takes (ipStill p.ip)
        links ips))
    (fun pair h => PairInv ipUpRouted (PublicTcpSince m host T) (PublicUdpSince m) pair h ∧
      FromBelow (TcpHears heard) h) s H

/-- The four layers of the joined state `s`, from the model `m` and the TCP host `host` where the step began,
with what passed between them since, and the events of Link, IP and TCP on the clock `T`. No step that joins the
transports calls IP's `prepare`, so IP is the one with no packet of its own, and its log sends no owed message. `clock` is what the
step has of IP's clock and route cache, and of what passed at IP: the ceiling for an arrival or a lower step, the fresh cache for a
turn. `links` is what it has of Link. TCP got a record only where `heard`. `H` is what passed below Link and above TCP and UDP. -/
def PublicJoinedOver (links : p.link.State → List PollLinkEv → Prop) (m : PublicModel p)
    (host : fictionet_layer_tcp.Tcp p.TM p.B p.G p.C p.O) (T : U64) (clock : StackDriven.IpState p.ip → List IpEv → Prop) :=
  PublicJoinedAs links (fun ip h => LayerTimed (PublicIpKept m) m.ipClockRules T m.ipLog m.ipEvents ip h ∧ clock ip h) m host T

/-- The same where Link is as since the step began. Where the step only `takes` a frame, Link gave places away as `LinkPlaced`
says. -/
abbrev PublicJoinedSince (m : PublicModel p) (host : fictionet_layer_tcp.Tcp p.TM p.B p.G p.C p.O) (T : U64)
    (clock : StackDriven.IpState p.ip → List IpEv → Prop) (heard takes : Prop) :=
  PublicJoinedOver (PublicLinkSince m T takes) m host T clock heard

/-- UDP keeps the payload sizes it had where the step began. -/
theorem PublicJoinedOver.sizes {links : p.link.State → List PollLinkEv → Prop} {m : PublicModel p}
    {host : fictionet_layer_tcp.Tcp p.TM p.B p.G p.C p.O} {T : U64}
    {clock : StackDriven.IpState p.ip → List IpEv → Prop}
    {heard : Prop} {s : Joined p.link p.ip p.TM p.UM p.B p.G p.C p.O p.U p.P p.Rows p.Addr} {H}
    (joined : PublicJoinedOver links m host T clock heard s H) {state : p.State} (at_ : PublicPollAt p state m)
    (was : PayloadsAt m.base.mtu.val (udpSizes state.sockets.udp.udp)) :
    PayloadsAt m.base.mtu.val (udpSizes s.upper.second) := by
  obtain ⟨_, _, _, ⟨⟨_, _, _, ⟨⟨_, _, _, _, _, _, _, since⟩, _⟩, _⟩, _⟩, _⟩ := joined
  exact since.sizes at_ was

end StackGlue.Poll
