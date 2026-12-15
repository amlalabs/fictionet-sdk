import StackProofs.Top.Glue.PollUdpStartReplay
import StackProofs.Top.Glue.PollUdpStepDecision
import StackProofs.Top.Glue.PollIpWantReadback

/-! Match the actual native UDP ready and retry decisions against the
joined step on the earlier reachable row table. -/

open Aeneas Aeneas.Std Result fictionet_stack fictionet_core fictionet_layer_link
open fictionet_interface_datagrams fictionet_interface_packets
open Machines.Calls Machines.Storage
open StackDriven.Prepare (ipLayer ipTakes networkTakes linkTakes)
open StackEffect.Tx (ipMem linkMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D} {now : time.Instant}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Point" => EgressPoint R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Tcp" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "Udp" => udp.fictionet_layer_udpmemoryMemoryInst
local notation "TcpRows" => tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

/-- The lower prepare shared with the next lower scheduler step on retry. -/
abbrev UdpRetryPrepare (lower : Network R MB) (tick : U64) : Prop :=
  ∃ offer written, (networkTakes R MB).LayerInst.prepare lower tick = ok (offer, written)

/-- Lower-layer receipts on the actual retry paths of one native UDP step. -/
structure UdpRetryNetwork (ready after : State) (pending : layer.Pending (Frame U32)) : Prop where
  unchanged : UdpRetryPrepare ⟨ready.ifaceState.stack.link, ready.ifaceState.stack.ip, pending⟩
    ready.ifaceState.stack.last_now
  ipWait : ∀ {request : IpSend U32 Unit} {waiting : StackDriven.IpState R MB},
    (ipLayer R MB).header ready.ifaceState.stack.ip request = ok (.Later, ready.ifaceState.stack.ip) →
    (ipLayer R MB).want ready.ifaceState.stack.ip ready.ifaceState.stack.last_now request = ok waiting →
    UdpRetryPrepare ⟨ready.ifaceState.stack.link, waiting, pending⟩ ready.ifaceState.stack.last_now
  linkWait : ∀ {request : Frame U32},
    linkTakes.LayerInst.want ready.ifaceState.stack.link ready.ifaceState.stack.last_now request =
      ok after.ifaceState.stack.link →
    after.ifaceState.stack.ip = ready.ifaceState.stack.ip →
    UdpRetryPrepare ⟨after.ifaceState.stack.link, after.ifaceState.stack.ip, pending⟩
      ready.ifaceState.stack.last_now

/-- Every active native UDP result selects one matching send, device
denial or retry receipt. Match actual lower headers and returned states
in both media before replaying the TCP row table. -/
theorem udp_active_step_replay
    {before : Point} {ready after : State} {isIp : Bool} {went : iface.Went}
    {idleTcp : fictionet_layer_tcp.Tcp TM B G C O} {pending : layer.Pending (Frame U32)}
    {UEv UF UU UW UN UQ UA : Type} {udpApi : Api (fictionet_layer_udp.Udp UM U P Rows Addr) UQ UA}
    {udpRfc : Machines.Rfc UEv UF UU UW UN}
    {udpReading udpBound udpBack udpBackUp udpRel udpSized udpWait udpArrival udpLogs udpHistory}
    {IE IF IU IW IN IQ IA : Type} {ipApi : Api (StackDriven.IpState R MB) IQ IA}
    {ipRfc : Machines.Rfc IE IF IU IW IN}
    {ipReading ipBound ipBack ipBackUp ipRel ipSizedDown ipWait ipArrival ipLogs ipHistory}
    {ipCfg e4 e6 g4 g6 q}
    (udpSpec : MeetsRfc (StackDriven.udpTakes Udp) udpApi udpRfc
      udpReading udpBound udpBack udpBackUp udpRel udpSized (fun request n => n = request.payload.val)
      udpWait udpArrival)
    (ipSpec : MeetsRfc (ipTakes R MB) ipApi ipRfc
      ipReading ipBound ipBack ipBackUp ipRel (fun request n => n = request.payload.val) ipSizedDown
      ipWait ipArrival)
    (udpLive : udpRel ready.sockets.udp.udp udpLogs udpHistory)
    (ipLive : ipRel ready.ifaceState.stack.ip ipLogs ipHistory)
    (rows : RowsLawful TcpRows)
    (related : RelatedByRows TcpRows before.concrete.ifaceState before.concrete.sockets
      before.control before.joined)
    (start : UdpPrepareStart (tcp := tcp) before ready idleTcp pending)
    (retry : UdpRetryNetwork ready after pending)
    (medium : ready.ifaceState.stack.link.medium = if isIp then .Ip else .Ethernet)
    (bareLive : isIp = true →
      StackDriven.Own (⟨ready.ifaceState.stack, ⟨ready.sockets.tcp.host, ready.sockets.udp.udp⟩⟩ :
        StackDriven.State R MB TM B G C O UM U P Rows Addr) ∧
      IpLayerSend.IpInv (ipMem R MB) ipCfg e4 e6 g4 g6 ready.ifaceState.stack.ip q)
    (linkLive : isIp = false → LinkLayerArp.LinkCoherent ready.ifaceState.stack.link)
    (linkRead : isIp = false → ∀ req, ∃ route link,
      Link.prepare_header linkMem ready.ifaceState.stack.link req = ok (route, link))
    (frameBound : HEADER.val + ipBound + udpBound ≤ Usize.max)
    (ipHeaderBound : ipBound ≤ U32.max)
    (deviceSize : ∀ {len : Usize} {buf : Slice U8} {back}, driver.transmit before.concrete.dev now len =
      ok (some buf, back) → len ≤ buf.len → buf.len = len)
    (active : went ≠ .Nothing)
    (returned : iface.egress.InterfaceOf.udp_step isIp driver tcp udp ready.ifaceState now
      ready.dev ready.sockets = ok (went, after.toTuple)) :
    ∃ control joined frames,
      TurnStepJoinedByRows driver tcp udp now before.concrete.ifaceState before.concrete.dev
        before.concrete.sockets before.control before.joined went frames
        after.ifaceState after.dev after.sockets control joined := by
  obtain ⟨offer, next, _, prepared, _, _, _, _⟩ :=
    udpSpec.prepare ready.ifaceState.stack.last_now udpLive
  have readIp (request : IpSend U32 Unit) : ∃ answer ip,
      (ipLayer R MB).header ready.ifaceState.stack.ip request = ok (answer, ip) := by
    obtain ⟨header, ip, ran, _, _, _, _⟩ := ipSpec.header request ipLive
    exact ⟨header, ip, ran⟩
  rcases udp_step_decision ⟨offer, next, prepared⟩ readIp linkRead returned with
    ⟨empty, _⟩ | ⟨_, send, offered, udpReady, decision⟩
  · exact (active empty).elim
  cases decision with
  | ipWait header =>
    obtain ⟨waiting, _, want, _⟩ := ipSpec.want ready.ifaceState.stack.last_now send.requested ipLive
    obtain ⟨_, _, lower⟩ := retry.ipWait header want
    exact udp_ip_wait_replay isIp ipSpec ipLive udpSpec udpLive rows related start
      udpReady header want (network_ip_wait_has_no_resolution header want) lower returned
  | ipRefused header =>
    obtain ⟨_, _, lower⟩ := retry.unchanged
    exact udp_ip_refused_replay isIp udpSpec udpLive rows related start udpReady header lower returned
  | bareReady header carried =>
    obtain ⟨own, ipInv⟩ := bareLive rfl
    exact udp_bare_ready_replay udpSpec ipSpec udpLive ipLive rows related start
      (by simpa only [↓reduceIte] using medium) udpReady carried header own ipInv
      (by omega) deviceSize returned
  | bareDisabled header destination hop =>
    obtain ⟨_, _, lower⟩ := retry.unchanged
    obtain ⟨_, _, ran, _, _, bounded, _⟩ := ipSpec.header send.requested ipLive
    have ready := (Library.ok_pair_inj (ran.symm.trans header)).1
    exact udp_ip_link_disabled_replay true udpSpec udpLive rows related start udpReady header
      destination hop ((bounded _ ready).1.trans ipHeaderBound) lower returned
  | ethernetReady header route =>
    have ethernet : ready.ifaceState.stack.link.medium = .Ethernet := by
      simpa only [Bool.false_eq_true, ↓reduceIte] using medium
    have linkHeader := udp_ethernet_link_offer_size ethernet route
    rw [linkHeader] at route
    exact udp_ethernet_ready_replay udpSpec ipSpec udpLive ipLive (linkLive rfl)
      rows related start ethernet udpReady header route frameBound deviceSize returned
  | ethernetWait header route =>
    obtain ⟨wanted, ipKept⟩ := udp_ethernet_link_wait_wants udpReady header route returned
    have linkKept := link_prepare_nonready_keeps_link (fun _ eq => by cases eq) route
    rw [linkKept] at wanted
    obtain ⟨_, _, lower⟩ := retry.linkWait wanted ipKept
    exact udp_ethernet_link_wait_replay rows related start udpReady header route lower returned
  | ethernetRefused header route =>
    have linkKept := link_prepare_nonready_keeps_link (fun _ eq => by cases eq) route
    obtain ⟨_, _, lower⟩ := retry.unchanged
    exact udp_ethernet_link_refused_replay ipSpec ipLive udpSpec udpLive rows related start
      udpReady header route ipHeaderBound (by simpa only [linkKept] using lower) returned

#print axioms udp_active_step_replay

end StackGlue.Poll
