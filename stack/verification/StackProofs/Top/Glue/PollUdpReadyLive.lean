import StackProofs.Top.Glue.PollUdpEthernetMatch
import StackProofs.Top.Glue.PollUdpFallback
import StackProofs.Top.Glue.PollIpHeader
import LinkLayer.Lemmas.Arp.Hint.Header

/-! Match a ready UDP Ethernet step using the live UDP and IP receipts
and the Link neighbour invariant. -/

open Aeneas Aeneas.Std Result fictionet_stack fictionet_layer_link
open fictionet_core fictionet_interface_datagrams fictionet_interface_packets
open StackDriven.Prepare (ifacePrepare ipLayer ipTakes networkTakes)
open StackEffect.Tx (linkMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D} {now : time.Instant}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Point" => EgressPoint R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Tcp" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "Udp" => udp.fictionet_layer_udpmemoryMemoryInst

/-- When the lower chain is quiet and Ethernet can send the selected
UDP offer, the live layer receipts determine the reservation, exact
grant length, resolved MAC, frame and full device and socket writebacks. -/
theorem udp_ethernet_primary_ready_live
    {start : Point} {out : State} {went : iface.Went}
    {nextUdp : fictionet_layer_udp.Udp UM U P Rows Addr}
    {offer : layer.Header (IpSend U32 Unit)} {header : layer.Header (Frame U32)}
    {ip : StackDriven.IpState R MB} {link : StackDriven.LinkState}
    {mac : Std.Array U8 6#usize} {networkPending : layer.Pending (Frame U32)}
    {UEv UF UU UW UN UQ UA : Type} {udpApi : Machines.Calls.Api (fictionet_layer_udp.Udp UM U P Rows Addr) UQ UA}
    {udpRfc : Machines.Rfc UEv UF UU UW UN}
    {udpReading udpBound udpBack udpBackUp udpRel udpSized udpWait udpArrival udpLogs udpHistory}
    {IE IF IU IW IN IQ IA : Type} {ipApi : Machines.Calls.Api (StackDriven.IpState R MB) IQ IA}
    {ipRfc : Machines.Rfc IE IF IU IW IN}
    {ipReading ipBound ipBack ipBackUp ipRel ipSizedDown ipWait ipArrival ipLogs ipHistory}
    (udpSpec : Machines.Calls.MeetsRfc (StackDriven.udpTakes Udp) udpApi udpRfc
      udpReading udpBound udpBack udpBackUp udpRel udpSized (fun request n => n = request.payload.val)
      udpWait udpArrival)
    (ipSpec : Machines.Calls.MeetsRfc (ipTakes R MB) ipApi ipRfc
      ipReading ipBound ipBack ipBackUp ipRel (fun request n => n = request.payload.val) ipSizedDown
      ipWait ipArrival)
    (udpLive : udpRel start.concrete.sockets.udp.udp udpLogs udpHistory)
    (ipLive : ipRel start.concrete.ifaceState.stack.ip ipLogs ipHistory)
    (coherent : LinkLayerArp.LinkCoherent start.concrete.ifaceState.stack.link)
    (related : start.related)
    (turn : start.concrete.ifaceState.stack.turn = .Second)
    (medium : start.concrete.ifaceState.stack.link.medium = .Ethernet)
    (quiet : (networkTakes R MB).LayerInst.prepare
      ⟨start.concrete.ifaceState.stack.link, start.concrete.ifaceState.stack.ip, start.control.networkPending⟩
      start.concrete.ifaceState.stack.last_now =
      ok (none, ⟨start.concrete.ifaceState.stack.link, start.concrete.ifaceState.stack.ip, networkPending⟩))
    (udpReady : (StackDriven.udpTakes Udp).LayerInst.prepare start.concrete.sockets.udp.udp
      start.concrete.ifaceState.stack.last_now = ok (some offer, nextUdp))
    (ipReady : (ipLayer R MB).header start.concrete.ifaceState.stack.ip offer.requested =
      ok (.Now header, ip))
    (linkReady : Link.prepare_header linkMem start.concrete.ifaceState.stack.link header.requested =
      ok (.Now ⟨HEADER, mac, MIN_FRAME⟩, link))
    (bound : HEADER.val + ipBound + udpBound ≤ Usize.max)
    (deviceSize : ∀ {len : Usize} {buf : Slice U8} {back}, driver.transmit start.concrete.dev now len =
      ok (some buf, back) → len ≤ buf.len → buf.len = len)
    (returned : iface.egress.InterfaceOf.udp_step false driver tcp udp start.concrete.ifaceState now
      start.concrete.dev start.concrete.sockets = ok (went, out.toTuple)) :
    ∃ control joined frames,
      TurnStepJoined driver tcp udp now start.concrete.ifaceState start.concrete.dev
        start.concrete.sockets start.control start.joined went frames
        out.ifaceState out.dev out.sockets control joined := by
  let s := start.concrete.ifaceState.stack
  obtain ⟨rfl, least⟩ := ip_ready_header_state ipReady
  obtain ⟨actualUdp, wroteUdp, _, readUdp, _, _, udpOffers, _⟩ := udpSpec.prepare s.last_now udpLive
  obtain ⟨rfl, sameUdp⟩ := Prod.mk.inj (Library.ok_inj (readUdp.symm.trans udpReady))
  subst wroteUdp
  obtain ⟨udpFits, payloadSize, _⟩ := udpOffers offer rfl
  obtain ⟨answer, ipOut, readIp, _, _, ipOffers, _⟩ := ipSpec.header offer.requested ipLive
  obtain ⟨rfl, _⟩ := Prod.mk.inj (Library.ok_inj (readIp.symm.trans ipReady))
  have ipFits := (ipOffers header rfl).1
  obtain ⟨offset, offsetSum, offsetLen⟩ :=
    Library.ok_of_spec (Usize.add_spec (x := HEADER) (y := header.len) (by omega))
  obtain ⟨total, totalSum, totalLen⟩ :=
    Library.ok_of_spec (Usize.add_spec (x := offset) (y := offer.len) (by omega))
  have noPad : HEADER + header.least = ok HEADER := by
    rw [least]
    obtain ⟨sum, added, len⟩ := Library.ok_of_spec (Usize.add_spec (x := HEADER) (y := 0#usize) (by scalar_tac))
    rw [added, show sum = HEADER from UScalar.eq_of_val_eq (by scalar_tac)]
  have minFits : ¬ MIN_FRAME < HEADER := by rw [MIN_FRAME, HEADER]; scalar_tac
  obtain ⟨native, joined⟩ := prepare_udp_eth_ready_any_eq Tcp Udp s start.concrete.sockets.tcp.host
    start.concrete.sockets.tcp.host start.concrete.sockets.udp.udp nextUdp
    start.control.holder start.control.networkPending networkPending start.control.transportPending
    offer header link s.ip mac offset total udpReady (fun first => by rw [turn] at first; cases first)
    quiet ipReady linkReady minFits noPad offsetSum totalSum
  obtain ⟨linkHeader, chosen, mediumOut⟩ := LinkLayerArp.ethernet_header_destination coherent medium linkReady
  let frameLen := if total < MIN_FRAME then MIN_FRAME else total
  let plan : tx.EthPlan := ⟨offset, total, frameLen, mac, offer.requested, header.requested⟩
  let stagedState : State := {
    start.concrete with
    ifaceState := { start.concrete.ifaceState with stack := { s with link, turn := .Second } }
    sockets := { start.concrete.sockets with udp := { start.concrete.sockets.udp with udp := nextUdp } } }
  let control : Control := { start.control with networkPending, transportPending := .Upper offset offer.requested total }
  let staged : Point := ⟨stagedState, control, joinedView stagedState.ifaceState stagedState.sockets control⟩
  have prepared : ifacePrepare Tcp Udp R MB start.joined s.last_now =
      ok (some ⟨frameLen, (), 0#usize⟩, staged.joined) := by
    rw [related]
    have selected : s.turn = .Second := turn
    rw [selected] at joined
    simpa only [staged, stagedState, control, frameLen, joinedView, turn, tcp_after_preference] using joined
  have roomLink : HEADER ≤ offset := by change HEADER.val ≤ offset.val; omega
  have roomIp : offset ≤ total := by change offset.val ≤ total.val; omega
  have frameFits : total ≤ frameLen := by
    unfold frameLen
    split
    · exact le_of_lt (by assumption)
    · exact le_rfl
  refine udp_ethernet_ready_step_to_joined (plan := plan) related (staged := staged) rfl prepared
    native rfl rfl rfl rfl rfl rfl rfl mediumOut ipReady linkHeader chosen ?_
    roomLink roomIp frameFits deviceSize returned
  intro packet wire nextIp packetLength wrapped
  have room : header.len.val ≤ packet.length := by change packet.length + HEADER.val = total.val at packetLength; omega
  have payload : packet.length - header.len.val = offer.requested.payload.val := by
    change packet.length + HEADER.val = total.val at packetLength
    omega
  exact ip_live_wrap_length ipSpec ipLive ipReady room payload wrapped

#print axioms udp_ethernet_primary_ready_live

end StackGlue.Poll
