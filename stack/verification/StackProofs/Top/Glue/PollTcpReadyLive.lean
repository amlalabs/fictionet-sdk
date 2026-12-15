import StackProofs.Top.Glue.PollTcpEthernetMatch
import StackProofs.Top.Glue.PollTcpPayload
import StackProofs.Top.Glue.PollIpHeader
import LinkLayer.Lemmas.Arp.Hint.Header

/-! Match a ready TCP Ethernet step using the live TCP and IP receipts
and the Link neighbour invariant. -/

open Aeneas Aeneas.Std Result fictionet_stack fictionet_layer_link
open fictionet_core fictionet_interface_datagrams fictionet_interface_packets
open StackDriven.Prepare (ifacePrepare ipLayer ipTakes networkTakes)
open StackEffect.Tx (ipMem linkMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D} {now : time.Instant}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Point" => EgressPoint R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Tcp" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "TcpTakes" =>
  fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple Tcp
local notation "Udp" => udp.fictionet_layer_udpmemoryMemoryInst

/-- When the lower chain is quiet and Ethernet can send the selected
TCP offer, the live layer receipts determine the reservation, exact
grant length, resolved MAC, frame and full device and socket writebacks. -/
theorem tcp_ethernet_ready_live
    {start : Point} {nativeStart out : State} {went : iface.Went}
    {idleUdp : fictionet_layer_udp.Udp UM U P Rows Addr}
    {nextTcp : fictionet_layer_tcp.Tcp TM B G C O}
    {offer : layer.Header (IpSend U32 Unit)} {header : layer.Header (Frame U32)}
    {ip : StackDriven.IpState R MB} {link : StackDriven.LinkState}
    {mac : Std.Array U8 6#usize} {networkPending : layer.Pending (Frame U32)}
    {TEv TF TU TW TN TQ TA : Type} {tcpApi : Machines.Calls.Api (fictionet_layer_tcp.Tcp TM B G C O) TQ TA}
    {tcpRfc : Machines.Rfc TEv TF TU TW TN}
    {tcpReading tcpBound tcpBack tcpBackUp tcpRel tcpSized tcpSizedDown tcpWait tcpArrival tcpLogs tcpHistory}
    {IE IF IU IW IN IQ IA : Type} {ipApi : Machines.Calls.Api (StackDriven.IpState R MB) IQ IA}
    {ipRfc : Machines.Rfc IE IF IU IW IN}
    {ipReading ipBound ipBack ipBackUp ipRel ipSizedDown ipWait ipArrival ipLogs ipHistory}
    (tcpSpec : Machines.Calls.MeetsRfc TcpTakes tcpApi tcpRfc
      tcpReading tcpBound tcpBack tcpBackUp tcpRel tcpSized tcpSizedDown tcpWait tcpArrival)
    (ipSpec : Machines.Calls.MeetsRfc (ipTakes R MB) ipApi ipRfc
      ipReading ipBound ipBack ipBackUp ipRel (fun request n => n = request.payload.val) ipSizedDown
      ipWait ipArrival)
    (tcpLive : tcpRel nativeStart.sockets.tcp.host tcpLogs tcpHistory)
    (ipLive : ipRel nativeStart.ifaceState.stack.ip ipLogs ipHistory)
    (coherent : LinkLayerArp.LinkCoherent nativeStart.ifaceState.stack.link)
    (related : start.related)
    (turn : nativeStart.ifaceState.stack.turn = start.concrete.ifaceState.stack.turn)
    (clock : nativeStart.ifaceState.stack.last_now = start.concrete.ifaceState.stack.last_now)
    (device : nativeStart.dev = start.concrete.dev)
    (facade : nativeStart.ifaceState = { start.concrete.ifaceState with stack := nativeStart.ifaceState.stack })
    (udpIdle : nativeStart.ifaceState.stack.turn = .Second →
      (udpLayer Udp).prepare start.concrete.sockets.udp.udp
        nativeStart.ifaceState.stack.last_now = ok (none, idleUdp))
    (udpWrite : nativeStart.sockets.udp.udp =
      udp_after_preference nativeStart.ifaceState.stack.turn start.concrete.sockets.udp.udp idleUdp)
    (tcpSame : nativeStart.sockets.tcp.host = start.concrete.sockets.tcp.host)
    (medium : nativeStart.ifaceState.stack.link.medium = .Ethernet)
    (quiet : (networkTakes R MB).LayerInst.prepare start.joined.lower nativeStart.ifaceState.stack.last_now =
      ok (none, ⟨nativeStart.ifaceState.stack.link, nativeStart.ifaceState.stack.ip, networkPending⟩))
    (tcpReady : (tcpLayer Tcp).prepare nativeStart.sockets.tcp.host
      nativeStart.ifaceState.stack.last_now = ok (some offer, nextTcp))
    (carried : Link.supports_family linkMem nativeStart.ifaceState.stack.link offer.requested.destination = ok true)
    (ipReady : (ipLayer R MB).header nativeStart.ifaceState.stack.ip offer.requested =
      ok (.Now header, ip))
    (linkReady : Link.prepare_header linkMem nativeStart.ifaceState.stack.link header.requested =
      ok (.Now ⟨HEADER, mac, MIN_FRAME⟩, link))
    (bound : HEADER.val + ipBound + tcpBound ≤ Usize.max) (maxPayload : tcpBound ≤ 65535)
    (deviceSize : ∀ {len : Usize} {buf : Slice U8} {back}, driver.transmit start.concrete.dev now len =
      ok (some buf, back) → len ≤ buf.len → buf.len = len)
    (returned : iface.egress.InterfaceOf.tcp_step false driver tcp udp nativeStart.ifaceState now
      nativeStart.dev nativeStart.sockets = ok (went, out.toTuple)) :
    ∃ control joined frames,
      TurnStepJoined driver tcp udp now start.concrete.ifaceState start.concrete.dev
        start.concrete.sockets start.control start.joined went frames
        out.ifaceState out.dev out.sockets control joined := by
  let s := nativeStart.ifaceState.stack
  obtain ⟨rfl, least⟩ := ip_ready_header_state ipReady
  obtain ⟨actualTcp, wroteTcp, _, readTcp, _, _, tcpOffers, _⟩ := tcpSpec.prepare s.last_now tcpLive
  obtain ⟨rfl, sameTcp⟩ := Prod.mk.inj (Library.ok_inj (readTcp.symm.trans tcpReady))
  subst wroteTcp
  have tcpFits := (tcpOffers offer rfl).1
  have payloadSize := tcp_prepared_payload_length (Nat.le_trans tcpFits maxPayload) tcpReady
  obtain ⟨answer, ipOut, readIp, _, _, ipOffers, _⟩ := ipSpec.header offer.requested ipLive
  obtain ⟨rfl, _⟩ := Prod.mk.inj (Library.ok_inj (readIp.symm.trans ipReady))
  have ipFits := (ipOffers header rfl).1
  obtain ⟨offset, offsetSum, offsetLen⟩ :=
    Library.ok_of_spec (Usize.add_spec (x := HEADER) (y := header.len) (by omega))
  obtain ⟨total, totalSum, totalLen⟩ :=
    Library.ok_of_spec (Usize.add_spec (x := offset) (y := offer.len) (by omega))
  have noPad : HEADER + header.least = ok HEADER := by
    rw [least]
    have zero : (0#usize : Usize).val = 0 := rfl
    obtain ⟨sum, added, len⟩ := Library.ok_of_spec (Usize.add_spec (x := HEADER) (y := 0#usize) (by rw [zero, Nat.add_zero]; omega))
    rw [added, show sum = HEADER from UScalar.eq_of_val_eq (len.trans (Nat.add_zero _))]
  have minFits : ¬ MIN_FRAME < HEADER := by rw [MIN_FRAME, HEADER]; decide
  obtain ⟨native, joined⟩ := prepare_tcp_eth_ready_after_lower Tcp Udp s nativeStart.sockets.tcp.host
    nextTcp start.concrete.sockets.udp.udp idleUdp
    start.control.holder start.joined.lower networkPending start.control.transportPending
    offer header link mac offset total tcpReady udpIdle
    quiet carried ipReady linkReady minFits noPad offsetSum totalSum
  obtain ⟨linkHeader, chosen, mediumOut⟩ := LinkLayerArp.ethernet_header_destination coherent medium linkReady
  let frameLen := if total < MIN_FRAME then MIN_FRAME else total
  let plan : tx.EthPlan := ⟨offset, total, frameLen, mac, offer.requested, header.requested⟩
  let stagedState : State := {
    nativeStart with
    ifaceState := { start.concrete.ifaceState with stack := { s with link, turn := .First } }
    sockets := { nativeStart.sockets with tcp := { nativeStart.sockets.tcp with host := nextTcp } } }
  let control : Control := { start.control with networkPending, transportPending := .Upper offset offer.requested total }
  let staged : Point := ⟨stagedState, control, joinedView stagedState.ifaceState stagedState.sockets control⟩
  have prepared : ifacePrepare Tcp Udp R MB start.joined start.concrete.ifaceState.stack.last_now =
      ok (some ⟨frameLen, (), 0#usize⟩, staged.joined) := by
    have starts : start.joined = ⟨start.joined.lower,
        ⟨start.concrete.sockets.tcp.host, fictionet_layer_tcp.PROTOCOL, start.concrete.sockets.udp.udp,
          fictionet_layer_udp.PROTOCOL, s.turn, start.control.holder⟩, start.control.transportPending⟩ := by
      rw [related, joinedView, turn]
    rw [starts, ← clock]
    simpa only [staged, stagedState, control, frameLen, joinedView, tcpSame, udpWrite] using joined
  have roomLink : HEADER ≤ offset := by change HEADER.val ≤ offset.val; omega
  have roomIp : offset ≤ total := by change offset.val ≤ total.val; omega
  have frameFits : total ≤ frameLen := by
    unfold frameLen
    split
    · exact le_of_lt (by assumption)
    · exact le_rfl
  refine tcp_ethernet_ready_step_to_joined (plan := plan) related (staged := staged) rfl prepared
    native rfl clock device device facade rfl rfl rfl rfl mediumOut ipReady linkHeader chosen ?_
    roomLink roomIp frameFits (fun sent enough => deviceSize (device ▸ sent) enough) returned
  intro packet wire nextIp packetLength wrapped
  have room : header.len.val ≤ packet.length := by change packet.length + HEADER.val = total.val at packetLength; omega
  have payload : packet.length - header.len.val = offer.requested.payload.val := by
    change packet.length + HEADER.val = total.val at packetLength
    omega
  exact ip_live_wrap_length ipSpec ipLive ipReady room payload wrapped

#print axioms tcp_ethernet_ready_live

/-- When the lower chain is quiet and the bare IP medium can send the selected
TCP offer, the live layer receipts determine the reservation, exact
grant length, frame and full device and socket writebacks. -/
theorem tcp_bare_ready_live
    {start : Point} {nativeStart out : State} {went : iface.Went}
    {idleUdp : fictionet_layer_udp.Udp UM U P Rows Addr}
    {nextTcp : fictionet_layer_tcp.Tcp TM B G C O}
    {offer : layer.Header (IpSend U32 Unit)} {header : layer.Header (Frame U32)}
    {ipCfg e4 e6 g4 g6 q} {ip : StackDriven.IpState R MB} {networkPending : layer.Pending (Frame U32)}
    {TEv TF TU TW TN TQ TA : Type} {tcpApi : Machines.Calls.Api (fictionet_layer_tcp.Tcp TM B G C O) TQ TA}
    {tcpRfc : Machines.Rfc TEv TF TU TW TN}
    {tcpReading tcpBound tcpBack tcpBackUp tcpRel tcpSized tcpSizedDown tcpWait tcpArrival tcpLogs tcpHistory}
    {IE IF IU IW IN IQ IA : Type} {ipApi : Machines.Calls.Api (StackDriven.IpState R MB) IQ IA}
    {ipRfc : Machines.Rfc IE IF IU IW IN}
    {ipReading ipBound ipBack ipBackUp ipRel ipSizedDown ipWait ipArrival ipLogs ipHistory}
    (tcpSpec : Machines.Calls.MeetsRfc TcpTakes tcpApi tcpRfc
      tcpReading tcpBound tcpBack tcpBackUp tcpRel tcpSized tcpSizedDown tcpWait tcpArrival)
    (ipSpec : Machines.Calls.MeetsRfc (ipTakes R MB) ipApi ipRfc
      ipReading ipBound ipBack ipBackUp ipRel (fun request n => n = request.payload.val) ipSizedDown
      ipWait ipArrival)
    (tcpLive : tcpRel nativeStart.sockets.tcp.host tcpLogs tcpHistory)
    (ipLive : ipRel nativeStart.ifaceState.stack.ip ipLogs ipHistory)
    (related : start.related)
    (turn : nativeStart.ifaceState.stack.turn = start.concrete.ifaceState.stack.turn)
    (clock : nativeStart.ifaceState.stack.last_now = start.concrete.ifaceState.stack.last_now)
    (device : nativeStart.dev = start.concrete.dev)
    (facade : nativeStart.ifaceState = { start.concrete.ifaceState with stack := nativeStart.ifaceState.stack })
    (udpIdle : nativeStart.ifaceState.stack.turn = .Second →
      (udpLayer Udp).prepare start.concrete.sockets.udp.udp
        nativeStart.ifaceState.stack.last_now = ok (none, idleUdp))
    (udpWrite : nativeStart.sockets.udp.udp =
      udp_after_preference nativeStart.ifaceState.stack.turn start.concrete.sockets.udp.udp idleUdp)
    (tcpSame : nativeStart.sockets.tcp.host = start.concrete.sockets.tcp.host)
    (medium : nativeStart.ifaceState.stack.link.medium = .Ip)
    (quiet : (networkTakes R MB).LayerInst.prepare start.joined.lower nativeStart.ifaceState.stack.last_now =
      ok (none, ⟨nativeStart.ifaceState.stack.link, nativeStart.ifaceState.stack.ip, networkPending⟩))
    (tcpReady : (tcpLayer Tcp).prepare nativeStart.sockets.tcp.host
      nativeStart.ifaceState.stack.last_now = ok (some offer, nextTcp))
    (carried : Link.supports_family linkMem nativeStart.ifaceState.stack.link offer.requested.destination = ok true)
    (ipReady : (ipLayer R MB).header nativeStart.ifaceState.stack.ip offer.requested =
      ok (.Now header, ip))
    (own : StackDriven.Own (⟨nativeStart.ifaceState.stack,
      ⟨nativeStart.sockets.tcp.host, nativeStart.sockets.udp.udp⟩⟩ :
        StackDriven.State R MB TM B G C O UM U P Rows Addr))
    (ipInv : IpLayerSend.IpInv (ipMem R MB) ipCfg e4 e6 g4 g6 nativeStart.ifaceState.stack.ip q)
    (bound : ipBound + tcpBound ≤ Usize.max) (maxPayload : tcpBound ≤ 65535)
    (deviceSize : ∀ {len : Usize} {buf : Slice U8} {back}, driver.transmit start.concrete.dev now len =
      ok (some buf, back) → len ≤ buf.len → buf.len = len)
    (returned : iface.egress.InterfaceOf.tcp_step true driver tcp udp nativeStart.ifaceState now
      nativeStart.dev nativeStart.sockets = ok (went, out.toTuple)) :
    ∃ control joined frames,
      TurnStepJoined driver tcp udp now start.concrete.ifaceState start.concrete.dev
        start.concrete.sockets start.control start.joined went frames
        out.ifaceState out.dev out.sockets control joined := by
  let s := nativeStart.ifaceState.stack
  have enabled := ip_ready_next_hop_enabled carried ipReady
  obtain ⟨rfl, least⟩ := ip_ready_header_state ipReady
  have fits := bare_ip_offer_fits_link own medium ipInv ipReady
  obtain ⟨actualTcp, wroteTcp, _, readTcp, _, _, tcpOffers, _⟩ := tcpSpec.prepare s.last_now tcpLive
  obtain ⟨rfl, sameTcp⟩ := Prod.mk.inj (Library.ok_inj (readTcp.symm.trans tcpReady))
  subst wroteTcp
  have tcpFits := (tcpOffers offer rfl).1
  have payloadSize := tcp_prepared_payload_length (Nat.le_trans tcpFits maxPayload) tcpReady
  obtain ⟨answer, ipOut, readIp, _, _, ipOffers, _⟩ := ipSpec.header offer.requested ipLive
  obtain ⟨rfl, _⟩ := Prod.mk.inj (Library.ok_inj (readIp.symm.trans ipReady))
  have ipFits := (ipOffers header rfl).1
  obtain ⟨total, totalSum, totalLen⟩ :=
    Library.ok_of_spec (Usize.add_spec (x := header.len) (y := offer.len) (by omega))
  have noPad : ¬ total < header.least := by
    rw [least]
    exact Nat.not_lt_zero _
  obtain ⟨native, joined⟩ := prepare_tcp_ip_ready_after_lower Tcp Udp s nativeStart.sockets.tcp.host
    nextTcp start.concrete.sockets.udp.udp idleUdp
    start.control.holder start.joined.lower networkPending start.control.transportPending
    offer header total tcpReady udpIdle quiet medium carried ipReady enabled fits totalSum noPad
  let plan : tx.IpPlan := ⟨header.len, total, offer.requested⟩
  let stagedState : State := {
    nativeStart with
    ifaceState := { start.concrete.ifaceState with stack := { s with turn := .First } }
    sockets := { nativeStart.sockets with tcp := { nativeStart.sockets.tcp with host := nextTcp } } }
  let control : Control := { start.control with networkPending, transportPending := .Upper header.len offer.requested total }
  let staged : Point := ⟨stagedState, control, joinedView stagedState.ifaceState stagedState.sockets control⟩
  have prepared : ifacePrepare Tcp Udp R MB start.joined start.concrete.ifaceState.stack.last_now =
      ok (some ⟨total, (), 0#usize⟩, staged.joined) := by
    have starts : start.joined = ⟨start.joined.lower,
        ⟨start.concrete.sockets.tcp.host, fictionet_layer_tcp.PROTOCOL, start.concrete.sockets.udp.udp,
          fictionet_layer_udp.PROTOCOL, s.turn, start.control.holder⟩, start.control.transportPending⟩ := by
      rw [related, joinedView, turn]
    rw [starts, ← clock]
    simpa only [staged, stagedState, control, joinedView, tcpSame, udpWrite] using joined
  have room : header.len ≤ total := by change header.len.val ≤ total.val; omega
  refine tcp_bare_ready_step_to_joined (plan := plan) related (staged := staged) rfl prepared
    native rfl clock device device facade rfl rfl rfl rfl medium ipReady enabled fits ?_
    room (fun sent enough => deviceSize (device ▸ sent) enough) returned
  intro packet wire nextIp packetLength wrapped
  have room : header.len.val ≤ packet.length := by change packet.length = total.val at packetLength; omega
  have payload : packet.length - header.len.val = offer.requested.payload.val := by
    change packet.length = total.val at packetLength
    omega
  exact ip_live_wrap_length ipSpec ipLive ipReady room payload wrapped

#print axioms tcp_bare_ready_live

end StackGlue.Poll
