import StackProofs.Top.Glue.PollRelation
import StackProofs.Top.Glue.TcpPrepare
import StackProofs.Top.Glue.TcpBareEmit
import StackProofs.Top.Glue.TcpEthernetEmit
import StackProofs.Top.Glue.TransportIdle
import CoreProofs.Lemmas.Loop.Admissible
import FictionetStack.Groups.iface_egress_InterfaceOf_tcp_turn_loop
import FictionetStack.Groups.sockets_ListenEndpoint
import FictionetStack.Groups.tx_EthPlan
import StackProofs.Effect.Tx.PrepareTcpIp
import StackProofs.Effect.Tx.SendTcpIp
import StackProofs.Effect.Tx.PrepareTcpEth
import StackProofs.Effect.Tx.SendTcpEth
import FictionetStack.Groups.iface_egress_InterfaceOf_send_tcp_eth

/-! # Typed TCP turn steps against the four-layer join

Matches `send_tcp_ip`, `send_tcp_eth`, `tcp_step`, `TcpSockets.egress_done`,
`Tcp.single_row_idle_wake`, and finite `tcp_turn` runs to `ifacePrepare` and
`ifaceEmit` through `PollRelation.Related` and `Related.frame`. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_link
open fictionet_interface_datagrams (IpSend)
open fictionet_interface_packets (Frame)

set_option autoImplicit false

namespace StackGlue.Poll

open StackDriven.Prepare (ifacePrepare ifaceEmit networkTakes ipLayer linkTakes)
open StackEffect.Tx (linkMem)
open StackGlue (tcpLayer udpLayer udp_after_preference prepare_tcp_ip_ready_eq
  prepare_tcp_eth_ready_eq emit_tcp_ip_eq emit_tcp_eth_eq prepare_idle_transports_eq)


section Steps

variable {D : Type} {R MB : Usize}
variable {TM UM TE UE B Runs Rows Owed Meta Payload UdpRows Addresses : Type}
variable (driver : device.Device D)
variable (tcpMem : sockets.TcpMemory TM TE B Runs Rows Owed)
variable (udpMem : sockets.UdpMemory UM UE Meta Payload UdpRows Addresses)

/-- Bare-IP `send_tcp_ip` returns `false` on TX denial without emitting or sending,
preserving the post-prepare joined relation. -/
theorem send_tcp_ip_denied_eq
    (s : iface.InterfaceOf R MB)
    (set : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses)
    (control : Control)
    (joined : Joined R MB TM UM B Runs Rows Owed Meta Payload UdpRows Addresses)
    (plan : tx.IpPlan) (ts : time.Instant) (dev : D)
    (back : Option (Slice U8) → D)
    (related : Related s set control joined)
    (denied : iface.egress.lent driver dev ts plan.total = ok (none, back)) :
    iface.egress.InterfaceOf.send_tcp_ip driver tcpMem udpMem s.stack set plan ts dev =
      ok (false, s.stack, set, back none) ∧
    Related s set control joined := by
  refine ⟨?_, related⟩
  exact (StackEffect.Tx.SendTcpIp.refused denied).run

/-- Ethernet `send_tcp_eth` returns `false` on TX denial without emitting or sending,
preserving the post-prepare joined relation. -/
theorem send_tcp_eth_denied_eq
    (s : iface.InterfaceOf R MB)
    (set : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses)
    (control : Control)
    (joined : Joined R MB TM UM B Runs Rows Owed Meta Payload UdpRows Addresses)
    (plan : tx.EthPlan) (ts : time.Instant) (dev : D)
    (back : Option (Slice U8) → D)
    (related : Related s set control joined)
    (denied : iface.egress.lent driver dev ts plan.frame_len = ok (none, back)) :
    iface.egress.InterfaceOf.send_tcp_eth driver tcpMem udpMem s.stack set plan ts dev =
      ok (false, s.stack, set, back none) ∧
    Related s set control joined := by
  refine ⟨?_, related⟩
  exact (StackEffect.Tx.SendTcpEth.refused denied).run

/-- Bare-IP `send_tcp_ip` on a granted exact-length buffer matches `ifaceEmit`,
writes the exact frame through `lent`'s writeback and `device.send`, and clears
`transportPending`. -/
theorem send_tcp_ip_granted_eq
    (s : iface.InterfaceOf R MB)
    (set : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses)
    (control : Control)
    (joined : Joined R MB TM UM B Runs Rows Owed Meta Payload UdpRows Addresses)
    (plan : tx.IpPlan) (ts : time.Instant) (dev dev' : D)
    (buf payload body packet wire : Slice U8)
    (back : Option (Slice U8) → D) (putPayload putPacket : Slice U8 → Slice U8)
    (nextTcp : fictionet_layer_tcp.Tcp TM B Runs Rows Owed) (ip : _)
    (related : Related s set control joined)
    (pending : control.transportPending = .Upper plan.hdr_len plan.request plan.total)
    (tcpTurn : s.stack.turn = .First)
    (head : plan.hdr_len ≤ plan.total) (grant : plan.total = buf.len)
    (granted : iface.egress.lent driver dev ts plan.total = ok (some buf, back))
    (part : core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice U8) buf
      { start := plan.hdr_len, «end» := plan.total } = ok (payload, putPayload))
    (emitted : fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.emit
      tcpMem.fictionet_layer_tcpmemoryMemoryInst set.tcp.host s.stack.last_now payload =
      ok (nextTcp, body))
    (prefixPacket : core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice U8)
      (putPayload body) { «end» := plan.total } = ok (packet, putPacket))
    (wrapped : (ipLayer R MB).wrap s.stack.ip s.stack.last_now plan.request packet = ok (ip, wire))
    (networkWrap : (networkTakes R MB).LayerInst.wrap
      ⟨s.stack.link, s.stack.ip, control.networkPending⟩ s.stack.last_now plan.request packet =
      ok (⟨s.stack.link, ip, control.networkPending⟩, wire))
    (sentDev : driver.send (back (some (putPacket wire))) = ok dev') :
    let stack' := { s.stack with ip := ip, turn := .Second }
    let set' := { set with tcp := { set.tcp with host := nextTcp } }
    let control' := { control with transportPending := .Nothing }
    iface.egress.InterfaceOf.send_tcp_ip driver tcpMem udpMem s.stack set plan ts dev =
      ok (true, stack', set', dev') ∧
    ifaceEmit tcpMem.fictionet_layer_tcpmemoryMemoryInst udpMem.fictionet_layer_udpmemoryMemoryInst R MB
      joined s.stack.last_now buf =
      ok (joinedView { s with stack := stack' } set' control', putPacket wire) ∧
    Related { s with stack := stack' } set' control'
      (joinedView { s with stack := stack' } set' control') := by
  dsimp only []
  have eqEmit := emit_tcp_ip_eq tcpMem.fictionet_layer_tcpmemoryMemoryInst
    udpMem.fictionet_layer_udpmemoryMemoryInst s.stack set.tcp.host nextTcp set.udp.udp
    control.holder control.networkPending plan buf payload body packet putPayload putPacket ip
    tcpTurn head grant part emitted prefixPacket wire wrapped networkWrap
  refine ⟨?_, ?_, rfl⟩
  · exact (StackEffect.Tx.SendTcpIp.sent granted eqEmit.1 sentDev).run
  · rw [related, joinedView, pending]
    exact eqEmit.2

/-- Ethernet `send_tcp_eth` on a granted exact-length buffer matches `ifaceEmit`,
including padding and IPv6 `link_due` sync, and clears `transportPending`. -/
theorem send_tcp_eth_granted_eq
    (s : iface.InterfaceOf R MB)
    (set : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses)
    (control : Control)
    (joined : Joined R MB TM UM B Runs Rows Owed Meta Payload UdpRows Addresses)
    (plan : tx.EthPlan) (headerLen least : Usize) (ts : time.Instant) (dev dev' : D)
    (buf payload tcpBytes ipPacket ipWire packet frame output : Slice U8)
    (back : Option (Slice U8) → D) (putTcp putIp putFrame : Slice U8 → Slice U8)
    (nextTcp : fictionet_layer_tcp.Tcp TM B Runs Rows Owed) (ip link : _)
    (related : Related s set control joined)
    (pending : control.transportPending = .Upper plan.hdr_len plan.ip_request plan.total)
    (medium : s.stack.link.medium = .Ethernet)
    (turn : s.stack.turn = .First)
    (roomLink : HEADER ≤ plan.hdr_len) (roomIp : plan.hdr_len ≤ plan.total)
    (frameFits : plan.total ≤ plan.frame_len) (grant : plan.frame_len = buf.len)
    (granted : iface.egress.lent driver dev ts plan.frame_len = ok (some buf, back))
    (payloadPart : core.slice.index.Slice.index_mut
      (core.slice.index.SliceIndexRangeUsizeSlice U8) buf { start := plan.hdr_len, «end» := plan.total } =
      ok (payload, putTcp))
    (emitted : fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.emit
      tcpMem.fictionet_layer_tcpmemoryMemoryInst set.tcp.host s.stack.last_now payload =
      ok (nextTcp, tcpBytes))
    (ipPart : core.slice.index.Slice.index_mut
      (core.slice.index.SliceIndexRangeUsizeSlice U8) (putTcp tcpBytes)
      { start := HEADER, «end» := plan.total } = ok (ipPacket, putIp))
    (ipHeader : (ipLayer R MB).header s.stack.ip plan.ip_request =
      ok (.Now ⟨headerLen, plan.link_request, least⟩, s.stack.ip))
    (linkHeader : linkTakes.LayerInst.header s.stack.link plan.link_request =
      ok (.Now ⟨HEADER, (), MIN_FRAME⟩, s.stack.link))
    (chosen : Link.destination_for_send linkMem s.stack.link plan.link_request.next_hop =
      ok (some plan.mac, s.stack.link))
    (ipWrap : (ipLayer R MB).wrap s.stack.ip s.stack.last_now plan.ip_request ipPacket = ok (ip, ipWire))
    (ipWireLen : ipWire.length = ipPacket.length)
    (packetPrefix : core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice U8)
      (putIp ipWire) { «end» := plan.total } = ok (packet, putFrame))
    (linkWrap : Link.wrap_resolved linkMem s.stack.link s.stack.last_now plan.link_request plan.mac packet =
      ok (link, frame))
    (frameLen : frame.length = plan.total.val)
    (pad : (if plan.total < plan.frame_len then do
        let (tail, backPad) ← core.slice.index.Slice.index_mut
          (core.slice.index.SliceIndexRangeFromUsizeSlice U8) (putFrame frame) { start := plan.total }
        let zeros ← core.slice.Slice.fill core.clone.CloneU8 tail 0#u8
        ok (backPad zeros)
      else ok (putFrame frame)) = ok output)
    (sentDev : driver.send (back (some output)) = ok dev') :
    let linkDue :=
      match plan.link_request.next_hop with
      | .V4 _ => s.stack.link_due
      | .V6 _ => if link.due < link.arp_due then link.due else link.arp_due
    let stack' := { s.stack with link, ip, link_due := linkDue, turn := .Second }
    let set' := { set with tcp := { set.tcp with host := nextTcp } }
    let control' := { control with transportPending := .Nothing }
    iface.egress.InterfaceOf.send_tcp_eth driver tcpMem udpMem s.stack set plan ts dev =
      ok (true, stack', set', dev') ∧
    ifaceEmit tcpMem.fictionet_layer_tcpmemoryMemoryInst udpMem.fictionet_layer_udpmemoryMemoryInst R MB
      joined s.stack.last_now buf =
      ok (joinedView { s with stack := stack' } set' control', output) ∧
    Related { s with stack := stack' } set' control'
      (joinedView { s with stack := stack' } set' control') := by
  dsimp only []
  have eqEmit := emit_tcp_eth_eq tcpMem.fictionet_layer_tcpmemoryMemoryInst
    udpMem.fictionet_layer_udpmemoryMemoryInst s.stack set.tcp.host nextTcp set.udp.udp
    control.holder control.networkPending plan headerLen least buf payload tcpBytes ipPacket ipWire
    packet frame output putTcp putIp putFrame ip link medium turn roomLink roomIp frameFits grant
    payloadPart emitted ipPart ipHeader linkHeader chosen ipWrap ipWireLen packetPrefix linkWrap
    frameLen pad
  dsimp only [] at eqEmit
  refine ⟨?_, ?_, rfl⟩
  · exact (StackEffect.Tx.SendTcpEth.sent granted eqEmit.1 sentDev).run
  · rw [related, joinedView, pending]
    exact eqEmit.2

/-- When `prepare_tcp_{ip,eth}` answers `None`, `tcp_step` returns `Nothing`
with only the idle TCP writeback. -/
theorem tcp_step_nothing_eq (IS_IP : Bool)
    (s : iface.InterfaceOf R MB)
    (set : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses)
    (ts : time.Instant) (dev : D)
    (nextTcp : fictionet_layer_tcp.Tcp TM B Runs Rows Owed)
    (tcpIdle : (tcpLayer tcpMem.fictionet_layer_tcpmemoryMemoryInst).prepare
      set.tcp.host s.stack.last_now = ok (none, nextTcp)) :
    iface.egress.InterfaceOf.tcp_step IS_IP driver tcpMem udpMem s ts dev set =
      ok (.Nothing, s, dev, { set with tcp := { set.tcp with host := nextTcp } }) := by
  change fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
    tcpMem.fictionet_layer_tcpmemoryMemoryInst set.tcp.host s.stack.last_now = _ at tcpIdle
  have ip := (StackEffect.Tx.PrepareTcpIp.idle tcpIdle).run
  have eth := (StackEffect.Tx.PrepareTcpEth.idle tcpIdle).run
  cases IS_IP <;>
    simp only [iface.egress.InterfaceOf.tcp_step, ip, eth, bind_ok, uncurry_apply_pair, ↓reduceIte, Bool.false_eq_true]

/-- When lower, TCP, and UDP prepares are all idle, `tcp_step` returns `Nothing`
matching `ifacePrepare = ok (none, ...)` through `Related.frame`. -/
theorem tcp_step_nothing_joined_eq (IS_IP : Bool)
    (s : iface.InterfaceOf R MB)
    (set : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses)
    (control : Control)
    (joined : Joined R MB TM UM B Runs Rows Owed Meta Payload UdpRows Addresses)
    (ts : time.Instant) (dev : D)
    (nextTcp : fictionet_layer_tcp.Tcp TM B Runs Rows Owed)
    (nextUdp : fictionet_layer_udp.Udp UM Meta Payload UdpRows Addresses)
    (nextInner : layer.Pending (Frame U32))
    (related : Related s set control joined)
    (lowerIdle : (networkTakes R MB).LayerInst.prepare
      ⟨s.stack.link, s.stack.ip, control.networkPending⟩ s.stack.last_now =
      ok (none, ⟨s.stack.link, s.stack.ip, nextInner⟩))
    (tcpIdle : (tcpLayer tcpMem.fictionet_layer_tcpmemoryMemoryInst).prepare
      set.tcp.host s.stack.last_now = ok (none, nextTcp))
    (udpIdle : (udpLayer udpMem.fictionet_layer_udpmemoryMemoryInst).prepare
      set.udp.udp s.stack.last_now = ok (none, nextUdp)) :
    let set' := { set with tcp := { set.tcp with host := nextTcp } }
    let setBoth := { set' with udp := { set'.udp with udp := nextUdp } }
    let control' := { control with networkPending := nextInner, transportPending := .Nothing }
    iface.egress.InterfaceOf.tcp_step IS_IP driver tcpMem udpMem s ts dev set =
      ok (.Nothing, s, dev, set') ∧
    ifacePrepare tcpMem.fictionet_layer_tcpmemoryMemoryInst udpMem.fictionet_layer_udpmemoryMemoryInst R MB
      joined s.stack.last_now =
      ok (none, joinedView s setBoth control') ∧
    Related s setBoth control' (joinedView s setBoth control') := by
  dsimp only []
  have bothIdle := prepare_idle_transports_eq tcpMem.fictionet_layer_tcpmemoryMemoryInst
    udpMem.fictionet_layer_udpmemoryMemoryInst s.stack set.tcp.host nextTcp
    set.udp.udp nextUdp control.holder control.networkPending control.transportPending
    ⟨s.stack.link, s.stack.ip, nextInner⟩ lowerIdle tcpIdle udpIdle
  refine ⟨tcp_step_nothing_eq driver tcpMem udpMem IS_IP s set ts dev nextTcp tcpIdle, ?_, rfl⟩
  rw [related, joinedView]
  exact bothIdle.2.2.2.2

/-- Lifting any `prepare_tcp_{ip,eth}` retry writeback through `tcp_step` preserves
the device and updates `Related` via `Related.frame`. -/
theorem tcp_step_retry_eq (IS_IP : Bool)
    (s : iface.InterfaceOf R MB)
    (set : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses)
    (control control' : Control)
    (joined : Joined R MB TM UM B Runs Rows Owed Meta Payload UdpRows Addresses)
    (ts : time.Instant) (dev : D)
    (stack' : Stack R MB) (nextTcp : fictionet_layer_tcp.Tcp TM B Runs Rows Owed)
    (related : Related s set control joined)
    (prep : if IS_IP then
        tx.Stack.prepare_tcp_ip tcpMem.fictionet_layer_tcpmemoryMemoryInst s.stack set.tcp.host =
          ok (.Retry, stack', nextTcp)
      else
        tx.Stack.prepare_tcp_eth tcpMem.fictionet_layer_tcpmemoryMemoryInst s.stack set.tcp.host =
          ok (.Retry, stack', nextTcp)) :
    let s' := { s with stack := stack' }
    let set' := { set with tcp := { set.tcp with host := nextTcp } }
    iface.egress.InterfaceOf.tcp_step IS_IP driver tcpMem udpMem s ts dev set =
      ok (.Retry, s', dev, set') ∧
    Related s' set' control'
      (joinedView s' set' control') := by
  dsimp only []
  refine ⟨?_, Related.frame related (fun _ => joinedView { s with stack := stack' }
    { set with tcp := { set.tcp with host := nextTcp } } control') rfl⟩
  cases IS_IP <;>
    simp only [Bool.false_eq_true, ↓reduceIte] at prep <;>
    simp only [iface.egress.InterfaceOf.tcp_step, prep, bind_ok, uncurry_apply_pair,
      ↓reduceIte, Bool.false_eq_true]

/-- Bare-IP `tcp_step` on TX denial (`Went.Full`) runs `ifacePrepare`, keeps the
prepared state and `Control.transportPending = .Upper ...`, and sends no frame. -/
theorem tcp_step_full_ip_eq
    (s : iface.InterfaceOf R MB)
    (set : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses)
    (control : Control)
    (joined : Joined R MB TM UM B Runs Rows Owed Meta Payload UdpRows Addresses)
    (ts : time.Instant) (dev : D) (back : Option (Slice U8) → D)
    (nextTcp : fictionet_layer_tcp.Tcp TM B Runs Rows Owed)
    (uIdle : fictionet_layer_udp.Udp UM Meta Payload UdpRows Addresses)
    (nextInner : layer.Pending (Frame U32))
    (offer : layer.Header (IpSend U32 Unit)) (header : layer.Header (Frame U32)) (total : Usize)
    (related : Related s set control joined)
    (tcpReady : (tcpLayer tcpMem.fictionet_layer_tcpmemoryMemoryInst).prepare
      set.tcp.host s.stack.last_now = ok (some offer, nextTcp))
    (udpIdle : s.stack.turn = .Second →
      (udpLayer udpMem.fictionet_layer_udpmemoryMemoryInst).prepare
        set.udp.udp s.stack.last_now = ok (none, uIdle))
    (quiet : (networkTakes R MB).LayerInst.prepare
      ⟨s.stack.link, s.stack.ip, control.networkPending⟩ s.stack.last_now =
      ok (none, ⟨s.stack.link, s.stack.ip, nextInner⟩))
    (medium : s.stack.link.medium = .Ip)
    (carried : Link.supports_family linkMem s.stack.link offer.requested.destination = ok true)
    (ipReady : (ipLayer R MB).header s.stack.ip offer.requested = ok (.Now header, s.stack.ip))
    (enabled : ¬ LinkEffect.v6DisabledHop s.stack.link header.requested.next_hop)
    (fits : ¬ header.requested.bytes > LinkEffect.sendMtu s.stack.link header.requested.next_hop)
    (size : header.len + offer.len = ok total) (noPad : ¬ total < header.least)
    (denied : iface.egress.lent driver dev ts total = ok (none, back)) :
    let stack' := { s.stack with turn := .First }
    let s' := { s with stack := stack' }
    let set' := { set with tcp := { set.tcp with host := nextTcp } }
    let setJoined := { set' with
      udp := { set'.udp with udp := udp_after_preference s.stack.turn set.udp.udp uIdle } }
    let control' := { control with
      networkPending := nextInner
      transportPending := .Upper header.len offer.requested total }
    iface.egress.InterfaceOf.tcp_step true driver tcpMem udpMem s ts dev set =
      ok (.Full, s', back none, set') ∧
    ifacePrepare tcpMem.fictionet_layer_tcpmemoryMemoryInst udpMem.fictionet_layer_udpmemoryMemoryInst R MB
      joined s.stack.last_now =
      ok (some ⟨total, (), 0#usize⟩, joinedView s' setJoined control') ∧
    Related s' setJoined control' (joinedView s' setJoined control') := by
  dsimp only []
  have prep := prepare_tcp_ip_ready_eq tcpMem.fictionet_layer_tcpmemoryMemoryInst
    udpMem.fictionet_layer_udpmemoryMemoryInst s.stack set.tcp.host nextTcp
    set.udp.udp uIdle control.holder control.networkPending nextInner control.transportPending
    offer header total tcpReady udpIdle quiet medium carried ipReady enabled fits size noPad
  refine ⟨?_, ?_, rfl⟩
  · unfold iface.egress.InterfaceOf.tcp_step
    simp only [↓reduceIte, prep.1, bind_ok, uncurry_apply_pair]
    let sMid := { s with stack := { s.stack with turn := .First } }
    let setMid := { set with tcp := { set.tcp with host := nextTcp } }
    have deny := (send_tcp_ip_denied_eq driver tcpMem udpMem sMid setMid control (joinedView sMid setMid control)
      ⟨header.len, total, offer.requested⟩ ts dev back rfl denied).1
    dsimp only [sMid, setMid] at deny
    simp only [deny, bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
  · rw [related, joinedView]
    exact prep.2

/-- Ethernet `tcp_step` on TX denial (`Went.Full`) runs `ifacePrepare`, keeps the
prepared state and `Control.transportPending = .Upper ...`, and sends no frame. -/
theorem tcp_step_full_eth_eq
    (s : iface.InterfaceOf R MB)
    (set : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses)
    (control : Control)
    (joined : Joined R MB TM UM B Runs Rows Owed Meta Payload UdpRows Addresses)
    (ts : time.Instant) (dev : D) (back : Option (Slice U8) → D)
    (nextTcp : fictionet_layer_tcp.Tcp TM B Runs Rows Owed)
    (uIdle : fictionet_layer_udp.Udp UM Meta Payload UdpRows Addresses)
    (nextInner : layer.Pending (Frame U32))
    (offer : layer.Header (IpSend U32 Unit)) (header : layer.Header (Frame U32))
    (link : _) (mac : Std.Array U8 6#usize) (offset total : Usize)
    (related : Related s set control joined)
    (tcpReady : (tcpLayer tcpMem.fictionet_layer_tcpmemoryMemoryInst).prepare
      set.tcp.host s.stack.last_now = ok (some offer, nextTcp))
    (udpIdle : s.stack.turn = .Second →
      (udpLayer udpMem.fictionet_layer_udpmemoryMemoryInst).prepare
        set.udp.udp s.stack.last_now = ok (none, uIdle))
    (quiet : (networkTakes R MB).LayerInst.prepare
      ⟨s.stack.link, s.stack.ip, control.networkPending⟩ s.stack.last_now =
      ok (none, ⟨s.stack.link, s.stack.ip, nextInner⟩))
    (carried : Link.supports_family linkMem s.stack.link offer.requested.destination = ok true)
    (ipReady : (ipLayer R MB).header s.stack.ip offer.requested = ok (.Now header, s.stack.ip))
    (linkReady : Link.prepare_header linkMem s.stack.link header.requested =
      ok (.Now ⟨HEADER, mac, MIN_FRAME⟩, link))
    (minFits : ¬ MIN_FRAME < HEADER) (ipLeast : HEADER + header.least = ok HEADER)
    (headerLength : HEADER + header.len = ok offset) (totalLength : offset + offer.len = ok total)
    (denied : iface.egress.lent driver dev ts (if total < MIN_FRAME then MIN_FRAME else total) =
      ok (none, back)) :
    let frameLen := if total < MIN_FRAME then MIN_FRAME else total
    let stack' := { s.stack with link, turn := .First }
    let s' := { s with stack := stack' }
    let set' := { set with tcp := { set.tcp with host := nextTcp } }
    let setJoined := { set' with
      udp := { set'.udp with udp := udp_after_preference s.stack.turn set.udp.udp uIdle } }
    let control' := { control with
      networkPending := nextInner
      transportPending := .Upper offset offer.requested total }
    iface.egress.InterfaceOf.tcp_step false driver tcpMem udpMem s ts dev set =
      ok (.Full, s', back none, set') ∧
    ifacePrepare tcpMem.fictionet_layer_tcpmemoryMemoryInst udpMem.fictionet_layer_udpmemoryMemoryInst R MB
      joined s.stack.last_now =
      ok (some ⟨frameLen, (), 0#usize⟩, joinedView s' setJoined control') ∧
    Related s' setJoined control' (joinedView s' setJoined control') := by
  dsimp only []
  have prep := prepare_tcp_eth_ready_eq tcpMem.fictionet_layer_tcpmemoryMemoryInst
    udpMem.fictionet_layer_udpmemoryMemoryInst s.stack set.tcp.host nextTcp
    set.udp.udp uIdle control.holder control.networkPending nextInner control.transportPending
    offer header link mac offset total tcpReady udpIdle quiet carried ipReady linkReady
    minFits ipLeast headerLength totalLength
  refine ⟨?_, ?_, rfl⟩
  · unfold iface.egress.InterfaceOf.tcp_step
    simp only [Bool.false_eq_true, ↓reduceIte, prep.1, bind_ok, uncurry_apply_pair]
    let sMid := { s with stack := { s.stack with link, turn := .First } }
    let setMid := { set with tcp := { set.tcp with host := nextTcp } }
    have deny := (send_tcp_eth_denied_eq driver tcpMem udpMem sMid setMid control (joinedView sMid setMid control)
      ⟨offset, total, if total < MIN_FRAME then MIN_FRAME else total, mac, offer.requested, header.requested⟩
      ts dev back rfl denied).1
    dsimp only [sMid, setMid] at deny
    simp only [deny, bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
  · rw [related, joinedView]
    exact prep.2

/-- Bare-IP `tcp_step` sending a segment matches `ifacePrepare` followed by `ifaceEmit`,
writing exact bytes to the device and clearing `transportPending`. -/
theorem tcp_step_sent_ip_eq
    (s : iface.InterfaceOf R MB)
    (set : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses)
    (control : Control)
    (joined : Joined R MB TM UM B Runs Rows Owed Meta Payload UdpRows Addresses)
    (ts : time.Instant) (dev dev' : D) (back : Option (Slice U8) → D)
    (midTcp nextTcp : fictionet_layer_tcp.Tcp TM B Runs Rows Owed)
    (uIdle : fictionet_layer_udp.Udp UM Meta Payload UdpRows Addresses)
    (nextInner : layer.Pending (Frame U32))
    (offer : layer.Header (IpSend U32 Unit)) (header : layer.Header (Frame U32)) (total : Usize)
    (buf payload body packet wire : Slice U8)
    (putPayload putPacket : Slice U8 → Slice U8) (ip : _)
    (related : Related s set control joined)
    (tcpReady : (tcpLayer tcpMem.fictionet_layer_tcpmemoryMemoryInst).prepare
      set.tcp.host s.stack.last_now = ok (some offer, midTcp))
    (udpIdle : s.stack.turn = .Second →
      (udpLayer udpMem.fictionet_layer_udpmemoryMemoryInst).prepare
        set.udp.udp s.stack.last_now = ok (none, uIdle))
    (quiet : (networkTakes R MB).LayerInst.prepare
      ⟨s.stack.link, s.stack.ip, control.networkPending⟩ s.stack.last_now =
      ok (none, ⟨s.stack.link, s.stack.ip, nextInner⟩))
    (medium : s.stack.link.medium = .Ip)
    (carried : Link.supports_family linkMem s.stack.link offer.requested.destination = ok true)
    (ipReady : (ipLayer R MB).header s.stack.ip offer.requested = ok (.Now header, s.stack.ip))
    (enabled : ¬ LinkEffect.v6DisabledHop s.stack.link header.requested.next_hop)
    (fits : ¬ header.requested.bytes > LinkEffect.sendMtu s.stack.link header.requested.next_hop)
    (size : header.len + offer.len = ok total) (noPad : ¬ total < header.least)
    (head : header.len ≤ total) (grant : total = buf.len)
    (granted : iface.egress.lent driver dev ts total = ok (some buf, back))
    (part : core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice U8) buf
      { start := header.len, «end» := total } = ok (payload, putPayload))
    (emitted : fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.emit
      tcpMem.fictionet_layer_tcpmemoryMemoryInst midTcp s.stack.last_now payload = ok (nextTcp, body))
    (prefixPacket : core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice U8)
      (putPayload body) { «end» := total } = ok (packet, putPacket))
    (wrapped : (ipLayer R MB).wrap s.stack.ip s.stack.last_now offer.requested packet = ok (ip, wire))
    (networkWrap : (networkTakes R MB).LayerInst.wrap
      ⟨s.stack.link, s.stack.ip, nextInner⟩ s.stack.last_now offer.requested packet =
      ok (⟨s.stack.link, ip, nextInner⟩, wire))
    (sentDev : driver.send (back (some (putPacket wire))) = ok dev') :
    let stack' := { s.stack with ip := ip, turn := .Second }
    let s' := { s with stack := stack' }
    let set' := { set with tcp := { set.tcp with host := nextTcp } }
    let setJoined := { set' with
      udp := { set'.udp with udp := udp_after_preference s.stack.turn set.udp.udp uIdle } }
    let control' := { control with networkPending := nextInner, transportPending := .Nothing }
    iface.egress.InterfaceOf.tcp_step true driver tcpMem udpMem s ts dev set =
      ok (.Sent, s', dev', set') ∧
    (do
      let (_, mid) ← ifacePrepare tcpMem.fictionet_layer_tcpmemoryMemoryInst
        udpMem.fictionet_layer_udpmemoryMemoryInst R MB joined s.stack.last_now
      ifaceEmit tcpMem.fictionet_layer_tcpmemoryMemoryInst
        udpMem.fictionet_layer_udpmemoryMemoryInst R MB mid s.stack.last_now buf) =
      ok (joinedView s' setJoined control', putPacket wire) ∧
    Related s' setJoined control' (joinedView s' setJoined control') := by
  dsimp only []
  have prep := prepare_tcp_ip_ready_eq tcpMem.fictionet_layer_tcpmemoryMemoryInst
    udpMem.fictionet_layer_udpmemoryMemoryInst s.stack set.tcp.host midTcp
    set.udp.udp uIdle control.holder control.networkPending nextInner control.transportPending
    offer header total tcpReady udpIdle quiet medium carried ipReady enabled fits size noPad
  let midStack := { s.stack with turn := .First }
  let midS := { s with stack := midStack }
  let midSet := { set with tcp := { set.tcp with host := midTcp } }
  let midSetJoined := { midSet with
    udp := { midSet.udp with udp := udp_after_preference s.stack.turn set.udp.udp uIdle } }
  let midControl := { control with
    networkPending := nextInner
    transportPending := .Upper header.len offer.requested total }
  have sentFast := send_tcp_ip_granted_eq driver tcpMem udpMem midS midSet midControl
    (joinedView midS midSet midControl) ⟨header.len, total, offer.requested⟩ ts dev dev'
    buf payload body packet wire back putPayload putPacket nextTcp ip rfl rfl rfl
    head grant granted part emitted prefixPacket wrapped networkWrap sentDev
  have sentJoined := send_tcp_ip_granted_eq driver tcpMem udpMem midS midSetJoined midControl
    (joinedView midS midSetJoined midControl) ⟨header.len, total, offer.requested⟩ ts dev dev'
    buf payload body packet wire back putPayload putPacket nextTcp ip rfl rfl rfl
    head grant granted part emitted prefixPacket wrapped networkWrap sentDev
  refine ⟨?_, ?_, rfl⟩
  · unfold iface.egress.InterfaceOf.tcp_step
    simp only [↓reduceIte, prep.1, bind_ok, uncurry_apply_pair]
    dsimp only [midS, midStack, midSet] at sentFast
    simp only [sentFast.1, bind_ok, uncurry_apply_pair, ↓reduceIte]
  · rw [related, joinedView, prep.2, bind_ok]
    exact sentJoined.2.1

/-- Ethernet `tcp_step` sending a segment matches `ifacePrepare` followed by `ifaceEmit`,
including padding and IPv6 `link_due` sync, and clears `transportPending`. -/
theorem tcp_step_sent_eth_eq
    (s : iface.InterfaceOf R MB)
    (set : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses)
    (control : Control)
    (joined : Joined R MB TM UM B Runs Rows Owed Meta Payload UdpRows Addresses)
    (ts : time.Instant) (dev dev' : D) (back : Option (Slice U8) → D)
    (midTcp nextTcp : fictionet_layer_tcp.Tcp TM B Runs Rows Owed)
    (uIdle : fictionet_layer_udp.Udp UM Meta Payload UdpRows Addresses)
    (nextInner : layer.Pending (Frame U32))
    (offer : layer.Header (IpSend U32 Unit)) (header : layer.Header (Frame U32))
    (midLink link ip : _) (mac : Std.Array U8 6#usize) (offset total : Usize)
    (buf payload tcpBytes ipPacket ipWire packet frame output : Slice U8)
    (putTcp putIp putFrame : Slice U8 → Slice U8)
    (related : Related s set control joined)
    (tcpReady : (tcpLayer tcpMem.fictionet_layer_tcpmemoryMemoryInst).prepare
      set.tcp.host s.stack.last_now = ok (some offer, midTcp))
    (udpIdle : s.stack.turn = .Second →
      (udpLayer udpMem.fictionet_layer_udpmemoryMemoryInst).prepare
        set.udp.udp s.stack.last_now = ok (none, uIdle))
    (quiet : (networkTakes R MB).LayerInst.prepare
      ⟨s.stack.link, s.stack.ip, control.networkPending⟩ s.stack.last_now =
      ok (none, ⟨s.stack.link, s.stack.ip, nextInner⟩))
    (carried : Link.supports_family linkMem s.stack.link offer.requested.destination = ok true)
    (ipReady : (ipLayer R MB).header s.stack.ip offer.requested = ok (.Now header, s.stack.ip))
    (linkReady : Link.prepare_header linkMem s.stack.link header.requested =
      ok (.Now ⟨HEADER, mac, MIN_FRAME⟩, midLink))
    (minFits : ¬ MIN_FRAME < HEADER) (ipLeast : HEADER + header.least = ok HEADER)
    (headerLength : HEADER + header.len = ok offset) (totalLength : offset + offer.len = ok total)
    (medium : midLink.medium = .Ethernet)
    (roomLink : HEADER ≤ offset) (roomIp : offset ≤ total)
    (grant : (if total < MIN_FRAME then MIN_FRAME else total) = buf.len)
    (granted : iface.egress.lent driver dev ts (if total < MIN_FRAME then MIN_FRAME else total) =
      ok (some buf, back))
    (payloadPart : core.slice.index.Slice.index_mut
      (core.slice.index.SliceIndexRangeUsizeSlice U8) buf { start := offset, «end» := total } =
      ok (payload, putTcp))
    (emitted : fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.emit
      tcpMem.fictionet_layer_tcpmemoryMemoryInst midTcp s.stack.last_now payload = ok (nextTcp, tcpBytes))
    (ipPart : core.slice.index.Slice.index_mut
      (core.slice.index.SliceIndexRangeUsizeSlice U8) (putTcp tcpBytes)
      { start := HEADER, «end» := total } = ok (ipPacket, putIp))
    (linkHeader : linkTakes.LayerInst.header midLink header.requested =
      ok (.Now ⟨HEADER, (), MIN_FRAME⟩, midLink))
    (chosen : Link.destination_for_send linkMem midLink header.requested.next_hop =
      ok (some mac, midLink))
    (ipWrap : (ipLayer R MB).wrap s.stack.ip s.stack.last_now offer.requested ipPacket = ok (ip, ipWire))
    (ipWireLen : ipWire.length = ipPacket.length)
    (packetPrefix : core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice U8)
      (putIp ipWire) { «end» := total } = ok (packet, putFrame))
    (linkWrap : Link.wrap_resolved linkMem midLink s.stack.last_now header.requested mac packet =
      ok (link, frame))
    (frameLen : frame.length = total.val)
    (pad : (if total < (if total < MIN_FRAME then MIN_FRAME else total) then do
        let (tail, backPad) ← core.slice.index.Slice.index_mut
          (core.slice.index.SliceIndexRangeFromUsizeSlice U8) (putFrame frame) { start := total }
        let zeros ← core.slice.Slice.fill core.clone.CloneU8 tail 0#u8
        ok (backPad zeros)
      else ok (putFrame frame)) = ok output)
    (sentDev : driver.send (back (some output)) = ok dev') :
    let linkDue :=
      match header.requested.next_hop with
      | .V4 _ => s.stack.link_due
      | .V6 _ => if link.due < link.arp_due then link.due else link.arp_due
    let stack' := { s.stack with link, ip, link_due := linkDue, turn := .Second }
    let s' := { s with stack := stack' }
    let set' := { set with tcp := { set.tcp with host := nextTcp } }
    let setJoined := { set' with
      udp := { set'.udp with udp := udp_after_preference s.stack.turn set.udp.udp uIdle } }
    let control' := { control with networkPending := nextInner, transportPending := .Nothing }
    iface.egress.InterfaceOf.tcp_step false driver tcpMem udpMem s ts dev set =
      ok (.Sent, s', dev', set') ∧
    (do
      let (_, mid) ← ifacePrepare tcpMem.fictionet_layer_tcpmemoryMemoryInst
        udpMem.fictionet_layer_udpmemoryMemoryInst R MB joined s.stack.last_now
      ifaceEmit tcpMem.fictionet_layer_tcpmemoryMemoryInst
        udpMem.fictionet_layer_udpmemoryMemoryInst R MB mid s.stack.last_now buf) =
      ok (joinedView s' setJoined control', output) ∧
    Related s' setJoined control' (joinedView s' setJoined control') := by
  dsimp only []
  have prep := prepare_tcp_eth_ready_eq tcpMem.fictionet_layer_tcpmemoryMemoryInst
    udpMem.fictionet_layer_udpmemoryMemoryInst s.stack set.tcp.host midTcp
    set.udp.udp uIdle control.holder control.networkPending nextInner control.transportPending
    offer header midLink mac offset total tcpReady udpIdle quiet carried ipReady linkReady
    minFits ipLeast headerLength totalLength
  have frameFits : total ≤ (if total < MIN_FRAME then MIN_FRAME else total) := by
    by_cases h : total < MIN_FRAME
    · simp only [h, ↓reduceIte]; exact le_of_lt h
    · simp only [h, ↓reduceIte]; exact le_refl _
  let plan : tx.EthPlan :=
    ⟨offset, total, if total < MIN_FRAME then MIN_FRAME else total, mac, offer.requested, header.requested⟩
  let midStack := { s.stack with link := midLink, turn := .First }
  let midS := { s with stack := midStack }
  let midSet := { set with tcp := { set.tcp with host := midTcp } }
  let midSetJoined := { midSet with
    udp := { midSet.udp with udp := udp_after_preference s.stack.turn set.udp.udp uIdle } }
  let midControl := { control with
    networkPending := nextInner
    transportPending := .Upper offset offer.requested total }
  have sentFast := send_tcp_eth_granted_eq driver tcpMem udpMem midS midSet midControl
    (joinedView midS midSet midControl) plan header.len header.least ts dev dev'
    buf payload tcpBytes ipPacket ipWire packet frame output back putTcp putIp putFrame nextTcp ip link
    rfl rfl medium rfl roomLink roomIp frameFits grant granted payloadPart emitted ipPart ipReady
    linkHeader chosen ipWrap ipWireLen packetPrefix linkWrap frameLen pad sentDev
  have sentJoined := send_tcp_eth_granted_eq driver tcpMem udpMem midS midSetJoined midControl
    (joinedView midS midSetJoined midControl) plan header.len header.least ts dev dev'
    buf payload tcpBytes ipPacket ipWire packet frame output back putTcp putIp putFrame nextTcp ip link
    rfl rfl medium rfl roomLink roomIp frameFits grant granted payloadPart emitted ipPart ipReady
    linkHeader chosen ipWrap ipWireLen packetPrefix linkWrap frameLen pad sentDev
  refine ⟨?_, ?_, rfl⟩
  · unfold iface.egress.InterfaceOf.tcp_step
    simp only [Bool.false_eq_true, ↓reduceIte, prep.1, bind_ok, uncurry_apply_pair]
    dsimp only [plan, midS, midStack, midSet] at sentFast
    simp only [sentFast.1, bind_ok, uncurry_apply_pair, ↓reduceIte]
  · rw [related, joinedView, prep.2, bind_ok]
    exact sentJoined.2.1

/-- `TcpSockets.egress_done` never mutates `tcp.host`; it is a pure facade-only
stutter under `Related.frame`. -/
theorem egress_done_frame
    (s : iface.InterfaceOf R MB)
    (set : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses)
    (control : Control)
    (joined : Joined R MB TM UM B Runs Rows Owed Meta Payload UdpRows Addresses)
    (sent : Bool) (ts : sockets.tcp.TcpSockets TM TE B Runs Rows Owed)
    (related : Related s set control joined)
    (done : sockets.tcp.TcpSockets.egress_done tcpMem set.tcp sent = ok ts) :
    ts.host = set.tcp.host ∧
    ts.input = false ∧
    ts.touched = true ∧
    Related s { set with tcp := ts } control joined := by
  unfold sockets.tcp.TcpSockets.egress_done at done
  split at done
  · obtain rfl := Library.ok_inj done
    exact ⟨rfl, rfl, rfl, Related.frame related id rfl⟩
  · obtain ⟨due, _, eq⟩ := Library.bind_ok_inv done
    obtain rfl := Library.ok_inj eq
    exact ⟨rfl, rfl, rfl, Related.frame related id rfl⟩

end Steps


section TurnLoop

variable {D : Type} {R MB : Usize}
variable {TM UM TE UE B Runs Rows Owed Meta Payload UdpRows Addresses : Type}

/-- Finite run of `InterfaceOf.tcp_turn_loop`, recording each `tcp_step`,
`single_row_idle_wake` fast exit, `udp_may` peer yield, and `sent` flag. -/
inductive TcpTurnRun (IS_IP : Bool) (driver : device.Device D)
    (tcpMem : sockets.TcpMemory TM TE B Runs Rows Owed)
    (udpMem : sockets.UdpMemory UM UE Meta Payload UdpRows Addresses)
    (ts : time.Instant) (udpMay : Bool) :
    iface.InterfaceOf R MB → D →
    sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses → Bool →
    iface.InterfaceOf R MB → D →
    sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses → Bool →
    iface.Went → Prop
  | stop {s s' : iface.InterfaceOf R MB} {dev dev' : D}
      {set set' : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses}
      {sent : Bool} {went : iface.Went}
      (notSent : went ≠ .Sent)
      (step : iface.egress.InterfaceOf.tcp_step IS_IP driver tcpMem udpMem s ts dev set =
        ok (went, s', dev', set')) :
      TcpTurnRun IS_IP driver tcpMem udpMem ts udpMay s dev set sent s' dev' set' sent went
  | sentIdle {s s' : iface.InterfaceOf R MB} {dev dev' : D}
      {set set' : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses}
      {sent : Bool} {wake : U64}
      (step : iface.egress.InterfaceOf.tcp_step IS_IP driver tcpMem udpMem s ts dev set =
        ok (.Sent, s', dev', set'))
      (idle : fictionet_layer_tcp.Tcp.single_row_idle_wake
        tcpMem.fictionet_layer_tcpmemoryMemoryInst set'.tcp.host = ok wake)
      (nz : wake ≠ 0#u64) (future : wake > set'.tcp.now) :
      TcpTurnRun IS_IP driver tcpMem udpMem ts udpMay s dev set sent s' dev'
        { set' with tcp := { set'.tcp with due_at := wake } } true .Nothing
  | sentYieldWake {s s' : iface.InterfaceOf R MB} {dev dev' : D}
      {set set' : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses}
      {sent : Bool} {wake : U64}
      (step : iface.egress.InterfaceOf.tcp_step IS_IP driver tcpMem udpMem s ts dev set =
        ok (.Sent, s', dev', set'))
      (idle : fictionet_layer_tcp.Tcp.single_row_idle_wake
        tcpMem.fictionet_layer_tcpmemoryMemoryInst set'.tcp.host = ok wake)
      (nz : wake ≠ 0#u64) (due : ¬ wake > set'.tcp.now) (yield : udpMay = true) :
      TcpTurnRun IS_IP driver tcpMem udpMem ts udpMay s dev set sent s' dev'
        { set' with tcp := { set'.tcp with due_at := wake } } true .Sent
  | sentMoreWake {s mid s' : iface.InterfaceOf R MB} {dev midDev dev' : D}
      {set midSet set' : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses}
      {sent finalSent : Bool} {wake : U64} {went : iface.Went}
      (step : iface.egress.InterfaceOf.tcp_step IS_IP driver tcpMem udpMem s ts dev set =
        ok (.Sent, mid, midDev, midSet))
      (idle : fictionet_layer_tcp.Tcp.single_row_idle_wake
        tcpMem.fictionet_layer_tcpmemoryMemoryInst midSet.tcp.host = ok wake)
      (nz : wake ≠ 0#u64) (due : ¬ wake > midSet.tcp.now) (noYield : udpMay = false)
      (rest : TcpTurnRun IS_IP driver tcpMem udpMem ts udpMay mid midDev
        { midSet with tcp := { midSet.tcp with due_at := wake } } true
        s' dev' set' finalSent went) :
      TcpTurnRun IS_IP driver tcpMem udpMem ts udpMay s dev set sent s' dev' set' finalSent went
  | sentYield {s s' : iface.InterfaceOf R MB} {dev dev' : D}
      {set set' : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses}
      {sent : Bool}
      (step : iface.egress.InterfaceOf.tcp_step IS_IP driver tcpMem udpMem s ts dev set =
        ok (.Sent, s', dev', set'))
      (idle : fictionet_layer_tcp.Tcp.single_row_idle_wake
        tcpMem.fictionet_layer_tcpmemoryMemoryInst set'.tcp.host = ok 0#u64)
      (yield : udpMay = true) :
      TcpTurnRun IS_IP driver tcpMem udpMem ts udpMay s dev set sent s' dev' set' true .Sent
  | sentMore {s mid s' : iface.InterfaceOf R MB} {dev midDev dev' : D}
      {set midSet set' : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses}
      {sent finalSent : Bool} {went : iface.Went}
      (step : iface.egress.InterfaceOf.tcp_step IS_IP driver tcpMem udpMem s ts dev set =
        ok (.Sent, mid, midDev, midSet))
      (idle : fictionet_layer_tcp.Tcp.single_row_idle_wake
        tcpMem.fictionet_layer_tcpmemoryMemoryInst midSet.tcp.host = ok 0#u64)
      (noYield : udpMay = false)
      (rest : TcpTurnRun IS_IP driver tcpMem udpMem ts udpMay mid midDev midSet true
        s' dev' set' finalSent went) :
      TcpTurnRun IS_IP driver tcpMem udpMem ts udpMay s dev set sent s' dev' set' finalSent went

/-- Every finite `TcpTurnRun` executes `tcp_turn_loop` to the exact same result. -/
theorem tcp_turn_loop_of_run {IS_IP : Bool} {driver : device.Device D}
    {tcpMem : sockets.TcpMemory TM TE B Runs Rows Owed}
    {udpMem : sockets.UdpMemory UM UE Meta Payload UdpRows Addresses}
    {ts : time.Instant} {udpMay : Bool}
    {s s' : iface.InterfaceOf R MB} {dev dev' : D}
    {set set' : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses}
    {sent finalSent : Bool} {went : iface.Went}
    (run : TcpTurnRun IS_IP driver tcpMem udpMem ts udpMay s dev set sent s' dev' set' finalSent went) :
    iface.egress.InterfaceOf.tcp_turn_loop IS_IP driver tcpMem udpMem set s ts dev udpMay sent =
      ok (s', dev', set', finalSent, went) := by
  induction run with
  | stop notSent step =>
    rw [iface.egress.InterfaceOf.tcp_turn_loop.eq_def]
    cases ‹iface.Went› with
    | Sent => exact (notSent rfl).elim
    | Retry | Nothing | Full => simp only [step, bind_ok, uncurry_apply_pair]
  | sentIdle step idle nz future =>
    rw [iface.egress.InterfaceOf.tcp_turn_loop.eq_def]
    have hNe : (‹U64› != 0#u64) = true := bne_iff_ne.mpr nz
    simp only [step, idle, hNe, future, bind_ok, uncurry_apply_pair, ↓reduceIte]
  | sentYieldWake step idle nz due yield =>
    rw [iface.egress.InterfaceOf.tcp_turn_loop.eq_def]
    have hNe : (‹U64› != 0#u64) = true := bne_iff_ne.mpr nz
    simp only [step, idle, hNe, due, yield, bind_ok, uncurry_apply_pair, ↓reduceIte]
  | sentMoreWake step idle nz due noYield _ ih =>
    subst noYield
    rw [iface.egress.InterfaceOf.tcp_turn_loop.eq_def]
    have hNe : (‹U64› != 0#u64) = true := bne_iff_ne.mpr nz
    simp only [step, idle, hNe, due, bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
    exact ih
  | sentYield step idle yield =>
    rw [iface.egress.InterfaceOf.tcp_turn_loop.eq_def]
    simp only [step, idle, bne_self_eq_false, yield, bind_ok, uncurry_apply_pair,
      Bool.false_eq_true, ↓reduceIte]
  | sentMore step idle noYield _ ih =>
    subst noYield
    rw [iface.egress.InterfaceOf.tcp_turn_loop.eq_def]
    simp only [step, idle, bne_self_eq_false, bind_ok, uncurry_apply_pair,
      Bool.false_eq_true, ↓reduceIte]
    exact ih

/-- Every returned `tcp_turn_loop` follows a finite `TcpTurnRun`. -/
theorem tcp_turn_loop_to_run (IS_IP : Bool) (driver : device.Device D)
    (tcpMem : sockets.TcpMemory TM TE B Runs Rows Owed)
    (udpMem : sockets.UdpMemory UM UE Meta Payload UdpRows Addresses)
    (ts : time.Instant) (udpMay : Bool) :
    ∀ (set : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses)
      (s : iface.InterfaceOf R MB) (dev : D) (sent : Bool) out,
      iface.egress.InterfaceOf.tcp_turn_loop IS_IP driver tcpMem udpMem set s ts dev udpMay sent = ok out →
      TcpTurnRun IS_IP driver tcpMem udpMem ts udpMay s dev set sent
        out.1 out.2.1 out.2.2.1 out.2.2.2.1 out.2.2.2.2 := by
  apply iface.egress.InterfaceOf.tcp_turn_loop.fixpoint_induct (R := R) (MB := MB) IS_IP driver tcpMem udpMem ts udpMay
    (motive := fun loop => ∀ set s dev sent out, loop set s dev sent = ok out →
      TcpTurnRun IS_IP driver tcpMem udpMem ts udpMay s dev set sent
        out.1 out.2.1 out.2.2.1 out.2.2.2.1 out.2.2.2.2)
  · exact Loop.answers_admissible4 _
  · intro loop ih set s dev sent out returned
    obtain ⟨⟨w, s1, dev1, set1⟩, step, rest⟩ := Library.bind_ok_inv returned
    simp only [uncurry_apply_pair] at rest
    cases w with
    | Retry =>
      obtain rfl := Library.ok_inj rest
      exact .stop (by intro h; cases h) step
    | Nothing =>
      obtain rfl := Library.ok_inj rest
      exact .stop (by intro h; cases h) step
    | Full =>
      obtain rfl := Library.ok_inj rest
      exact .stop (by intro h; cases h) step
    | Sent =>
      obtain ⟨wake, idle, rest⟩ := Library.bind_ok_inv rest
      by_cases nz : wake ≠ 0#u64
      · have hNe : (wake != 0#u64) = true := bne_iff_ne.mpr nz
        simp only [hNe, ↓reduceIte] at rest
        by_cases future : wake > set1.tcp.now
        · simp only [future, ↓reduceIte] at rest
          obtain rfl := Library.ok_inj rest
          exact .sentIdle step idle nz future
        · simp only [future, ↓reduceIte] at rest
          cases udpMay with
          | true =>
            simp only [↓reduceIte] at rest
            obtain rfl := Library.ok_inj rest
            exact .sentYieldWake step idle nz future rfl
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at rest
            exact .sentMoreWake step idle nz future rfl (ih _ s1 dev1 true out rest)
      · have hZero : wake = 0#u64 := Classical.not_not.mp nz
        subst hZero
        simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at rest
        cases udpMay with
        | true =>
          simp only [↓reduceIte] at rest
          obtain rfl := Library.ok_inj rest
          exact .sentYield step idle rfl
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at rest
          exact .sentMore step idle rfl (ih set1 s1 dev1 true out rest)

/-- Whether a `Went` outcome reports activity (anything other than `Nothing`). -/
def wentActive : iface.Went → Bool
  | .Nothing => false
  | .Sent | .Retry | .Full => true

/-- Running `tcp_turn` from a finite `TcpTurnRun` and `egress_done` produces
the exact updated `changed || finalSent` bit and `TcpSockets` writeback. -/
theorem tcp_turn_of_run {IS_IP : Bool} {driver : device.Device D}
    {tcpMem : sockets.TcpMemory TM TE B Runs Rows Owed}
    {udpMem : sockets.UdpMemory UM UE Meta Payload UdpRows Addresses}
    {ts : time.Instant} {udpMay changed finalSent : Bool}
    {s s' : iface.InterfaceOf R MB} {dev dev' : D}
    {set set' : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses}
    {went : iface.Went} {tcpDone : sockets.tcp.TcpSockets TM TE B Runs Rows Owed}
    (run : TcpTurnRun IS_IP driver tcpMem udpMem ts udpMay s dev set false s' dev' set' finalSent went)
    (done : sockets.tcp.TcpSockets.egress_done tcpMem set'.tcp
      (finalSent || wentActive went) = ok tcpDone) :
    iface.egress.InterfaceOf.tcp_turn IS_IP driver tcpMem udpMem s ts dev set udpMay changed =
      ok (went, s', dev', { set' with tcp := tcpDone }, changed || finalSent) := by
  unfold iface.egress.InterfaceOf.tcp_turn
  rw [tcp_turn_loop_of_run run, bind_ok]
  simp only [uncurry_apply_pair]
  cases went <;> dsimp only [wentActive] at done <;>
    simp only [Bool.false_eq_true, not_false_eq_true, not_true_eq_false, decide_true, decide_false,
      done, bind_ok]

/-- Every returned `tcp_turn` decomposes into a finite `TcpTurnRun`, an
`egress_done` writeback preserving `tcp.host`, and `changed' = changed || finalSent`. -/
theorem tcp_turn_to_run {IS_IP : Bool} {driver : device.Device D}
    {tcpMem : sockets.TcpMemory TM TE B Runs Rows Owed}
    {udpMem : sockets.UdpMemory UM UE Meta Payload UdpRows Addresses}
    {ts : time.Instant} {udpMay changed changed' : Bool}
    {s s' : iface.InterfaceOf R MB} {dev dev' : D}
    {set setOut : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses}
    {went : iface.Went}
    (returned : iface.egress.InterfaceOf.tcp_turn IS_IP driver tcpMem udpMem s ts dev set udpMay changed =
      ok (went, s', dev', setOut, changed')) :
    ∃ setMid finalSent tcpDone,
      TcpTurnRun IS_IP driver tcpMem udpMem ts udpMay s dev set false s' dev' setMid finalSent went ∧
      sockets.tcp.TcpSockets.egress_done tcpMem setMid.tcp
        (finalSent || wentActive went) = ok tcpDone ∧
      setOut = { setMid with tcp := tcpDone } ∧
      changed' = (changed || finalSent) := by
  unfold iface.egress.InterfaceOf.tcp_turn at returned
  obtain ⟨⟨s1, dev1, set1, finalSent, went1⟩, loop, rest⟩ := Library.bind_ok_inv returned
  simp only [uncurry_apply_pair] at rest
  have run := tcp_turn_loop_to_run IS_IP driver tcpMem udpMem ts udpMay set s dev false _ loop
  cases went1 <;>
    (obtain ⟨tcpDone, done, eq⟩ := Library.bind_ok_inv rest;
     simp only [ok.injEq, Prod.mk.injEq] at eq;
     obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := eq;
     exact ⟨set1, finalSent, tcpDone, run, done, rfl, rfl⟩)

end TurnLoop

#print axioms send_tcp_ip_denied_eq
#print axioms send_tcp_eth_denied_eq
#print axioms send_tcp_ip_granted_eq
#print axioms send_tcp_eth_granted_eq
#print axioms tcp_step_nothing_eq
#print axioms tcp_step_nothing_joined_eq
#print axioms tcp_step_retry_eq
#print axioms tcp_step_full_ip_eq
#print axioms tcp_step_full_eth_eq
#print axioms tcp_step_sent_ip_eq
#print axioms tcp_step_sent_eth_eq
#print axioms egress_done_frame
#print axioms tcp_turn_loop_of_run
#print axioms tcp_turn_loop_to_run
#print axioms tcp_turn_of_run
#print axioms tcp_turn_to_run

end StackGlue.Poll
