import StackProofs.Top.Glue.PollRelation
import StackProofs.Top.Glue.PollUdpFallback
import StackProofs.Top.Glue.UdpEmit
import StackProofs.Top.Glue.UdpEthernetEmit
import StackProofs.Top.Glue.TransportIdle
import CoreProofs.Lemmas.Loop.Admissible
import FictionetStack.Groups.tx_UdpIpStep
import FictionetStack.Groups.tx_Stack_emit_udp_ip
import FictionetStack.Groups.tx_Stack_emit_udp_eth
import FictionetStack.Groups.iface_egress_InterfaceOf_udp_step
import FictionetStack.Groups.iface_egress_InterfaceOf_udp_turn_loop
import FictionetStack.Groups.iface_egress_InterfaceOf_send_udp_ip
import FictionetStack.Groups.iface_egress_InterfaceOf_send_udp_eth

/-! # Typed UDP turn steps against the four-layer join

Matches `send_udp_ip`, `send_udp_eth`, `udp_step`, and finite `udp_turn` runs
to `ifacePrepare` and `ifaceEmit` across both pair turns through
`PollRelation.Related` and `Related.frame`. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_link
open fictionet_interface_datagrams (IpSend)
open fictionet_interface_packets (Frame)

set_option autoImplicit false

namespace StackGlue.Poll

open StackDriven.Prepare (ifacePrepare ifaceEmit networkTakes ipLayer linkTakes)
open StackEffect.Tx (linkMem)
open StackGlue (tcpLayer udpLayer tcp_after_preference prepare_udp_ip_ready_any_eq
  prepare_udp_eth_ready_any_eq emit_udp_ip_eq emit_udp_eth_eq prepare_idle_transports_eq)


section Steps

variable {D : Type} {R MB : Usize}
variable {TM UM TE UE B Runs Rows Owed Meta Payload UdpRows Addresses : Type}
variable (driver : device.Device D)
variable (tcpMem : sockets.TcpMemory TM TE B Runs Rows Owed)
variable (udpMem : sockets.UdpMemory UM UE Meta Payload UdpRows Addresses)

/-- Bare-IP `send_udp_ip` returns `false` on TX denial without emitting or sending,
preserving the post-prepare joined relation. -/
theorem send_udp_ip_denied_eq
    (s : iface.InterfaceOf R MB)
    (set : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses)
    (control : Control)
    (joined : Joined R MB TM UM B Runs Rows Owed Meta Payload UdpRows Addresses)
    (plan : tx.IpPlan) (ts : time.Instant) (dev : D)
    (back : Option (Slice U8) → D)
    (related : Related s set control joined)
    (denied : iface.egress.lent driver dev ts plan.total = ok (none, back)) :
    iface.egress.InterfaceOf.send_udp_ip driver tcpMem udpMem s.stack set plan ts dev =
      ok (false, s.stack, set, back none) ∧
    Related s set control joined := by
  refine ⟨?_, related⟩
  unfold iface.egress.InterfaceOf.send_udp_ip
  simp only [denied, bind_ok, uncurry_apply_pair]

/-- Ethernet `send_udp_eth` returns `false` on TX denial without emitting or sending,
preserving the post-prepare joined relation. -/
theorem send_udp_eth_denied_eq
    (s : iface.InterfaceOf R MB)
    (set : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses)
    (control : Control)
    (joined : Joined R MB TM UM B Runs Rows Owed Meta Payload UdpRows Addresses)
    (plan : tx.EthPlan) (ts : time.Instant) (dev : D)
    (back : Option (Slice U8) → D)
    (related : Related s set control joined)
    (denied : iface.egress.lent driver dev ts plan.frame_len = ok (none, back)) :
    iface.egress.InterfaceOf.send_udp_eth driver tcpMem udpMem s.stack set plan ts dev =
      ok (false, s.stack, set, back none) ∧
    Related s set control joined := by
  refine ⟨?_, related⟩
  unfold iface.egress.InterfaceOf.send_udp_eth
  simp only [denied, bind_ok, uncurry_apply_pair]

/-- Bare-IP `send_udp_ip` on a granted exact-length buffer matches `ifaceEmit`,
writes the exact frame through `lent`'s writeback and `device.send`, and clears
`transportPending`. -/
theorem send_udp_ip_granted_eq
    (s : iface.InterfaceOf R MB)
    (set : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses)
    (control : Control)
    (joined : Joined R MB TM UM B Runs Rows Owed Meta Payload UdpRows Addresses)
    (plan : tx.IpPlan) (ts : time.Instant) (dev dev' : D)
    (buf payload body packet wire : Slice U8)
    (back : Option (Slice U8) → D) (putPayload putPacket : Slice U8 → Slice U8)
    (nextUdp : fictionet_layer_udp.Udp UM Meta Payload UdpRows Addresses) (ip : _)
    (related : Related s set control joined)
    (pending : control.transportPending = .Upper plan.hdr_len plan.request plan.total)
    (udpTurn : s.stack.turn = .Second)
    (head : plan.hdr_len ≤ plan.total) (room : plan.total ≤ buf.len)
    (granted : iface.egress.lent driver dev ts plan.total = ok (some buf, back))
    (part : core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice U8) buf
      { start := plan.hdr_len, «end» := plan.total } = ok (payload, putPayload))
    (emitted : fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.emit
      udpMem.fictionet_layer_udpmemoryMemoryInst set.udp.udp s.stack.last_now payload =
      ok (nextUdp, body))
    (prefixPacket : core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice U8)
      (putPayload body) { «end» := plan.total } = ok (packet, putPacket))
    (wrapped : (ipLayer R MB).wrap s.stack.ip s.stack.last_now plan.request packet = ok (ip, wire))
    (networkWrap : (networkTakes R MB).LayerInst.wrap
      ⟨s.stack.link, s.stack.ip, control.networkPending⟩ s.stack.last_now plan.request packet =
      ok (⟨s.stack.link, ip, control.networkPending⟩, wire))
    (exactGrant : plan.total = (putPacket wire).len)
    (sentDev : driver.send (back (some (putPacket wire))) = ok dev') :
    let stack' := { s.stack with ip := ip, turn := .First }
    let set' := { set with udp := { set.udp with udp := nextUdp } }
    let control' := { control with transportPending := .Nothing }
    iface.egress.InterfaceOf.send_udp_ip driver tcpMem udpMem s.stack set plan ts dev =
      ok (true, stack', set', dev') ∧
    ifaceEmit tcpMem.fictionet_layer_tcpmemoryMemoryInst udpMem.fictionet_layer_udpmemoryMemoryInst R MB
      joined s.stack.last_now buf =
      ok (joinedView { s with stack := stack' } set' control', putPacket wire) ∧
    Related { s with stack := stack' } set' control'
      (joinedView { s with stack := stack' } set' control') := by
  dsimp only []
  have eqEmit := emit_udp_ip_eq tcpMem.fictionet_layer_tcpmemoryMemoryInst
    udpMem.fictionet_layer_udpmemoryMemoryInst s.stack set.tcp.host set.udp.udp nextUdp
    control.holder control.networkPending plan buf payload body packet putPayload putPacket ip
    udpTurn head room part emitted prefixPacket wire wrapped networkWrap exactGrant
  refine ⟨?_, ?_, rfl⟩
  · unfold iface.egress.InterfaceOf.send_udp_ip
    simp only [granted, eqEmit.1, sentDev, bind_ok, uncurry_apply_pair]
  · rw [related, joinedView, pending]
    exact eqEmit.2

/-- Ethernet `send_udp_eth` on a granted exact-length buffer matches `ifaceEmit`,
including padding and IPv6 `link_due` sync, and clears `transportPending`. -/
theorem send_udp_eth_granted_eq
    (s : iface.InterfaceOf R MB)
    (set : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses)
    (control : Control)
    (joined : Joined R MB TM UM B Runs Rows Owed Meta Payload UdpRows Addresses)
    (plan : tx.EthPlan) (headerLen least : Usize) (ts : time.Instant) (dev dev' : D)
    (buf payload udpBytes ipPacket ipWire packet frame output : Slice U8)
    (back : Option (Slice U8) → D) (putUdp putIp putFrame : Slice U8 → Slice U8)
    (nextUdp : fictionet_layer_udp.Udp UM Meta Payload UdpRows Addresses) (ip link : _)
    (related : Related s set control joined)
    (pending : control.transportPending = .Upper plan.hdr_len plan.ip_request plan.total)
    (medium : s.stack.link.medium = .Ethernet)
    (turn : s.stack.turn = .Second)
    (roomLink : HEADER ≤ plan.hdr_len) (roomIp : plan.hdr_len ≤ plan.total)
    (frameFits : plan.total ≤ plan.frame_len) (grant : plan.frame_len = buf.len)
    (granted : iface.egress.lent driver dev ts plan.frame_len = ok (some buf, back))
    (payloadPart : core.slice.index.Slice.index_mut
      (core.slice.index.SliceIndexRangeUsizeSlice U8) buf { start := plan.hdr_len, «end» := plan.total } =
      ok (payload, putUdp))
    (emitted : fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.emit
      udpMem.fictionet_layer_udpmemoryMemoryInst set.udp.udp s.stack.last_now payload =
      ok (nextUdp, udpBytes))
    (ipPart : core.slice.index.Slice.index_mut
      (core.slice.index.SliceIndexRangeUsizeSlice U8) (putUdp udpBytes)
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
    let stack' := { s.stack with link, ip, link_due := linkDue, turn := .First }
    let set' := { set with udp := { set.udp with udp := nextUdp } }
    let control' := { control with transportPending := .Nothing }
    iface.egress.InterfaceOf.send_udp_eth driver tcpMem udpMem s.stack set plan ts dev =
      ok (true, stack', set', dev') ∧
    ifaceEmit tcpMem.fictionet_layer_tcpmemoryMemoryInst udpMem.fictionet_layer_udpmemoryMemoryInst R MB
      joined s.stack.last_now buf =
      ok (joinedView { s with stack := stack' } set' control', output) ∧
    Related { s with stack := stack' } set' control'
      (joinedView { s with stack := stack' } set' control') := by
  dsimp only []
  have eqEmit := emit_udp_eth_eq tcpMem.fictionet_layer_tcpmemoryMemoryInst
    udpMem.fictionet_layer_udpmemoryMemoryInst s.stack set.tcp.host set.udp.udp nextUdp
    control.holder control.networkPending plan headerLen least buf payload udpBytes ipPacket ipWire
    packet frame output putUdp putIp putFrame ip link medium turn roomLink roomIp frameFits grant
    payloadPart emitted ipPart ipHeader linkHeader chosen ipWrap ipWireLen packetPrefix linkWrap
    frameLen pad
  dsimp only [] at eqEmit
  refine ⟨?_, ?_, rfl⟩
  · unfold iface.egress.InterfaceOf.send_udp_eth
    simp only [granted, eqEmit.1, sentDev, bind_ok, uncurry_apply_pair]
    rfl
  · rw [related, joinedView, pending]
    exact eqEmit.2

/-- When `prepare_udp_{ip,eth}` answers `None`, `udp_step` returns `Nothing`
with only the idle UDP writeback. -/
theorem udp_step_nothing_eq (IS_IP : Bool)
    (s : iface.InterfaceOf R MB)
    (set : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses)
    (ts : time.Instant) (dev : D)
    (nextUdp : fictionet_layer_udp.Udp UM Meta Payload UdpRows Addresses)
    (udpIdle : (udpLayer udpMem.fictionet_layer_udpmemoryMemoryInst).prepare
      set.udp.udp s.stack.last_now = ok (none, nextUdp)) :
    iface.egress.InterfaceOf.udp_step IS_IP driver tcpMem udpMem s ts dev set =
      ok (.Nothing, s, dev, { set with udp := { set.udp with udp := nextUdp } }) := by
  change fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
    udpMem.fictionet_layer_udpmemoryMemoryInst set.udp.udp s.stack.last_now = _ at udpIdle
  cases IS_IP <;>
    simp only [iface.egress.InterfaceOf.udp_step, tx.Stack.prepare_udp_ip, tx.Stack.prepare_udp_eth,
      udpIdle, bind_ok, uncurry_apply_pair, ↓reduceIte, Bool.false_eq_true]

/-- When lower, TCP, and UDP prepares are all idle, `udp_step` returns `Nothing`
matching `ifacePrepare = ok (none, ...)` through `Related.frame`. -/
theorem udp_step_nothing_joined_eq (IS_IP : Bool)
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
    let set' := { set with udp := { set.udp with udp := nextUdp } }
    let setBoth := { set' with tcp := { set'.tcp with host := nextTcp } }
    let control' := { control with networkPending := nextInner, transportPending := .Nothing }
    iface.egress.InterfaceOf.udp_step IS_IP driver tcpMem udpMem s ts dev set =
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
  refine ⟨udp_step_nothing_eq driver tcpMem udpMem IS_IP s set ts dev nextUdp udpIdle, ?_, rfl⟩
  rw [related, joinedView]
  exact bothIdle.2.2.2.2

/-- Lifting any `prepare_udp_{ip,eth}` retry writeback through `udp_step` preserves
the device and updates `Related` via `Related.frame`. -/
theorem udp_step_retry_eq (IS_IP : Bool)
    (s : iface.InterfaceOf R MB)
    (set : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses)
    (control control' : Control)
    (joined : Joined R MB TM UM B Runs Rows Owed Meta Payload UdpRows Addresses)
    (ts : time.Instant) (dev : D)
    (stack' : Stack R MB) (nextUdp : fictionet_layer_udp.Udp UM Meta Payload UdpRows Addresses)
    (related : Related s set control joined)
    (prep : if IS_IP then
        tx.Stack.prepare_udp_ip udpMem.fictionet_layer_udpmemoryMemoryInst s.stack set.udp.udp =
          ok (.Retry, stack', nextUdp)
      else
        tx.Stack.prepare_udp_eth udpMem.fictionet_layer_udpmemoryMemoryInst s.stack set.udp.udp =
          ok (.Retry, stack', nextUdp)) :
    let s' := { s with stack := stack' }
    let set' := { set with udp := { set.udp with udp := nextUdp } }
    iface.egress.InterfaceOf.udp_step IS_IP driver tcpMem udpMem s ts dev set =
      ok (.Retry, s', dev, set') ∧
    Related s' set' control' (joinedView s' set' control') := by
  dsimp only []
  refine ⟨?_, Related.frame related (fun _ => joinedView { s with stack := stack' }
    { set with udp := { set.udp with udp := nextUdp } } control') rfl⟩
  cases IS_IP <;>
    simp only [Bool.false_eq_true, ↓reduceIte] at prep <;>
    simp only [iface.egress.InterfaceOf.udp_step, prep, bind_ok, uncurry_apply_pair,
      ↓reduceIte, Bool.false_eq_true]

/-- Bare-IP `udp_step` on TX denial (`Went.Full`) runs `ifacePrepare` on either turn,
keeps the prepared state and `Control.transportPending = .Upper ...`, and sends no frame. -/
theorem udp_step_full_ip_eq
    (s : iface.InterfaceOf R MB)
    (set : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses)
    (control : Control)
    (joined : Joined R MB TM UM B Runs Rows Owed Meta Payload UdpRows Addresses)
    (ts : time.Instant) (dev : D) (back : Option (Slice U8) → D)
    (tIdle : fictionet_layer_tcp.Tcp TM B Runs Rows Owed)
    (nextUdp : fictionet_layer_udp.Udp UM Meta Payload UdpRows Addresses)
    (nextInner : layer.Pending (Frame U32))
    (offer : layer.Header (IpSend U32 Unit)) (header : layer.Header (Frame U32)) (total : Usize)
    (related : Related s set control joined)
    (udpReady : (udpLayer udpMem.fictionet_layer_udpmemoryMemoryInst).prepare
      set.udp.udp s.stack.last_now = ok (some offer, nextUdp))
    (tcpIdle : s.stack.turn = .First →
      (tcpLayer tcpMem.fictionet_layer_tcpmemoryMemoryInst).prepare
        set.tcp.host s.stack.last_now = ok (none, tIdle))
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
    let stack' := { s.stack with turn := .Second }
    let s' := { s with stack := stack' }
    let set' := { set with udp := { set.udp with udp := nextUdp } }
    let setJoined := { set' with
      tcp := { set'.tcp with host := tcp_after_preference s.stack.turn set.tcp.host tIdle } }
    let control' := { control with
      networkPending := nextInner
      transportPending := .Upper header.len offer.requested total }
    iface.egress.InterfaceOf.udp_step true driver tcpMem udpMem s ts dev set =
      ok (.Full, s', back none, set') ∧
    ifacePrepare tcpMem.fictionet_layer_tcpmemoryMemoryInst udpMem.fictionet_layer_udpmemoryMemoryInst R MB
      joined s.stack.last_now =
      ok (some ⟨total, (), 0#usize⟩, joinedView s' setJoined control') ∧
    Related s' setJoined control' (joinedView s' setJoined control') := by
  dsimp only []
  have prep := prepare_udp_ip_ready_any_eq tcpMem.fictionet_layer_tcpmemoryMemoryInst
    udpMem.fictionet_layer_udpmemoryMemoryInst s.stack set.tcp.host tIdle
    set.udp.udp nextUdp control.holder control.networkPending nextInner control.transportPending
    offer header total udpReady tcpIdle quiet medium carried ipReady enabled fits size noPad
  refine ⟨?_, ?_, rfl⟩
  · unfold iface.egress.InterfaceOf.udp_step
    simp only [↓reduceIte, prep.1, bind_ok, uncurry_apply_pair]
    let sMid := { s with stack := { s.stack with turn := .Second } }
    let setMid := { set with udp := { set.udp with udp := nextUdp } }
    have deny := (send_udp_ip_denied_eq driver tcpMem udpMem sMid setMid control (joinedView sMid setMid control)
      ⟨header.len, total, offer.requested⟩ ts dev back rfl denied).1
    dsimp only [sMid, setMid] at deny
    simp only [deny, bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
  · rw [related, joinedView]
    exact prep.2

/-- Ethernet `udp_step` on TX denial (`Went.Full`) runs `ifacePrepare` on either turn,
keeps the prepared state and `Control.transportPending = .Upper ...`, and sends no frame. -/
theorem udp_step_full_eth_eq
    (s : iface.InterfaceOf R MB)
    (set : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses)
    (control : Control)
    (joined : Joined R MB TM UM B Runs Rows Owed Meta Payload UdpRows Addresses)
    (ts : time.Instant) (dev : D) (back : Option (Slice U8) → D)
    (tIdle : fictionet_layer_tcp.Tcp TM B Runs Rows Owed)
    (nextUdp : fictionet_layer_udp.Udp UM Meta Payload UdpRows Addresses)
    (nextInner : layer.Pending (Frame U32))
    (offer : layer.Header (IpSend U32 Unit)) (ipHeader : layer.Header (Frame U32))
    (link ip : _) (mac : Std.Array U8 6#usize) (offset total : Usize)
    (related : Related s set control joined)
    (udpReady : (udpLayer udpMem.fictionet_layer_udpmemoryMemoryInst).prepare
      set.udp.udp s.stack.last_now = ok (some offer, nextUdp))
    (tcpIdle : s.stack.turn = .First →
      (tcpLayer tcpMem.fictionet_layer_tcpmemoryMemoryInst).prepare
        set.tcp.host s.stack.last_now = ok (none, tIdle))
    (quiet : (networkTakes R MB).LayerInst.prepare
      ⟨s.stack.link, s.stack.ip, control.networkPending⟩ s.stack.last_now =
      ok (none, ⟨s.stack.link, s.stack.ip, nextInner⟩))
    (ipReady : (ipLayer R MB).header s.stack.ip offer.requested = ok (.Now ipHeader, ip))
    (linkReady : Link.prepare_header linkMem s.stack.link ipHeader.requested =
      ok (.Now ⟨HEADER, mac, MIN_FRAME⟩, link))
    (minFits : ¬ MIN_FRAME < HEADER) (ipLeast : HEADER + ipHeader.least = ok HEADER)
    (headerLength : HEADER + ipHeader.len = ok offset) (totalLength : offset + offer.len = ok total)
    (denied : iface.egress.lent driver dev ts (if total < MIN_FRAME then MIN_FRAME else total) =
      ok (none, back)) :
    let frameLen := if total < MIN_FRAME then MIN_FRAME else total
    let stack' := { s.stack with link, ip, turn := .Second }
    let s' := { s with stack := stack' }
    let set' := { set with udp := { set.udp with udp := nextUdp } }
    let setJoined := { set' with
      tcp := { set'.tcp with host := tcp_after_preference s.stack.turn set.tcp.host tIdle } }
    let control' := { control with
      networkPending := nextInner
      transportPending := .Upper offset offer.requested total }
    iface.egress.InterfaceOf.udp_step false driver tcpMem udpMem s ts dev set =
      ok (.Full, s', back none, set') ∧
    ifacePrepare tcpMem.fictionet_layer_tcpmemoryMemoryInst udpMem.fictionet_layer_udpmemoryMemoryInst R MB
      joined s.stack.last_now =
      ok (some ⟨frameLen, (), 0#usize⟩, joinedView s' setJoined control') ∧
    Related s' setJoined control' (joinedView s' setJoined control') := by
  dsimp only []
  have prep := prepare_udp_eth_ready_any_eq tcpMem.fictionet_layer_tcpmemoryMemoryInst
    udpMem.fictionet_layer_udpmemoryMemoryInst s.stack set.tcp.host tIdle
    set.udp.udp nextUdp control.holder control.networkPending nextInner control.transportPending
    offer ipHeader link ip mac offset total udpReady tcpIdle quiet ipReady linkReady
    minFits ipLeast headerLength totalLength
  refine ⟨?_, ?_, rfl⟩
  · unfold iface.egress.InterfaceOf.udp_step
    simp only [Bool.false_eq_true, ↓reduceIte, prep.1, bind_ok, uncurry_apply_pair]
    let sMid := { s with stack := { s.stack with link, ip, turn := .Second } }
    let setMid := { set with udp := { set.udp with udp := nextUdp } }
    have deny := (send_udp_eth_denied_eq driver tcpMem udpMem sMid setMid control (joinedView sMid setMid control)
      ⟨offset, total, if total < MIN_FRAME then MIN_FRAME else total, mac, offer.requested, ipHeader.requested⟩
      ts dev back rfl denied).1
    dsimp only [sMid, setMid] at deny
    simp only [deny, bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
  · rw [related, joinedView]
    exact prep.2

/-- Bare-IP `udp_step` sending a datagram matches `ifacePrepare` followed by `ifaceEmit`
across both pair turns, writing exact bytes to the device and clearing `transportPending`. -/
theorem udp_step_sent_ip_eq
    (s : iface.InterfaceOf R MB)
    (set : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses)
    (control : Control)
    (joined : Joined R MB TM UM B Runs Rows Owed Meta Payload UdpRows Addresses)
    (ts : time.Instant) (dev dev' : D) (back : Option (Slice U8) → D)
    (tIdle : fictionet_layer_tcp.Tcp TM B Runs Rows Owed)
    (midUdp nextUdp : fictionet_layer_udp.Udp UM Meta Payload UdpRows Addresses)
    (nextInner : layer.Pending (Frame U32))
    (offer : layer.Header (IpSend U32 Unit)) (header : layer.Header (Frame U32)) (total : Usize)
    (buf payload body packet wire : Slice U8)
    (putPayload putPacket : Slice U8 → Slice U8) (ip : _)
    (related : Related s set control joined)
    (udpReady : (udpLayer udpMem.fictionet_layer_udpmemoryMemoryInst).prepare
      set.udp.udp s.stack.last_now = ok (some offer, midUdp))
    (tcpIdle : s.stack.turn = .First →
      (tcpLayer tcpMem.fictionet_layer_tcpmemoryMemoryInst).prepare
        set.tcp.host s.stack.last_now = ok (none, tIdle))
    (quiet : (networkTakes R MB).LayerInst.prepare
      ⟨s.stack.link, s.stack.ip, control.networkPending⟩ s.stack.last_now =
      ok (none, ⟨s.stack.link, s.stack.ip, nextInner⟩))
    (medium : s.stack.link.medium = .Ip)
    (carried : Link.supports_family linkMem s.stack.link offer.requested.destination = ok true)
    (ipReady : (ipLayer R MB).header s.stack.ip offer.requested = ok (.Now header, s.stack.ip))
    (enabled : ¬ LinkEffect.v6DisabledHop s.stack.link header.requested.next_hop)
    (fits : ¬ header.requested.bytes > LinkEffect.sendMtu s.stack.link header.requested.next_hop)
    (size : header.len + offer.len = ok total) (noPad : ¬ total < header.least)
    (head : header.len ≤ total) (room : total ≤ buf.len)
    (granted : iface.egress.lent driver dev ts total = ok (some buf, back))
    (part : core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice U8) buf
      { start := header.len, «end» := total } = ok (payload, putPayload))
    (emitted : fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.emit
      udpMem.fictionet_layer_udpmemoryMemoryInst midUdp s.stack.last_now payload = ok (nextUdp, body))
    (prefixPacket : core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice U8)
      (putPayload body) { «end» := total } = ok (packet, putPacket))
    (wrapped : (ipLayer R MB).wrap s.stack.ip s.stack.last_now offer.requested packet = ok (ip, wire))
    (networkWrap : (networkTakes R MB).LayerInst.wrap
      ⟨s.stack.link, s.stack.ip, nextInner⟩ s.stack.last_now offer.requested packet =
      ok (⟨s.stack.link, ip, nextInner⟩, wire))
    (exactGrant : total = (putPacket wire).len)
    (sentDev : driver.send (back (some (putPacket wire))) = ok dev') :
    let stack' := { s.stack with ip := ip, turn := .First }
    let s' := { s with stack := stack' }
    let set' := { set with udp := { set.udp with udp := nextUdp } }
    let setJoined := { set' with
      tcp := { set'.tcp with host := tcp_after_preference s.stack.turn set.tcp.host tIdle } }
    let control' := { control with networkPending := nextInner, transportPending := .Nothing }
    iface.egress.InterfaceOf.udp_step true driver tcpMem udpMem s ts dev set =
      ok (.Sent, s', dev', set') ∧
    (do
      let (_, mid) ← ifacePrepare tcpMem.fictionet_layer_tcpmemoryMemoryInst
        udpMem.fictionet_layer_udpmemoryMemoryInst R MB joined s.stack.last_now
      ifaceEmit tcpMem.fictionet_layer_tcpmemoryMemoryInst
        udpMem.fictionet_layer_udpmemoryMemoryInst R MB mid s.stack.last_now buf) =
      ok (joinedView s' setJoined control', putPacket wire) ∧
    Related s' setJoined control' (joinedView s' setJoined control') := by
  dsimp only []
  have prep := prepare_udp_ip_ready_any_eq tcpMem.fictionet_layer_tcpmemoryMemoryInst
    udpMem.fictionet_layer_udpmemoryMemoryInst s.stack set.tcp.host tIdle
    set.udp.udp midUdp control.holder control.networkPending nextInner control.transportPending
    offer header total udpReady tcpIdle quiet medium carried ipReady enabled fits size noPad
  let midStack := { s.stack with turn := .Second }
  let midS := { s with stack := midStack }
  let midSet := { set with udp := { set.udp with udp := midUdp } }
  let midSetJoined := { midSet with
    tcp := { midSet.tcp with host := tcp_after_preference s.stack.turn set.tcp.host tIdle } }
  let midControl := { control with
    networkPending := nextInner
    transportPending := .Upper header.len offer.requested total }
  have sentFast := send_udp_ip_granted_eq driver tcpMem udpMem midS midSet midControl
    (joinedView midS midSet midControl) ⟨header.len, total, offer.requested⟩ ts dev dev'
    buf payload body packet wire back putPayload putPacket nextUdp ip rfl rfl rfl
    head room granted part emitted prefixPacket wrapped networkWrap exactGrant sentDev
  have sentJoined := send_udp_ip_granted_eq driver tcpMem udpMem midS midSetJoined midControl
    (joinedView midS midSetJoined midControl) ⟨header.len, total, offer.requested⟩ ts dev dev'
    buf payload body packet wire back putPayload putPacket nextUdp ip rfl rfl rfl
    head room granted part emitted prefixPacket wrapped networkWrap exactGrant sentDev
  refine ⟨?_, ?_, rfl⟩
  · unfold iface.egress.InterfaceOf.udp_step
    simp only [↓reduceIte, prep.1, bind_ok, uncurry_apply_pair]
    dsimp only [midS, midStack, midSet] at sentFast
    simp only [sentFast.1, bind_ok, uncurry_apply_pair, ↓reduceIte]
  · rw [related, joinedView, prep.2, bind_ok]
    exact sentJoined.2.1

/-- Ethernet `udp_step` sending a datagram matches `ifacePrepare` followed by `ifaceEmit`
across both pair turns, including padding and IPv6 `link_due` sync. -/
theorem udp_step_sent_eth_eq
    (s : iface.InterfaceOf R MB)
    (set : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses)
    (control : Control)
    (joined : Joined R MB TM UM B Runs Rows Owed Meta Payload UdpRows Addresses)
    (ts : time.Instant) (dev dev' : D) (back : Option (Slice U8) → D)
    (tIdle : fictionet_layer_tcp.Tcp TM B Runs Rows Owed)
    (midUdp nextUdp : fictionet_layer_udp.Udp UM Meta Payload UdpRows Addresses)
    (nextInner : layer.Pending (Frame U32))
    (offer : layer.Header (IpSend U32 Unit)) (ipHeader : layer.Header (Frame U32))
    (midLink midIp link ip : _) (mac : Std.Array U8 6#usize) (offset total : Usize)
    (buf payload udpBytes ipPacket ipWire packet frame output : Slice U8)
    (putUdp putIp putFrame : Slice U8 → Slice U8)
    (related : Related s set control joined)
    (udpReady : (udpLayer udpMem.fictionet_layer_udpmemoryMemoryInst).prepare
      set.udp.udp s.stack.last_now = ok (some offer, midUdp))
    (tcpIdle : s.stack.turn = .First →
      (tcpLayer tcpMem.fictionet_layer_tcpmemoryMemoryInst).prepare
        set.tcp.host s.stack.last_now = ok (none, tIdle))
    (quiet : (networkTakes R MB).LayerInst.prepare
      ⟨s.stack.link, s.stack.ip, control.networkPending⟩ s.stack.last_now =
      ok (none, ⟨s.stack.link, s.stack.ip, nextInner⟩))
    (ipReady : (ipLayer R MB).header s.stack.ip offer.requested = ok (.Now ipHeader, midIp))
    (linkReady : Link.prepare_header linkMem s.stack.link ipHeader.requested =
      ok (.Now ⟨HEADER, mac, MIN_FRAME⟩, midLink))
    (minFits : ¬ MIN_FRAME < HEADER) (ipLeast : HEADER + ipHeader.least = ok HEADER)
    (headerLength : HEADER + ipHeader.len = ok offset) (totalLength : offset + offer.len = ok total)
    (medium : midLink.medium = .Ethernet)
    (roomLink : HEADER ≤ offset) (roomIp : offset ≤ total)
    (grant : (if total < MIN_FRAME then MIN_FRAME else total) = buf.len)
    (granted : iface.egress.lent driver dev ts (if total < MIN_FRAME then MIN_FRAME else total) =
      ok (some buf, back))
    (payloadPart : core.slice.index.Slice.index_mut
      (core.slice.index.SliceIndexRangeUsizeSlice U8) buf { start := offset, «end» := total } =
      ok (payload, putUdp))
    (emitted : fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.emit
      udpMem.fictionet_layer_udpmemoryMemoryInst midUdp s.stack.last_now payload = ok (nextUdp, udpBytes))
    (ipPart : core.slice.index.Slice.index_mut
      (core.slice.index.SliceIndexRangeUsizeSlice U8) (putUdp udpBytes)
      { start := HEADER, «end» := total } = ok (ipPacket, putIp))
    (ipHeaderEmit : (ipLayer R MB).header midIp offer.requested = ok (.Now ipHeader, midIp))
    (linkHeader : linkTakes.LayerInst.header midLink ipHeader.requested =
      ok (.Now ⟨HEADER, (), MIN_FRAME⟩, midLink))
    (chosen : Link.destination_for_send linkMem midLink ipHeader.requested.next_hop =
      ok (some mac, midLink))
    (ipWrap : (ipLayer R MB).wrap midIp s.stack.last_now offer.requested ipPacket = ok (ip, ipWire))
    (ipWireLen : ipWire.length = ipPacket.length)
    (packetPrefix : core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice U8)
      (putIp ipWire) { «end» := total } = ok (packet, putFrame))
    (linkWrap : Link.wrap_resolved linkMem midLink s.stack.last_now ipHeader.requested mac packet =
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
      match ipHeader.requested.next_hop with
      | .V4 _ => s.stack.link_due
      | .V6 _ => if link.due < link.arp_due then link.due else link.arp_due
    let stack' := { s.stack with link, ip, link_due := linkDue, turn := .First }
    let s' := { s with stack := stack' }
    let set' := { set with udp := { set.udp with udp := nextUdp } }
    let setJoined := { set' with
      tcp := { set'.tcp with host := tcp_after_preference s.stack.turn set.tcp.host tIdle } }
    let control' := { control with networkPending := nextInner, transportPending := .Nothing }
    iface.egress.InterfaceOf.udp_step false driver tcpMem udpMem s ts dev set =
      ok (.Sent, s', dev', set') ∧
    (do
      let (_, mid) ← ifacePrepare tcpMem.fictionet_layer_tcpmemoryMemoryInst
        udpMem.fictionet_layer_udpmemoryMemoryInst R MB joined s.stack.last_now
      ifaceEmit tcpMem.fictionet_layer_tcpmemoryMemoryInst
        udpMem.fictionet_layer_udpmemoryMemoryInst R MB mid s.stack.last_now buf) =
      ok (joinedView s' setJoined control', output) ∧
    Related s' setJoined control' (joinedView s' setJoined control') := by
  dsimp only []
  have prep := prepare_udp_eth_ready_any_eq tcpMem.fictionet_layer_tcpmemoryMemoryInst
    udpMem.fictionet_layer_udpmemoryMemoryInst s.stack set.tcp.host tIdle
    set.udp.udp midUdp control.holder control.networkPending nextInner control.transportPending
    offer ipHeader midLink midIp mac offset total udpReady tcpIdle quiet ipReady linkReady
    minFits ipLeast headerLength totalLength
  have frameFits : total ≤ (if total < MIN_FRAME then MIN_FRAME else total) := by
    by_cases h : total < MIN_FRAME
    · simp only [h, ↓reduceIte]; exact le_of_lt h
    · simp only [h, ↓reduceIte]; exact le_refl _
  let plan : tx.EthPlan :=
    ⟨offset, total, if total < MIN_FRAME then MIN_FRAME else total, mac, offer.requested, ipHeader.requested⟩
  let midStack := { s.stack with link := midLink, ip := midIp, turn := .Second }
  let midS := { s with stack := midStack }
  let midSet := { set with udp := { set.udp with udp := midUdp } }
  let midSetJoined := { midSet with
    tcp := { midSet.tcp with host := tcp_after_preference s.stack.turn set.tcp.host tIdle } }
  let midControl := { control with
    networkPending := nextInner
    transportPending := .Upper offset offer.requested total }
  have sentFast := send_udp_eth_granted_eq driver tcpMem udpMem midS midSet midControl
    (joinedView midS midSet midControl) plan ipHeader.len ipHeader.least ts dev dev'
    buf payload udpBytes ipPacket ipWire packet frame output back putUdp putIp putFrame nextUdp ip link
    rfl rfl medium rfl roomLink roomIp frameFits grant granted payloadPart emitted ipPart ipHeaderEmit
    linkHeader chosen ipWrap ipWireLen packetPrefix linkWrap frameLen pad sentDev
  have sentJoined := send_udp_eth_granted_eq driver tcpMem udpMem midS midSetJoined midControl
    (joinedView midS midSetJoined midControl) plan ipHeader.len ipHeader.least ts dev dev'
    buf payload udpBytes ipPacket ipWire packet frame output back putUdp putIp putFrame nextUdp ip link
    rfl rfl medium rfl roomLink roomIp frameFits grant granted payloadPart emitted ipPart ipHeaderEmit
    linkHeader chosen ipWrap ipWireLen packetPrefix linkWrap frameLen pad sentDev
  refine ⟨?_, ?_, rfl⟩
  · unfold iface.egress.InterfaceOf.udp_step
    simp only [Bool.false_eq_true, ↓reduceIte, prep.1, bind_ok, uncurry_apply_pair]
    dsimp only [plan, midS, midStack, midSet] at sentFast
    simp only [sentFast.1, bind_ok, uncurry_apply_pair, ↓reduceIte]
  · rw [related, joinedView, prep.2, bind_ok]
    exact sentJoined.2.1

end Steps

section TurnLoop

variable {D : Type} {R MB : Usize}
variable {TM UM TE UE B Runs Rows Owed Meta Payload UdpRows Addresses : Type}

/-- Finite run of `InterfaceOf.udp_turn_loop`, recording each `udp_step`,
`tcp_due` peer yield, and `sent` flag. -/
inductive UdpTurnRun (IS_IP : Bool) (driver : device.Device D)
    (tcpMem : sockets.TcpMemory TM TE B Runs Rows Owed)
    (udpMem : sockets.UdpMemory UM UE Meta Payload UdpRows Addresses)
    (ts : time.Instant) (tcpDue : Bool) :
    iface.InterfaceOf R MB → D →
    sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses → Bool →
    iface.InterfaceOf R MB → D →
    sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses → Bool →
    iface.Went → Prop
  | stop {s s' : iface.InterfaceOf R MB} {dev dev' : D}
      {set set' : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses}
      {sent : Bool} {went : iface.Went}
      (notSent : went ≠ .Sent)
      (step : iface.egress.InterfaceOf.udp_step IS_IP driver tcpMem udpMem s ts dev set =
        ok (went, s', dev', set')) :
      UdpTurnRun IS_IP driver tcpMem udpMem ts tcpDue s dev set sent s' dev' set' sent went
  | sentYield {s s' : iface.InterfaceOf R MB} {dev dev' : D}
      {set set' : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses}
      {sent : Bool}
      (step : iface.egress.InterfaceOf.udp_step IS_IP driver tcpMem udpMem s ts dev set =
        ok (.Sent, s', dev', set'))
      (yield : tcpDue = true) :
      UdpTurnRun IS_IP driver tcpMem udpMem ts tcpDue s dev set sent s' dev' set' true .Sent
  | sentMore {s mid s' : iface.InterfaceOf R MB} {dev midDev dev' : D}
      {set midSet set' : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses}
      {sent finalSent : Bool} {went : iface.Went}
      (step : iface.egress.InterfaceOf.udp_step IS_IP driver tcpMem udpMem s ts dev set =
        ok (.Sent, mid, midDev, midSet))
      (noYield : tcpDue = false)
      (rest : UdpTurnRun IS_IP driver tcpMem udpMem ts tcpDue mid midDev midSet true
        s' dev' set' finalSent went) :
      UdpTurnRun IS_IP driver tcpMem udpMem ts tcpDue s dev set sent s' dev' set' finalSent went

/-- Every finite `UdpTurnRun` executes `udp_turn_loop` to the exact same result. -/
theorem udp_turn_loop_of_run {IS_IP : Bool} {driver : device.Device D}
    {tcpMem : sockets.TcpMemory TM TE B Runs Rows Owed}
    {udpMem : sockets.UdpMemory UM UE Meta Payload UdpRows Addresses}
    {ts : time.Instant} {tcpDue : Bool}
    {s s' : iface.InterfaceOf R MB} {dev dev' : D}
    {set set' : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses}
    {sent finalSent : Bool} {went : iface.Went}
    (run : UdpTurnRun IS_IP driver tcpMem udpMem ts tcpDue s dev set sent s' dev' set' finalSent went) :
    iface.egress.InterfaceOf.udp_turn_loop IS_IP driver tcpMem udpMem set s ts dev tcpDue sent =
      ok (s', dev', set', finalSent, went) := by
  induction run with
  | stop notSent step =>
    rw [iface.egress.InterfaceOf.udp_turn_loop.eq_def]
    cases ‹iface.Went› with
    | Sent => exact (notSent rfl).elim
    | Retry | Nothing | Full => simp only [step, bind_ok, uncurry_apply_pair]
  | sentYield step yield =>
    rw [iface.egress.InterfaceOf.udp_turn_loop.eq_def]
    simp only [step, yield, bind_ok, uncurry_apply_pair, ↓reduceIte]
  | sentMore step noYield _ ih =>
    subst noYield
    rw [iface.egress.InterfaceOf.udp_turn_loop.eq_def]
    simp only [step, bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
    exact ih

/-- Every returned `udp_turn_loop` follows a finite `UdpTurnRun`. -/
theorem udp_turn_loop_to_run (IS_IP : Bool) (driver : device.Device D)
    (tcpMem : sockets.TcpMemory TM TE B Runs Rows Owed)
    (udpMem : sockets.UdpMemory UM UE Meta Payload UdpRows Addresses)
    (ts : time.Instant) (tcpDue : Bool) :
    ∀ (set : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses)
      (s : iface.InterfaceOf R MB) (dev : D) (sent : Bool) out,
      iface.egress.InterfaceOf.udp_turn_loop IS_IP driver tcpMem udpMem set s ts dev tcpDue sent = ok out →
      UdpTurnRun IS_IP driver tcpMem udpMem ts tcpDue s dev set sent
        out.1 out.2.1 out.2.2.1 out.2.2.2.1 out.2.2.2.2 := by
  apply iface.egress.InterfaceOf.udp_turn_loop.fixpoint_induct (R := R) (MB := MB) IS_IP driver tcpMem udpMem ts tcpDue
    (motive := fun loop => ∀ set s dev sent out, loop set s dev sent = ok out →
      UdpTurnRun IS_IP driver tcpMem udpMem ts tcpDue s dev set sent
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
      cases tcpDue with
      | true =>
        simp only [↓reduceIte] at rest
        obtain rfl := Library.ok_inj rest
        exact .sentYield step rfl
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at rest
        exact .sentMore step rfl (ih set1 s1 dev1 true out rest)

/-- Running `udp_turn` from a finite `UdpTurnRun` returns `changed || finalSent`. -/
theorem udp_turn_of_run {IS_IP : Bool} {driver : device.Device D}
    {tcpMem : sockets.TcpMemory TM TE B Runs Rows Owed}
    {udpMem : sockets.UdpMemory UM UE Meta Payload UdpRows Addresses}
    {ts : time.Instant} {tcpDue changed finalSent : Bool}
    {s s' : iface.InterfaceOf R MB} {dev dev' : D}
    {set set' : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses}
    {went : iface.Went}
    (run : UdpTurnRun IS_IP driver tcpMem udpMem ts tcpDue s dev set false s' dev' set' finalSent went) :
    iface.egress.InterfaceOf.udp_turn IS_IP driver tcpMem udpMem s ts dev set tcpDue changed =
      ok (went, s', dev', set', changed || finalSent) := by
  unfold iface.egress.InterfaceOf.udp_turn
  simp only [udp_turn_loop_of_run run, bind_ok, uncurry_apply_pair]

/-- Every returned `udp_turn` decomposes into a finite `UdpTurnRun` and `changed' = changed || finalSent`. -/
theorem udp_turn_to_run {IS_IP : Bool} {driver : device.Device D}
    {tcpMem : sockets.TcpMemory TM TE B Runs Rows Owed}
    {udpMem : sockets.UdpMemory UM UE Meta Payload UdpRows Addresses}
    {ts : time.Instant} {tcpDue changed changed' : Bool}
    {s s' : iface.InterfaceOf R MB} {dev dev' : D}
    {set set' : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses}
    {went : iface.Went}
    (returned : iface.egress.InterfaceOf.udp_turn IS_IP driver tcpMem udpMem s ts dev set tcpDue changed =
      ok (went, s', dev', set', changed')) :
    ∃ finalSent,
      UdpTurnRun IS_IP driver tcpMem udpMem ts tcpDue s dev set false s' dev' set' finalSent went ∧
      changed' = (changed || finalSent) := by
  unfold iface.egress.InterfaceOf.udp_turn at returned
  obtain ⟨⟨s1, dev1, set1, finalSent, went1⟩, loop, eq⟩ := Library.bind_ok_inv returned
  simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at eq
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := eq
  exact ⟨finalSent, udp_turn_loop_to_run IS_IP driver tcpMem udpMem ts tcpDue set s dev false _ loop, rfl⟩

end TurnLoop

#print axioms send_udp_ip_denied_eq
#print axioms send_udp_eth_denied_eq
#print axioms send_udp_ip_granted_eq
#print axioms send_udp_eth_granted_eq
#print axioms udp_step_nothing_eq
#print axioms udp_step_nothing_joined_eq
#print axioms udp_step_retry_eq
#print axioms udp_step_full_ip_eq
#print axioms udp_step_full_eth_eq
#print axioms udp_step_sent_ip_eq
#print axioms udp_step_sent_eth_eq
#print axioms udp_turn_loop_of_run
#print axioms udp_turn_loop_to_run
#print axioms udp_turn_of_run
#print axioms udp_turn_to_run

end StackGlue.Poll
