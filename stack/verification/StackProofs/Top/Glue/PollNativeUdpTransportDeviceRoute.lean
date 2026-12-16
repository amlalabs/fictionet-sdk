import StackProofs.Top.Glue.PollLinkDeviceFramesSend
import StackProofs.Top.Glue.PollNativeTransportRouteSuffix
import StackProofs.Top.Glue.PollNativeLowerQuietCache

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open FictionetSpec.Ip.Host IpLayerTop Machines Machines.Calls
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

variable {driver : device.Device D} {now : time.Instant}
variable {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {E : Type} {linkBase : StackDriven.LinkState} {mtu : U32} {pack : LinkBundlePack linkBase mtu E}
variable {cfg : fictionet_layer_ip.Config} {e4 : List fictionet_layer_ip.Cidr4}
variable {g4 : List U32} {g6 : List U128} {six : Whole.Six} {ctor : Whole.State → Prop}

/-- The same bare-IP UDP run supplies the request-specific transport route,
the exact IP history, and the device write for that packet. -/
theorem IpUdpSent.transport_device_route
    {s s' : iface.InterfaceOf R MB} {dev dev' : D} {before after : Socks}
    {values : IpUdpValues D UM U P Rows Addr}
    {ll : List E} {lh : List PollLinkEv} {il : List IpNativeRoutedEv} {ih : List IpEv}
    (sent : IpUdpSent driver udp s s' now dev dev' before after values)
    (requested : values.unit.requested.payload.val = values.unit.len.val)
    (link : pack.Rel₁ s.stack.link ll lh)
    (ip : IpNativeUnifiedRel cfg e4 g4 g6 six ctor s.stack.ip il ih)
    (fresh : Last6Fresh (liveRoutes6 s.stack.ip) s.stack.ip)
    (admitted : s.stack.ip.host.now.val ≤ callTime s.stack.last_now) :
    let op : GrantFrameOp D :=
      ⟨dev, values.total, values.buf, values.ipWire, values.frame, dev'⟩
    NativeTransportWrapSuffix cfg e4 g4 g6 six ctor s.stack.ip s'.stack.ip il ih
      values.unit.requested values.header s.stack.last_now values.packet values.ipWire ∧
    s'.stack.link = s.stack.link ∧ pack.Rel₁ s'.stack.link ll lh ∧
    LinkDeviceTransmitTrace driver now dev dev' [] [.fromIp op] := by
  have headerLength := (IpLayerPads.header_shape (ipMem R MB) s.stack.ip _ _ sent.ipHeader).2.2
  have wroteLength := ip_wrap_length sent.ip
  have packetLength : values.packet.length = values.header.requested.bytes.val := by
    rw [← wroteLength, sent.ipLength, sent.size, headerLength, requested]
  exact ⟨ip.transport_wrap_suffix sent.ipHeader (fun _ _ => ⟨fresh, admitted⟩) packetLength sent.ip,
    sent.link_device_transmit link⟩

/-- For an Ethernet UDP output, the request-specific IP wrap uses the same
slices that the reached Link transmit writes to its actual device buffer. -/
theorem EthernetUdpSent.transport_device_route
    {s s' : iface.InterfaceOf R MB} {dev dev' : D} {before after : Socks}
    {values : EthernetUdpValues D UM U P Rows Addr}
    {ll le : List E} {lh : List PollLinkEv} {il : List IpNativeRoutedEv} {ih : List IpEv}
    (sent : EthernetUdpSent driver udp s s' now dev dev' before after values)
    (requested : values.unit.requested.payload.val = values.unit.len.val)
    (ip : IpNativeUnifiedRel cfg e4 g4 g6 six ctor s.stack.ip il ih)
    (fresh : Last6Fresh (liveRoutes6 s.stack.ip) s.stack.ip)
    (admitted : s.stack.ip.host.now.val ≤ callTime s.stack.last_now)
    (link : EthernetUdpLowerReturn pack s.stack s'.stack values ll lh le) :
    NativeTransportWrapSuffix cfg e4 g4 g6 six ctor s.stack.ip s'.stack.ip il ih
      values.unit.requested values.header s.stack.last_now values.slices.packet values.slices.ipWire ∧
    ∃ op : GrantFrameOp D,
      op.emitted.val = values.frame.val.take values.plan.frame_len.val ∧ op.writtenBuf = values.frame ∧
      (let history : List PollLinkEv := [.above (.unit values.header.requested values.slices.ipWire.val),
        .down (.unit () op.emitted.val)]
       pack.Rel₁ s'.stack.link (ll ++ le) (lh ++ history) ∧
       LinkDeviceTransmitTrace driver now dev dev' history [.throughLink op]) := by
  have request : values.plan.ip_request = values.unit.requested := by rw [sent.plan]
  have nativeWrap := sent.written.ip
  rw [request] at nativeWrap
  have headerLength := (IpLayerPads.header_shape (ipMem R MB) s.stack.ip _ _ sent.ipHeader).2.2
  have packetLength : values.slices.packet.length = values.header.requested.bytes.val := by
    rw [sent.written.packetLength, sent.payloadRange, sent.headerRange, headerLength, requested]
    omega
  exact ⟨ip.transport_wrap_suffix sent.ipHeader (fun _ _ => ⟨fresh, admitted⟩) packetLength nativeWrap,
    sent.link_device_transmit link⟩

#print axioms IpUdpSent.transport_device_route
#print axioms EthernetUdpSent.transport_device_route

end StackGlue.Poll
