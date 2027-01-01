import FictionetStack.Groups.iface_egress_InterfaceOf_tcp_step
import StackProofs.Effect.Iface.Stayed
import StackProofs.Effect.Tx.PrepareTcpEth
import StackProofs.Effect.Tx.PrepareTcpIp
import StackProofs.Effect.Tx.SendTcpEth
import StackProofs.Effect.Tx.SendTcpIp
import StackProofs.Top.Driven.States

/-! # What a step of TCP that sent did

The segment stayed inside the host, or the step gives TCP's offer, the headers, the buffer the device lent and the frame
it was given. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)

set_option autoImplicit false

namespace StackGlue.Poll

variable {lm : _root_.Link.Calls.LinkMemory}

variable {im : IpMemory} {D TM UM TE UE B G C O U P Rows Addr : Type}

/-- A successful bare TCP step keeps its segment inside the host, or supplies its actual transport offer, header,
grant, emitted frame, and device writeback. -/
theorem tcp_ip_step_sent_operations (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    {s s' : ifaceOn! lm im} {ts : fictionet_core.Time} {dev dev' : D}
    {set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    (step : iface.egress.InterfaceOf.tcp_step true lm.mem im.mem driver tcp udp s ts dev set =
      ok (.Sent, s', dev', set')) :
    StackEffect.Iface.TcpStayed tcp udp s set .Sent s' set' ∧ dev' = dev ∨
    ∃ (unit : layer.Header (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading))
      (header : layer.Header (fictionet_interface_packets.Frame U32))
      (total : Usize) (prepared : fictionet_layer_tcp.Tcp TM B G C O)
      (grant frame : Slice U8) (back : Option (Slice U8) → D),
      let staged := { s.stack with turn := layer.Turn.First }
      let plan : tx.IpPlan := ⟨header.len, total, unit.requested⟩
      (fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal
        tcp.fictionet_layer_tcpmemoryMemoryInst).prepare
        set.tcp.host s.stack.last_now = ok (some unit, prepared) ∧
      tx.Stack.tx_ip_header lm.mem im.mem staged unit.requested = ok (.Now header) ∧
      header.len + unit.len = ok total ∧
      iface.egress.lent driver dev ts total = ok (some grant, back) ∧
      tx.Stack.emit_tcp_ip lm.mem im.mem tcp.fictionet_layer_tcpmemoryMemoryInst staged prepared plan grant =
        ok (s'.stack, set'.tcp.host, frame) ∧
      driver.send (back (some frame)) = ok dev' ∧
      s' = { s with stack := s'.stack } ∧
      set' = { set with tcp := { set.tcp with host := set'.tcp.host } } := by
  unfold iface.egress.InterfaceOf.tcp_step at step
  simp only [↓reduceIte] at step
  obtain ⟨⟨offer, staged, prepared⟩, ranPrepare, step⟩ := Library.bind_ok_inv step
  simp only [uncurry_apply_pair] at step
  cases offer with
  | None | Retry => cases (Prod.mk.inj (Library.ok_inj step)).1
  | Local plan =>
    obtain ⟨⟨_, _, _⟩, turned, step⟩ := Library.bind_ok_inv step
    cases Library.ok_inj step
    exact .inl ⟨.of_prepare_ip ranPrepare turned, rfl⟩
  | Emit plan =>
    obtain ⟨⟨_, _, _, _⟩, sent, step⟩ := Library.bind_ok_inv step
    cases StackEffect.Tx.SendTcpIp.of_run sent with
    | refused => cases (Prod.mk.inj (Library.ok_inj step)).1
    | sent lent emitted sends =>
      cases Library.ok_inj step
      cases StackEffect.Tx.PrepareTcpIp.of_run ranPrepare with
      | emit offered headed size => exact .inr ⟨_, _, _, _, _, _, _, offered, headed, size, lent, emitted, sends, rfl, rfl⟩

/-- A successful Ethernet TCP step keeps its segment inside the host, or exposes the prepared neighbour, lengths
including the padding minimum, exact device grant and emitted frame. -/
theorem tcp_eth_step_sent_operations (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    {s s' : ifaceOn! lm im} {ts : fictionet_core.Time} {dev dev' : D}
    {set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    (step : iface.egress.InterfaceOf.tcp_step false lm.mem im.mem driver tcp udp s ts dev set =
      ok (.Sent, s', dev', set')) :
    StackEffect.Iface.TcpStayed tcp udp s set .Sent s' set' ∧ dev' = dev ∨
    ∃ (unit : layer.Header (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading))
      (header : layer.Header (fictionet_interface_packets.Frame U32))
      (link : lm.State) (mac : Std.Array U8 6#usize) (offset total : Usize)
      (prepared : fictionet_layer_tcp.Tcp TM B G C O)
      (grant frame : Slice U8) (back : Option (Slice U8) → D),
      let staged := { s.stack with turn := layer.Turn.First, link }
      let plan : tx.EthPlan := ⟨offset, total, if total < fictionet_layer_link.MIN_FRAME
        then fictionet_layer_link.MIN_FRAME else total, mac, unit.requested, header.requested⟩
      (fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal
        tcp.fictionet_layer_tcpmemoryMemoryInst).prepare
        set.tcp.host s.stack.last_now = ok (some unit, prepared) ∧
      tx.Stack.tx_ip_header lm.mem im.mem { s.stack with turn := .First } unit.requested = ok (.Now header) ∧
      fictionet_layer_link.Link.send_to lm.mem s.stack.link header.requested = ok (.Now mac, link) ∧
      fictionet_layer_link.HEADER + header.len = ok offset ∧ offset + unit.len = ok total ∧
      iface.egress.lent driver dev ts plan.frame_len = ok (some grant, back) ∧
      tx.Stack.emit_tcp_eth lm.mem im.mem tcp.fictionet_layer_tcpmemoryMemoryInst staged prepared plan grant =
        ok (s'.stack, set'.tcp.host, frame) ∧
      driver.send (back (some frame)) = ok dev' ∧
      s' = { s with stack := s'.stack } ∧
      set' = { set with tcp := { set.tcp with host := set'.tcp.host } } := by
  unfold iface.egress.InterfaceOf.tcp_step at step
  simp only [Bool.false_eq_true, ↓reduceIte] at step
  obtain ⟨⟨packet, staged, prepared⟩, ranPrepare, step⟩ := Library.bind_ok_inv step
  simp only [uncurry_apply_pair] at step
  cases packet with
  | None | Retry => cases (Prod.mk.inj (Library.ok_inj step)).1
  | Local plan =>
    obtain ⟨⟨_, _, _⟩, turned, step⟩ := Library.bind_ok_inv step
    cases Library.ok_inj step
    exact .inl ⟨.of_prepare_eth ranPrepare turned, rfl⟩
  | Emit plan =>
    obtain ⟨⟨_, _, _, _⟩, sent, step⟩ := Library.bind_ok_inv step
    cases StackEffect.Tx.SendTcpEth.of_run sent with
    | refused => cases (Prod.mk.inj (Library.ok_inj step)).1
    | sent lent emitted sends =>
      cases Library.ok_inj step
      cases StackEffect.Tx.PrepareTcpEth.of_run ranPrepare with
      | emit offered headed hop headers size =>
        exact .inr ⟨_, _, _, _, _, _, _, _, _, _, offered, headed, hop, headers, size, lent, emitted, sends, rfl, rfl⟩

end StackGlue.Poll
