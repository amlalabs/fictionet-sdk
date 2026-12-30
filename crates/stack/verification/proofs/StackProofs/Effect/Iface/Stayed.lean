import StackProofs.Effect.Iface.TurnBack
import StackProofs.Effect.Tx.PrepareTcpEth
import StackProofs.Effect.Tx.PrepareTcpIp
import StackProofs.Effect.Tx.PrepareUdpEth
import StackProofs.Effect.Tx.PrepareUdpIp

/-! # A transport's step whose packet stays inside the host

The transport had a packet for an address of the host. It is written with the header that such a packet has, over
Ethernet and bare IP alike, and taken in at once, or it waits for the next poll when this one has taken in as many as it
may. The device is not asked. -/

open Aeneas Aeneas.Std Result fictionet_stack
open _root_.Ip.Calls (IpMemory)
open StackEffect.Tx

set_option autoImplicit false

namespace StackEffect.Iface

variable {lm : _root_.Link.Calls.LinkMemory}

variable {im : IpMemory} {TM UM TE UE B G C O Meta Payload UdpRows Addresses : Type}

/-- The step of Tcp took in the segment it had ready (`.Sent`), or left it for the next poll (`.Full`). -/
inductive TcpStayed (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE Meta Payload UdpRows Addresses)
    (self : ifaceOn! lm im) (set : sockets.SocketSet TM UM TE B G C O UE Meta Payload UdpRows Addresses)
    (went : iface.Went) (self' : ifaceOn! lm im) (set' : sockets.SocketSet TM UM TE B G C O UE Meta Payload UdpRows Addresses) :
        Prop
  | mk {unit} {host : fictionet_layer_tcp.Tcp TM B G C O} {header} {total : Usize}
      (offered : fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
        tcp.fictionet_layer_tcpmemoryMemoryInst set.tcp.host self.stack.last_now = ok (some unit, host))
      (headed : fictionet_layer_ip.Host.header_local (ipMem im) self.stack.ip.host unit.requested = ok (.Now header))
      (home : tx.Stack.turns_back lm.mem im.mem self.stack unit.requested.destination = ok true)
      (size : header.len + unit.len = ok total)
      (back : TurnBackTcp tcp udp { self with stack := { self.stack with turn := .First } }
        { set with tcp := { set.tcp with host := host } } ⟨header.len, total, unit.requested⟩ went self' set') :
      TcpStayed tcp udp self set went self' set'

/-- The step of Udp took in the datagram it had ready (`.Sent`), or left it for the next poll (`.Full`). -/
inductive UdpStayed (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE Meta Payload UdpRows Addresses)
    (self : ifaceOn! lm im) (set : sockets.SocketSet TM UM TE B G C O UE Meta Payload UdpRows Addresses)
    (went : iface.Went) (self' : ifaceOn! lm im) (set' : sockets.SocketSet TM UM TE B G C O UE Meta Payload UdpRows Addresses) :
        Prop
  | mk {unit} {host : fictionet_layer_udp.Udp UM Meta Payload UdpRows Addresses} {header} {total : Usize}
      (offered : fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
        udp.fictionet_layer_udpmemoryMemoryInst set.udp.udp self.stack.last_now = ok (some unit, host))
      (headed : fictionet_layer_ip.Host.header_local (ipMem im) self.stack.ip.host unit.requested = ok (.Now header))
      (home : tx.Stack.turns_back lm.mem im.mem self.stack unit.requested.destination = ok true)
      (size : header.len + unit.len = ok total)
      (back : TurnBackUdp tcp udp { self with stack := { self.stack with turn := .Second } }
        { set with udp := { set.udp with udp := host } } ⟨header.len, total, unit.requested⟩ went self' set') :
      UdpStayed tcp udp self set went self' set'

/-- The step of Tcp had a segment for the host itself, and IP gives it no header: its source is still being tested and
the segment waits (`waits`), or it can never be sent and Tcp is told (`refused`). -/
inductive TcpUnheaded (tcp : sockets.TcpMemory TM TE B G C O)
    (self : ifaceOn! lm im) (set : sockets.SocketSet TM UM TE B G C O UE Meta Payload UdpRows Addresses) :
    ifaceOn! lm im → sockets.SocketSet TM UM TE B G C O UE Meta Payload UdpRows Addresses → Prop
  | waits {unit} {host kept : fictionet_layer_tcp.Tcp TM B G C O} {ip}
      (offered : fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
        tcp.fictionet_layer_tcpmemoryMemoryInst set.tcp.host self.stack.last_now = ok (some unit, host))
      (headed : fictionet_layer_ip.Host.header_local (ipMem im) self.stack.ip.host unit.requested = ok .Later)
      (home : tx.Stack.turns_back lm.mem im.mem self.stack unit.requested.destination = ok true)
      (asked : fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.want (ipMem im)
        self.stack.ip self.stack.last_now unit.requested = ok ip)
      (deferred : fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.deferred
        tcp.fictionet_layer_tcpmemoryMemoryInst host self.stack.last_now = ok kept) :
      TcpUnheaded tcp self set { self with stack := { self.stack with ip := ip, turn := .Second } }
        { set with tcp := { set.tcp with host := kept } }
  | refused {unit} {host told : fictionet_layer_tcp.Tcp TM B G C O} {why}
      (offered : fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
        tcp.fictionet_layer_tcpmemoryMemoryInst set.tcp.host self.stack.last_now = ok (some unit, host))
      (headed : fictionet_layer_ip.Host.header_local (ipMem im) self.stack.ip.host unit.requested = ok (.Never why))
      (home : tx.Stack.turns_back lm.mem im.mem self.stack unit.requested.destination = ok true)
      (unsent : fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unsent
        tcp.fictionet_layer_tcpmemoryMemoryInst host self.stack.last_now why = ok told) :
      TcpUnheaded tcp self set { self with stack := { self.stack with turn := .Second } }
        { set with tcp := { set.tcp with host := told } }

/-- The step of Udp had a datagram for the host itself, and IP gives it no header: its source is still being tested and
the datagram waits (`waits`), or it can never be sent and Udp is told (`refused`). -/
inductive UdpUnheaded (udp : sockets.UdpMemory UM UE Meta Payload UdpRows Addresses)
    (self : ifaceOn! lm im) (set : sockets.SocketSet TM UM TE B G C O UE Meta Payload UdpRows Addresses) :
    ifaceOn! lm im → sockets.SocketSet TM UM TE B G C O UE Meta Payload UdpRows Addresses → Prop
  | waits {unit} {host kept : fictionet_layer_udp.Udp UM Meta Payload UdpRows Addresses} {ip}
      (offered : fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
        udp.fictionet_layer_udpmemoryMemoryInst set.udp.udp self.stack.last_now = ok (some unit, host))
      (headed : fictionet_layer_ip.Host.header_local (ipMem im) self.stack.ip.host unit.requested = ok .Later)
      (home : tx.Stack.turns_back lm.mem im.mem self.stack unit.requested.destination = ok true)
      (asked : fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.want (ipMem im)
        self.stack.ip self.stack.last_now unit.requested = ok ip)
      (deferred : fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.deferred
        udp.fictionet_layer_udpmemoryMemoryInst host self.stack.last_now = ok kept) :
      UdpUnheaded udp self set { self with stack := { self.stack with ip := ip, turn := .First } }
        { set with udp := { set.udp with udp := kept } }
  | refused {unit} {host told : fictionet_layer_udp.Udp UM Meta Payload UdpRows Addresses} {why}
      (offered : fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
        udp.fictionet_layer_udpmemoryMemoryInst set.udp.udp self.stack.last_now = ok (some unit, host))
      (headed : fictionet_layer_ip.Host.header_local (ipMem im) self.stack.ip.host unit.requested = ok (.Never why))
      (home : tx.Stack.turns_back lm.mem im.mem self.stack unit.requested.destination = ok true)
      (unsent : fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unsent
        udp.fictionet_layer_udpmemoryMemoryInst host self.stack.last_now why = ok told) :
      UdpUnheaded udp self set { self with stack := { self.stack with turn := .First } }
        { set with udp := { set.udp with udp := told } }

variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE Meta Payload UdpRows Addresses}
  {went : iface.Went} {self self' : ifaceOn! lm im} {set set' : sockets.SocketSet TM UM TE B G C O UE Meta Payload UdpRows
      Addresses}

/-- A segment that stays inside does not touch Link or the clock. -/
theorem TcpStayed.link (stayed : TcpStayed tcp udp self set went self' set') :
    self'.stack.link = self.stack.link ∧ self'.stack.link_due = self.stack.link_due ∧
      self'.stack.last_now = self.stack.last_now := by
  obtain ⟨-, -, -, -, back⟩ := stayed
  cases back with
  | full => exact ⟨rfl, rfl, rfl⟩
  | sent _ _ emitted => cases emitted; exact ⟨rfl, rfl, rfl⟩

/-- Nor does a datagram. -/
theorem UdpStayed.link (stayed : UdpStayed tcp udp self set went self' set') :
    self'.stack.link = self.stack.link ∧ self'.stack.link_due = self.stack.link_due ∧
      self'.stack.last_now = self.stack.last_now := by
  obtain ⟨-, -, -, -, back⟩ := stayed
  cases back with
  | full => exact ⟨rfl, rfl, rfl⟩
  | sent _ _ emitted => cases emitted; exact ⟨rfl, rfl, rfl⟩

/-- A segment stays inside whoever's turn it was. -/
theorem TcpStayed.turn {turn : fictionet_core.layer.Turn}
    (stayed : TcpStayed tcp udp { self with stack := { self.stack with turn := turn } } set went self' set') :
    TcpStayed tcp udp self set went self' set' := by
  obtain ⟨offered, headed, home, size, back⟩ := stayed
  exact ⟨offered, headed, (turns_back_turn self.stack turn _).symm.trans home, size, back⟩

/-- A datagram stays inside whoever's turn it was. -/
theorem UdpStayed.turn {turn : fictionet_core.layer.Turn}
    (stayed : UdpStayed tcp udp { self with stack := { self.stack with turn := turn } } set went self' set') :
    UdpStayed tcp udp self set went self' set' := by
  obtain ⟨offered, headed, home, size, back⟩ := stayed
  exact ⟨offered, headed, (turns_back_turn self.stack turn _).symm.trans home, size, back⟩

/-- What the step does over bare IP with a segment for the host itself. -/
theorem TcpStayed.of_prepare_ip {plan : tx.IpPlan} {stack : stackOn! lm im} {host : fictionet_layer_tcp.Tcp TM B G C O}
    (prepared : tx.Stack.prepare_tcp_ip lm.mem im.mem tcp.fictionet_layer_tcpmemoryMemoryInst self.stack set.tcp.host =
      ok (.Local plan, stack, host))
    (turned : iface.egress.InterfaceOf.turn_back_tcp lm.mem im.mem tcp udp { self with stack := stack }
      { set with tcp := { set.tcp with host := host } } plan = ok (went, self', set')) :
    TcpStayed tcp udp self set went self' set' := by
  cases PrepareTcpIp.of_run prepared with
  | inside offered found size =>
    cases found with
    | stays headed home => exact ⟨offered, headed, home, size, .of_run turned⟩

/-- What the step does over Ethernet with a segment for the host itself. -/
theorem TcpStayed.of_prepare_eth {plan : tx.IpPlan} {stack : stackOn! lm im} {host : fictionet_layer_tcp.Tcp TM B G C O}
    (prepared : tx.Stack.prepare_tcp_eth lm.mem im.mem tcp.fictionet_layer_tcpmemoryMemoryInst self.stack set.tcp.host =
      ok (.Local plan, stack, host))
    (turned : iface.egress.InterfaceOf.turn_back_tcp lm.mem im.mem tcp udp { self with stack := stack }
      { set with tcp := { set.tcp with host := host } } plan = ok (went, self', set')) :
    TcpStayed tcp udp self set went self' set' := by
  cases PrepareTcpEth.of_run prepared with
  | inside offered found size =>
    cases found with
    | stays headed home => exact ⟨offered, headed, home, size, .of_run turned⟩

/-- What the step does over bare IP with a datagram for the host itself. -/
theorem UdpStayed.of_prepare_ip {plan : tx.IpPlan} {stack : stackOn! lm im} {host : fictionet_layer_udp.Udp UM Meta Payload UdpRows
    Addresses}
    (prepared : tx.Stack.prepare_udp_ip lm.mem im.mem udp.fictionet_layer_udpmemoryMemoryInst self.stack set.udp.udp =
      ok (.Local plan, stack, host))
    (turned : iface.egress.InterfaceOf.turn_back_udp lm.mem im.mem tcp udp { self with stack := stack }
      { set with udp := { set.udp with udp := host } } plan = ok (went, self', set')) :
    UdpStayed tcp udp self set went self' set' := by
  cases PrepareUdpIp.of_run prepared with
  | inside offered found size =>
    cases found with
    | stays headed home => exact ⟨offered, headed, home, size, .of_run turned⟩

/-- What the step does over Ethernet with a datagram for the host itself. -/
theorem UdpStayed.of_prepare_eth {plan : tx.IpPlan} {stack : stackOn! lm im} {host : fictionet_layer_udp.Udp UM Meta Payload UdpRows
    Addresses}
    (prepared : tx.Stack.prepare_udp_eth lm.mem im.mem udp.fictionet_layer_udpmemoryMemoryInst self.stack set.udp.udp =
      ok (.Local plan, stack, host))
    (turned : iface.egress.InterfaceOf.turn_back_udp lm.mem im.mem tcp udp { self with stack := stack }
      { set with udp := { set.udp with udp := host } } plan = ok (went, self', set')) :
    UdpStayed tcp udp self set went self' set' := by
  cases PrepareUdpEth.of_run prepared with
  | inside offered found size =>
    cases found with
    | stays headed home => exact ⟨offered, headed, home, size, .of_run turned⟩

end StackEffect.Iface
