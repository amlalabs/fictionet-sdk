import StackProofs.Effect.Iface.Stayed

/-! # A transport's step that turned its packet back into the host -/

open Aeneas Aeneas.Std Result fictionet_stack
open _root_.Ip.Calls (IpMemory)

set_option autoImplicit false

namespace StackGlue.Poll

variable {lm : _root_.Link.Calls.LinkMemory}

variable {im : IpMemory} {TM UM TE UE B G C O P Q Rows Addr : Type} {isIp : Bool}
  {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE P Q Rows Addr}
  {s s' : ifaceOn! lm im} {set set' : sockets.SocketSet TM UM TE B G C O UE P Q Rows Addr} {went : iface.Went}

/-- The step of TCP planned a segment for the host itself, and turned it back. -/
inductive TcpTurned (isIp : Bool) (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE P Q Rows Addr)
    (s : ifaceOn! lm im) (set : sockets.SocketSet TM UM TE B G C O UE P Q Rows Addr) (went : iface.Went)
    (s' : ifaceOn! lm im) (set' : sockets.SocketSet TM UM TE B G C O UE P Q Rows Addr) : Prop
  | mk {plan stack host}
      (planned : match isIp with
        | true => tx.Stack.prepare_tcp_ip lm.mem im.mem tcp.fictionet_layer_tcpmemoryMemoryInst s.stack set.tcp.host = ok (.Local plan, stack, host)
        | false => tx.Stack.prepare_tcp_eth lm.mem im.mem tcp.fictionet_layer_tcpmemoryMemoryInst s.stack set.tcp.host = ok (.Local plan, stack, host))
      (turned : iface.egress.InterfaceOf.turn_back_tcp lm.mem im.mem tcp udp { s with stack }
          { set with tcp := { set.tcp with host } } plan =
        ok (went, s', set')) : TcpTurned isIp tcp udp s set went s' set'

/-- The step of UDP planned a datagram for the host itself, and turned it back. -/
inductive UdpTurned (isIp : Bool) (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE P Q Rows Addr)
    (s : ifaceOn! lm im) (set : sockets.SocketSet TM UM TE B G C O UE P Q Rows Addr) (went : iface.Went)
    (s' : ifaceOn! lm im) (set' : sockets.SocketSet TM UM TE B G C O UE P Q Rows Addr) : Prop
  | mk {plan stack host}
      (planned : match isIp with
        | true => tx.Stack.prepare_udp_ip lm.mem im.mem udp.fictionet_layer_udpmemoryMemoryInst s.stack set.udp.udp = ok (.Local plan, stack, host)
        | false => tx.Stack.prepare_udp_eth lm.mem im.mem udp.fictionet_layer_udpmemoryMemoryInst s.stack set.udp.udp = ok (.Local plan, stack, host))
      (turned : iface.egress.InterfaceOf.turn_back_udp lm.mem im.mem tcp udp { s with stack }
          { set with udp := { set.udp with udp := host } } plan =
        ok (went, s', set')) : UdpTurned isIp tcp udp s set went s' set'

theorem TcpTurned.stayed (step : TcpTurned isIp tcp udp s set went s' set') :
    StackEffect.Iface.TcpStayed tcp udp s set went s' set' := by
  obtain ⟨planned, turned⟩ := step
  cases isIp with
  | true => exact .of_prepare_ip planned turned
  | false => exact .of_prepare_eth planned turned

theorem UdpTurned.stayed (step : UdpTurned isIp tcp udp s set went s' set') :
    StackEffect.Iface.UdpStayed tcp udp s set went s' set' := by
  obtain ⟨planned, turned⟩ := step
  cases isIp with
  | true => exact .of_prepare_ip planned turned
  | false => exact .of_prepare_eth planned turned

end StackGlue.Poll
