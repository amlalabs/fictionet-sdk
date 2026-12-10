import FictionetStack
import FictionetLayerUdp
import RfcFormTcpInPlace

/-! # The calls `net` makes on the stack: `StackDriven.Call`

`net` drives `fictionet-stack` through its fused entrances, not through
core's `Chain` and `Pair` (`net/src/iface.rs`). `State` is the stack and the
translated upper it is driven with, `Transports` (the TCP and UDP hosts,
the device's IP MTU, a too-big notice owed); `Call s s'` is one call of
`net` that brings `s` to `s'`, moving `m` across the stack's outer sides
(`Moved`: a frame received, the octets of a frame written, or neither):

* `clock`: `advance_time` (`iface.rs:322`), `Stack::advance_clock`, then on
  Ethernet `Stack::advance_link_now`;
* `deliver`, `deliverIp`, `deliverEth`: a received frame (`iface.rs:447`,
  `:478`, `:1091`, `:1147-1149`), `deliverIp` on a bare IP link and
  `deliverEth` on Ethernet only, as `net` calls them;
* `maintenance`: `poll_maintenance_now` (`:429`, `:512`);
* `sync6Same`: `sync6` when the link's Neighbor Discovery has not moved
  (`:448` and the rest); a change of IPv6 configuration is Stage B;
* `link`, `linkEmit`, `ip`, `ipEmit`: the link's and IP's own outputs
  (`drain_link`, `drain_ip`, `:531-556`);
* `tcpIp`, `tcpIpEmit`, `tcpEth`, `tcpEthEmit`: TCP's outputs (`:917-965`);
* `udpIp`, `udpIpEmit`, `udpEth`, `udpEthEmit`: UDP's (`drain_udp_tx_body`);
* `udpErrors`: one `pull` of `drain_udp_send_errors` (`:2710`);
* `tcpCall`, `udpCall`: a socket call on either host;
* `seat`, `unseat`: `Tcp::seat`, `Tcp::unseat`.

A prepare alone is a call (`link`, `ip`, `tcpIp` and the rest, whatever
it answers), as core's `OneCall.prepare` is: `net` prepares and stops
without emitting when the device has no transmit buffer (`iface.rs:551`,
`:924`, `:960`). A prepare followed by its emit, on a buffer of the planned
length, is one call (`linkEmit` and the rest), as `OneCall.emit` pairs them.
The stack's read-only entrances change no state; `Rel.lean` asks that they
return (`Returns`). -/

open Aeneas Aeneas.Std Result
open fictionet_stack

set_option autoImplicit false

namespace StackDriven

/-- The link as the stack holds it. -/
abbrev LinkState :=
  fictionet_layer_link.Link fictionet_layer_link.memory.Arrays (Std.Array U32 4#usize)
    (Std.Array fictionet_layer_link.Neighbour 8#usize) (Std.Array fictionet_layer_link.nd.Own 4#usize)
    (Std.Array fictionet_layer_link.nd.Neighbour6 8#usize)
    (Std.Array fictionet_layer_link.nd.Router6 2#usize) (Std.Array fictionet_layer_link.nd.Dest6 8#usize)
    (Std.Array fictionet_layer_link.Owed 8#usize) (Std.Array fictionet_layer_link.OwedUp 32#usize)

/-- IP as the stack holds it. -/
abbrev IpState :=
  fictionet_layer_ip.Ip IpArena (Std.Array fictionet_layer_ip.Cidr4 4#usize)
    (Std.Array fictionet_layer_ip.Cidr6 4#usize) (Std.Array fictionet_layer_ip.routes.Route4 8#usize)
    (Std.Array fictionet_layer_ip.routes.Route6 8#usize) (Std.Array fictionet_layer_ip.reasm.Slot 4#usize)
    (Std.Array U8 40940#usize) (Std.Array fictionet_layer_ip.icmp.Message 2#usize)
    (Std.Array U8 3000#usize) (Std.Array fictionet_layer_ip.PathMtu4 61#usize)
    (Std.Array fictionet_layer_ip.Pmtu6 61#usize)

/-- UDP as a layer of calls (the translated `Takes`). -/
abbrev udpTakes {UX UM UP UR UAD : Type}
    (umem : fictionet_layer_udp.memory.Memory UX UM UP UR UAD) :=
  fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple
    umem

/-- Whether a medium is Ethernet. -/
def isEthernet : fictionet_layer_link.Medium → Bool
  | .Ethernet => true
  | .Ip => false

/-- What one call moved across the stack's outer sides: nothing; a frame
received (on Ethernet or not); or the octets of a frame written. -/
inductive Moved where
  /-- No frame. -/
  | quiet
  /-- A received frame, on Ethernet (`eth`) or the IP medium. -/
  | took (eth : Bool) (frame : Slice U8)
  /-- The octets of a frame written to the device. -/
  | wrote (octets : Slice U8)

variable {M Bf Rn Rw Ow UX UM UP UR UAD : Type}

/-- The stack and the transports the facade drives it with. -/
structure State (M Bf Rn Rw Ow UX UM UP UR UAD : Type) where
  /-- The stack: link, IP and its own clock and configuration. -/
  stack : Stack
  /-- The translated upper: the TCP and UDP hosts, the device's IP MTU and
  a too-big notice owed. -/
  up : upper.Transports M UX Bf Rn Rw Ow UM UP UR UAD

/-- The translated `Upper` of `Transports`: a record to TCP or UDP by its
protocol number, TCP reading it at the device's IP MTU. -/
abbrev transportsUpper (tmem : fictionet_layer_tcp.memory.Memory M Bf Rn Rw Ow)
    (umem : fictionet_layer_udp.memory.Memory UX UM UP UR UAD) :
    Upper (upper.Transports M UX Bf Rn Rw Ow UM UP UR UAD) :=
  upper.Transports.Insts.Fictionet_stackUpper tmem umem

/-- **One call the facade makes on `fictionet_stack`.** Every constructor
is one translated entrance, or a prepare with the emit on a buffer of the
planned length; the last index is what it moved across the outer sides.
A delivery hands IP's records to `transportsUpper`. -/
inductive Call (tmem : fictionet_layer_tcp.memory.Memory M Bf Rn Rw Ow)
    (umem : fictionet_layer_udp.memory.Memory UX UM UP UR UAD) :
    State M Bf Rn Rw Ow UX UM UP UR UAD → State M Bf Rn Rw Ow UX UM UP UR UAD → Moved → Prop
  /-- `advance_time`: the stack's clock, then on Ethernet the link's. -/
  | clock {s : State M Bf Rn Rw Ow UX UM UP UR UAD} {now : U64} {st₁ st' : Stack} (raw : U64) :
      Stack.advance_clock s.stack raw = ok (now, st₁) →
      (st' = st₁ ∨ Stack.advance_link_now st₁ = ok st') →
      Call tmem umem s { s with stack := st' } .quiet
  /-- A received frame, by medium. -/
  | deliver {s : State M Bf Rn Rw Ow UX UM UP UR UAD} {st' : Stack}
      {up' : upper.Transports M UX Bf Rn Rw Ow UM UP UR UAD} (frame : Slice U8) :
      Stack.deliver_frame (transportsUpper tmem umem) s.stack s.up frame = ok (st', up') →
      Call tmem umem s ⟨st', up'⟩ (.took (isEthernet s.stack.link.medium) frame)
  /-- A received frame on the IP medium (`net` calls it only on a bare IP
  link, `poll_medium::<true>`). -/
  | deliverIp {s : State M Bf Rn Rw Ow UX UM UP UR UAD} {st' : Stack}
      {up' : upper.Transports M UX Bf Rn Rw Ow UM UP UR UAD} (frame : Slice U8) :
      s.stack.link.medium = .Ip →
      Stack.deliver_frame_ip (transportsUpper tmem umem) s.stack s.up frame = ok (st', up') →
      Call tmem umem s ⟨st', up'⟩ (.took false frame)
  /-- A received frame on Ethernet (`net` calls it only on an Ethernet link,
  `poll_medium::<false>`). -/
  | deliverEth {s : State M Bf Rn Rw Ow UX UM UP UR UAD} {st' : Stack}
      {up' : upper.Transports M UX Bf Rn Rw Ow UM UP UR UAD} (frame : Slice U8) :
      s.stack.link.medium = .Ethernet →
      Stack.deliver_frame_eth (transportsUpper tmem umem) s.stack s.up frame = ok (st', up') →
      Call tmem umem s ⟨st', up'⟩ (.took true frame)
  /-- The link's and IP's timers at the stack's time. -/
  | maintenance {s : State M Bf Rn Rw Ow UX UM UP UR UAD} {st' : Stack} :
      Stack.poll_maintenance_now s.stack = ok st' →
      Call tmem umem s { s with stack := st' } .quiet
  /-- `sync6` when the IPv6 configuration has not moved. -/
  | sync6Same {s : State M Bf Rn Rw Ow UX UM UP UR UAD} {st' : Stack} :
      Stack.sync6 s.stack = ok (false, st') → Call tmem umem s { s with stack := st' } .quiet
  /-- The link's own output planned, whatever the answer. -/
  | link {s : State M Bf Rn Rw Ow UX UM UP UR UAD} {plan : Option tx.LinkPlan} {st' : Stack} :
      tx.Stack.prepare_link s.stack = ok (plan, st') →
      Call tmem umem s { s with stack := st' } .quiet
  /-- The link's own output planned and written. -/
  | linkEmit {s : State M Bf Rn Rw Ow UX UM UP UR UAD} {st₁ st' : Stack} {plan : tx.LinkPlan}
      {out out' : Slice U8} :
      tx.Stack.prepare_link s.stack = ok (some plan, st₁) → out.length = plan.frame_len.val →
      tx.Stack.emit_link st₁ plan out = ok (st', out') →
      Call tmem umem s { s with stack := st' } (.wrote out')
  /-- IP's own output planned, whatever the answer. -/
  | ip {s : State M Bf Rn Rw Ow UX UM UP UR UAD} {step : Option tx.IpStep} {st' : Stack} :
      tx.Stack.prepare_ip s.stack = ok (step, st') →
      Call tmem umem s { s with stack := st' } .quiet
  /-- IP's own output planned and written. -/
  | ipEmit {s : State M Bf Rn Rw Ow UX UM UP UR UAD} {st₁ st' : Stack} {plan : tx.IpOnlyPlan}
      {out out' : Slice U8} :
      tx.Stack.prepare_ip s.stack = ok (some (.Emit plan), st₁) → out.length = plan.frame_len.val →
      tx.Stack.emit_ip st₁ plan out = ok (st', out') →
      Call tmem umem s { s with stack := st' } (.wrote out')
  /-- TCP's output on the IP medium planned, whatever the answer. -/
  | tcpIp {s : State M Bf Rn Rw Ow UX UM UP UR UAD} {step : tx.TcpIpStep} {st' : Stack}
      {tcp' : fictionet_layer_tcp.Tcp M Bf Rn Rw Ow} :
      tx.Stack.prepare_tcp_ip tmem s.stack s.up.tcp = ok (step, st', tcp') →
      Call tmem umem s ⟨st', { s.up with tcp := tcp' }⟩ .quiet
  /-- TCP's output on the IP medium planned and written. -/
  | tcpIpEmit {s : State M Bf Rn Rw Ow UX UM UP UR UAD} {st₁ st' : Stack}
      {tcp₁ tcp' : fictionet_layer_tcp.Tcp M Bf Rn Rw Ow} {plan : tx.IpPlan} {out out' : Slice U8} :
      tx.Stack.prepare_tcp_ip tmem s.stack s.up.tcp = ok (.Emit plan, st₁, tcp₁) →
      out.length = plan.total.val →
      tx.Stack.emit_tcp_ip tmem st₁ tcp₁ plan out = ok (st', tcp', out') →
      Call tmem umem s ⟨st', { s.up with tcp := tcp' }⟩ (.wrote out')
  /-- TCP's output on Ethernet planned, whatever the answer. -/
  | tcpEth {s : State M Bf Rn Rw Ow UX UM UP UR UAD} {step : tx.TcpEthStep} {st' : Stack}
      {tcp' : fictionet_layer_tcp.Tcp M Bf Rn Rw Ow} :
      tx.Stack.prepare_tcp_eth tmem s.stack s.up.tcp = ok (step, st', tcp') →
      Call tmem umem s ⟨st', { s.up with tcp := tcp' }⟩ .quiet
  /-- TCP's output on Ethernet planned and written. -/
  | tcpEthEmit {s : State M Bf Rn Rw Ow UX UM UP UR UAD} {st₁ st' : Stack}
      {tcp₁ tcp' : fictionet_layer_tcp.Tcp M Bf Rn Rw Ow} {plan : tx.EthPlan} {out out' : Slice U8} :
      tx.Stack.prepare_tcp_eth tmem s.stack s.up.tcp = ok (.Emit plan, st₁, tcp₁) →
      out.length = plan.frame_len.val →
      tx.Stack.emit_tcp_eth tmem st₁ tcp₁ plan out = ok (st', tcp', out') →
      Call tmem umem s ⟨st', { s.up with tcp := tcp' }⟩ (.wrote out')
  /-- UDP's output on the IP medium planned, whatever the answer. -/
  | udpIp {s : State M Bf Rn Rw Ow UX UM UP UR UAD} {step : tx.UdpIpStep} {st' : Stack}
      {udp' : fictionet_layer_udp.Udp UX UM UP UR UAD} :
      tx.Stack.prepare_udp_ip umem s.stack s.up.udp = ok (step, st', udp') →
      Call tmem umem s ⟨st', { s.up with udp := udp' }⟩ .quiet
  /-- UDP's output on the IP medium planned and written (`net` writes it
  only on a bare IP link). -/
  | udpIpEmit {s : State M Bf Rn Rw Ow UX UM UP UR UAD} {st₁ st' : Stack}
      {udp₁ udp' : fictionet_layer_udp.Udp UX UM UP UR UAD} {plan : tx.IpPlan} {out out' : Slice U8} :
      s.stack.link.medium = .Ip →
      tx.Stack.prepare_udp_ip umem s.stack s.up.udp = ok (.Emit plan, st₁, udp₁) →
      out.length = plan.total.val →
      tx.Stack.emit_udp_ip umem st₁ udp₁ plan out = ok (st', udp', out') →
      Call tmem umem s ⟨st', { s.up with udp := udp' }⟩ (.wrote out')
  /-- UDP's output on Ethernet planned, whatever the answer. -/
  | udpEth {s : State M Bf Rn Rw Ow UX UM UP UR UAD} {step : tx.UdpEthStep} {st' : Stack}
      {udp' : fictionet_layer_udp.Udp UX UM UP UR UAD} :
      tx.Stack.prepare_udp_eth umem s.stack s.up.udp = ok (step, st', udp') →
      Call tmem umem s ⟨st', { s.up with udp := udp' }⟩ .quiet
  /-- UDP's output on Ethernet planned and written (`net` writes it only on
  an Ethernet link). -/
  | udpEthEmit {s : State M Bf Rn Rw Ow UX UM UP UR UAD} {st₁ st' : Stack}
      {udp₁ udp' : fictionet_layer_udp.Udp UX UM UP UR UAD} {plan : tx.EthPlan} {out out' : Slice U8} :
      s.stack.link.medium = .Ethernet →
      tx.Stack.prepare_udp_eth umem s.stack s.up.udp = ok (.Emit plan, st₁, udp₁) →
      out.length = plan.frame_len.val →
      tx.Stack.emit_udp_eth umem st₁ udp₁ plan out = ok (st', udp', out') →
      Call tmem umem s ⟨st', { s.up with udp := udp' }⟩ (.wrote out')
  /-- One `pull` of UDP at the stack's time: a SEND error owed handed up. -/
  | udpErrors {s : State M Bf Rn Rw Ow UX UM UP UR UAD}
      {p : fictionet_core.layer.Pulled (fictionet_interface_datagrams_with_ports.FromUdp Usize (Slice U8)
        fictionet_interface_datagrams.IcmpMessage)}
      {udp' : fictionet_layer_udp.Udp UX UM UP UR UAD} :
      (udpTakes umem).pull s.up.udp s.stack.last_now = ok (p, udp') →
      Call tmem umem s { s with up := { s.up with udp := udp' } } .quiet
  /-- A socket call on the TCP host, its SEND and RECEIVE in place. -/
  | tcpCall {s : State M Bf Rn Rw Ow UX UM UP UR UAD}
      {q : fictionet_interface_streams.tcp.TcpHostCall × Slice U8}
      {x : fictionet_interface_streams.tcp.TcpHostAnswer × List U8}
      {tcp' : fictionet_layer_tcp.Tcp M Bf Rn Rw Ow} :
      TcpProtoSpec.HostCalls.inPlaceCall tmem s.up.tcp s.stack.last_now q = ok (x, tcp') →
      Call tmem umem s { s with up := { s.up with tcp := tcp' } } .quiet
  /-- A socket call on the UDP host. -/
  | udpCall {s : State M Bf Rn Rw Ow UX UM UP UR UAD}
      {q : fictionet_interface_datagrams_with_ports.ToUdp Usize (Slice U8)} {out out' : Slice U8}
      {x : Option (fictionet_interface_datagrams_with_ports.FromUdp Usize Usize
        fictionet_interface_datagrams.IcmpMessage)}
      {udp' : fictionet_layer_udp.Udp UX UM UP UR UAD} :
      fictionet_layer_udp.Udp.call umem s.up.udp s.stack.last_now q out = ok (x, udp', out') →
      Call tmem umem s { s with up := { s.up with udp := udp' } } .quiet
  /-- A connection row seated in the TCP host. -/
  | seat {s : State M Bf Rn Rw Ow UX UM UP UR UAD} {place : Usize}
      {row : fictionet_layer_tcp.conn.Conn Bf Rn}
      {r : core.result.Result Unit (fictionet_layer_tcp.conn.Conn Bf Rn)}
      {tcp' : fictionet_layer_tcp.Tcp M Bf Rn Rw Ow} :
      fictionet_layer_tcp.Tcp.seat tmem s.up.tcp place row = ok (r, tcp') →
      Call tmem umem s { s with up := { s.up with tcp := tcp' } } .quiet
  /-- A connection row taken out of the TCP host. -/
  | unseat {s : State M Bf Rn Rw Ow UX UM UP UR UAD} {place : Usize}
      {r : Option (fictionet_layer_tcp.conn.Conn Bf Rn)} {tcp' : fictionet_layer_tcp.Tcp M Bf Rn Rw Ow} :
      fictionet_layer_tcp.Tcp.unseat tmem s.up.tcp place = ok (r, tcp') →
      Call tmem umem s { s with up := { s.up with tcp := tcp' } } .quiet

end StackDriven
