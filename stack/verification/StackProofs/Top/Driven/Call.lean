import StackProofs.Lemmas.StackMemory
import FictionetStack
import FictionetLayerUdp
import RfcFormTcpInPlace

/-! # The calls `net` makes on the stack: `StackDriven.Call`

`net` drives `fictionet-stack` through its fused entrances, not through
core's `Chain` and `Pair` (`net/src/iface.rs`). `State` is the stack and the
translated upper it is driven with, `Transports` (the TCP and UDP hosts);
`Call s s'` is one call of
`net` that brings `s` to `s'`, moving `m` across the stack's outer sides
(`Moved`: a frame received, the octets of a frame written, or neither):

* `clock`: `advance_time` (`iface.rs:355`), `Stack::advance_clock`;
* `deliver`, `deliverIp`, `deliverEth`: a received frame (`iface.rs:447`,
  `:478`, `:1091`, `:1147-1149`), `deliverIp` on a bare IP link and
  `deliverEth` on Ethernet only, as `net` calls them;
* `maintenance`: `poll_maintenance_now` with the transports (`pull_phase`,
  `:455`), which pulls what the link owes up and tells the upper;
  `maintenanceWith`: the same entrance with another upper whose state the
  facade drops (`poll_maintenance`, `:490`, with `NoTransports`);
* `sync6Same`: `sync6` when the link's Neighbor Discovery has not moved
  (`:448` and the rest); a change of IPv6 configuration is Stage B;
* `lower`, `lowerEmit`: the link's own output, else IP's own
  (`Stack::prepare_lower`, `Stack::emit_lower`; `lower_step`, `:578-596`);
* `tcpIp`, `tcpIpEmit`, `tcpEth`, `tcpEthEmit`: TCP's outputs (`:917-965`);
* `udpIp`, `udpIpEmit`, `udpEth`, `udpEthEmit`: UDP's (`drain_udp_tx_body`);
* `udpErrors`: one `pull` of `drain_udp_send_errors` (`:2710`);
* `tcpCall`, `udpCall`: a socket call on either host;
* `seat`, `unseat`: `Tcp::seat`, `Tcp::unseat`.

A prepare alone is a call (`lower`, `tcpIp` and the rest, whatever it
answers), as core's `OneCall.prepare` is: `net` prepares and stops without
emitting when the device has no transmit buffer (`lower_send`, `:593`, and
the transports' turns). A prepare followed by its emit, on a buffer of the
planned length, is one call (`lowerEmit` and the rest), as `OneCall.emit`
pairs them.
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
abbrev IpState (R MB : Usize) := StackEffect.StackIp R MB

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

variable {R MB : Usize}
variable {M Bf Rn Rw Ow UX UM UP UR UAD : Type}

/-- The stack and the transports the facade drives it with. -/
structure State (R MB : Usize) (M Bf Rn Rw Ow UX UM UP UR UAD : Type) where
  /-- The stack: link, IP and its own clock and configuration. -/
  stack : Stack R MB
  /-- The translated upper: the TCP and UDP hosts. -/
  up : upper.Transports M UX Bf Rn Rw Ow UM UP UR UAD

/-- The translated `Upper` of `Transports`: a record to TCP or UDP by its
protocol number. -/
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
    State R MB M Bf Rn Rw Ow UX UM UP UR UAD → State R MB M Bf Rn Rw Ow UX UM UP UR UAD → Moved → Prop
  /-- `advance_time`: the stack's clock. -/
  | clock {s : State R MB M Bf Rn Rw Ow UX UM UP UR UAD} {now : U64} {st' : Stack R MB} (raw : U64) :
      Stack.advance_clock s.stack raw = ok (now, st') →
      Call tmem umem s { s with stack := st' } .quiet
  /-- A received frame, by medium. -/
  | deliver {s : State R MB M Bf Rn Rw Ow UX UM UP UR UAD} {st' : Stack R MB}
      {up' : upper.Transports M UX Bf Rn Rw Ow UM UP UR UAD} (frame : Slice U8) :
      Stack.deliver_frame (transportsUpper tmem umem) s.stack s.up frame = ok (st', up') →
      Call tmem umem s ⟨st', up'⟩ (.took (isEthernet s.stack.link.medium) frame)
  /-- A received frame on the IP medium (`net` calls it only on a bare IP
  link, `poll_medium::<true>`). -/
  | deliverIp {s : State R MB M Bf Rn Rw Ow UX UM UP UR UAD} {st' : Stack R MB}
      {up' : upper.Transports M UX Bf Rn Rw Ow UM UP UR UAD} (frame : Slice U8) :
      s.stack.link.medium = .Ip →
      Stack.deliver_frame_ip (transportsUpper tmem umem) s.stack s.up frame = ok (st', up') →
      Call tmem umem s ⟨st', up'⟩ (.took false frame)
  /-- A received frame on Ethernet (`net` calls it only on an Ethernet link,
  `poll_medium::<false>`). -/
  | deliverEth {s : State R MB M Bf Rn Rw Ow UX UM UP UR UAD} {st' : Stack R MB}
      {up' : upper.Transports M UX Bf Rn Rw Ow UM UP UR UAD} (frame : Slice U8) :
      s.stack.link.medium = .Ethernet →
      Stack.deliver_frame_eth (transportsUpper tmem umem) s.stack s.up frame = ok (st', up') →
      Call tmem umem s ⟨st', up'⟩ (.took true frame)
  /-- What the link owes up pulled at the stack's time, the transports told. -/
  | maintenance {s : State R MB M Bf Rn Rw Ow UX UM UP UR UAD} {changed : Bool} {st' : Stack R MB}
      {up' : upper.Transports M UX Bf Rn Rw Ow UM UP UR UAD} :
      Stack.poll_maintenance_now (transportsUpper tmem umem) s.stack s.up = ok (changed, st', up') →
      Call tmem umem s ⟨st', up'⟩ .quiet
  /-- The same pull with another upper, whose state the facade drops. -/
  | maintenanceWith {s : State R MB M Bf Rn Rw Ow UX UM UP UR UAD} {U : Type} (UpperInst : Upper U)
      {u u' : U} {changed : Bool} {st' : Stack R MB} :
      Stack.poll_maintenance_now UpperInst s.stack u = ok (changed, st', u') →
      Call tmem umem s { s with stack := st' } .quiet
  /-- `sync6` when the IPv6 configuration has not moved. -/
  | sync6Same {s : State R MB M Bf Rn Rw Ow UX UM UP UR UAD} {st' : Stack R MB} :
      Stack.sync6 s.stack = ok (false, st') → Call tmem umem s { s with stack := st' } .quiet
  /-- The link's own output, else IP's own, planned, whatever the answer. -/
  | lower {s : State R MB M Bf Rn Rw Ow UX UM UP UR UAD} {step : Option tx.LowerStep} {st' : Stack R MB} :
      tx.Stack.prepare_lower s.stack = ok (step, st') →
      Call tmem umem s { s with stack := st' } .quiet
  /-- The link's or IP's own output planned and written. -/
  | lowerEmit {s : State R MB M Bf Rn Rw Ow UX UM UP UR UAD} {st₁ st' : Stack R MB} {step : tx.LowerStep}
      {len : Usize} {out out' : Slice U8} :
      tx.Stack.prepare_lower s.stack = ok (some step, st₁) →
      tx.LowerStep.frame_len step = ok len → out.length = len.val →
      tx.Stack.emit_lower st₁ step out = ok (st', out') →
      Call tmem umem s { s with stack := st' } (.wrote out')
  /-- TCP's output on the IP medium planned, whatever the answer. -/
  | tcpIp {s : State R MB M Bf Rn Rw Ow UX UM UP UR UAD} {step : tx.TcpIpStep} {st' : Stack R MB}
      {tcp' : fictionet_layer_tcp.Tcp M Bf Rn Rw Ow} :
      tx.Stack.prepare_tcp_ip tmem s.stack s.up.tcp = ok (step, st', tcp') →
      Call tmem umem s ⟨st', { s.up with tcp := tcp' }⟩ .quiet
  /-- TCP's output on the IP medium planned and written. -/
  | tcpIpEmit {s : State R MB M Bf Rn Rw Ow UX UM UP UR UAD} {st₁ st' : Stack R MB}
      {tcp₁ tcp' : fictionet_layer_tcp.Tcp M Bf Rn Rw Ow} {plan : tx.IpPlan} {out out' : Slice U8} :
      tx.Stack.prepare_tcp_ip tmem s.stack s.up.tcp = ok (.Emit plan, st₁, tcp₁) →
      out.length = plan.total.val →
      tx.Stack.emit_tcp_ip tmem st₁ tcp₁ plan out = ok (st', tcp', out') →
      Call tmem umem s ⟨st', { s.up with tcp := tcp' }⟩ (.wrote out')
  /-- TCP's output on Ethernet planned, whatever the answer. -/
  | tcpEth {s : State R MB M Bf Rn Rw Ow UX UM UP UR UAD} {step : tx.TcpEthStep} {st' : Stack R MB}
      {tcp' : fictionet_layer_tcp.Tcp M Bf Rn Rw Ow} :
      tx.Stack.prepare_tcp_eth tmem s.stack s.up.tcp = ok (step, st', tcp') →
      Call tmem umem s ⟨st', { s.up with tcp := tcp' }⟩ .quiet
  /-- TCP's output on Ethernet planned and written. -/
  | tcpEthEmit {s : State R MB M Bf Rn Rw Ow UX UM UP UR UAD} {st₁ st' : Stack R MB}
      {tcp₁ tcp' : fictionet_layer_tcp.Tcp M Bf Rn Rw Ow} {plan : tx.EthPlan} {out out' : Slice U8} :
      tx.Stack.prepare_tcp_eth tmem s.stack s.up.tcp = ok (.Emit plan, st₁, tcp₁) →
      out.length = plan.frame_len.val →
      tx.Stack.emit_tcp_eth tmem st₁ tcp₁ plan out = ok (st', tcp', out') →
      Call tmem umem s ⟨st', { s.up with tcp := tcp' }⟩ (.wrote out')
  /-- UDP's output on the IP medium planned, whatever the answer. -/
  | udpIp {s : State R MB M Bf Rn Rw Ow UX UM UP UR UAD} {step : tx.UdpIpStep} {st' : Stack R MB}
      {udp' : fictionet_layer_udp.Udp UX UM UP UR UAD} :
      tx.Stack.prepare_udp_ip umem s.stack s.up.udp = ok (step, st', udp') →
      Call tmem umem s ⟨st', { s.up with udp := udp' }⟩ .quiet
  /-- UDP's output on the IP medium planned and written (`net` writes it
  only on a bare IP link). -/
  | udpIpEmit {s : State R MB M Bf Rn Rw Ow UX UM UP UR UAD} {st₁ st' : Stack R MB}
      {udp₁ udp' : fictionet_layer_udp.Udp UX UM UP UR UAD} {plan : tx.IpPlan} {out out' : Slice U8} :
      s.stack.link.medium = .Ip →
      tx.Stack.prepare_udp_ip umem s.stack s.up.udp = ok (.Emit plan, st₁, udp₁) →
      out.length = plan.total.val →
      tx.Stack.emit_udp_ip umem st₁ udp₁ plan out = ok (st', udp', out') →
      Call tmem umem s ⟨st', { s.up with udp := udp' }⟩ (.wrote out')
  /-- UDP's output on Ethernet planned, whatever the answer. -/
  | udpEth {s : State R MB M Bf Rn Rw Ow UX UM UP UR UAD} {step : tx.UdpEthStep} {st' : Stack R MB}
      {udp' : fictionet_layer_udp.Udp UX UM UP UR UAD} :
      tx.Stack.prepare_udp_eth umem s.stack s.up.udp = ok (step, st', udp') →
      Call tmem umem s ⟨st', { s.up with udp := udp' }⟩ .quiet
  /-- UDP's output on Ethernet planned and written (`net` writes it only on
  an Ethernet link). -/
  | udpEthEmit {s : State R MB M Bf Rn Rw Ow UX UM UP UR UAD} {st₁ st' : Stack R MB}
      {udp₁ udp' : fictionet_layer_udp.Udp UX UM UP UR UAD} {plan : tx.EthPlan} {out out' : Slice U8} :
      s.stack.link.medium = .Ethernet →
      tx.Stack.prepare_udp_eth umem s.stack s.up.udp = ok (.Emit plan, st₁, udp₁) →
      out.length = plan.frame_len.val →
      tx.Stack.emit_udp_eth umem st₁ udp₁ plan out = ok (st', udp', out') →
      Call tmem umem s ⟨st', { s.up with udp := udp' }⟩ (.wrote out')
  /-- One `pull` of UDP at the stack's time: a SEND error owed handed up. -/
  | udpErrors {s : State R MB M Bf Rn Rw Ow UX UM UP UR UAD}
      {p : fictionet_core.layer.Pulled (fictionet_interface_datagrams_with_ports.FromUdp Usize (Slice U8)
        fictionet_interface_datagrams.IcmpMessage)}
      {udp' : fictionet_layer_udp.Udp UX UM UP UR UAD} :
      (udpTakes umem).pull s.up.udp s.stack.last_now = ok (p, udp') →
      Call tmem umem s { s with up := { s.up with udp := udp' } } .quiet
  /-- A socket call on the TCP host, its SEND and RECEIVE in place. -/
  | tcpCall {s : State R MB M Bf Rn Rw Ow UX UM UP UR UAD}
      {q : fictionet_interface_streams.tcp.TcpHostCall × Slice U8}
      {x : fictionet_interface_streams.tcp.TcpHostAnswer × List U8}
      {tcp' : fictionet_layer_tcp.Tcp M Bf Rn Rw Ow} :
      TcpProtoSpec.HostCalls.inPlaceCall tmem s.up.tcp s.stack.last_now q = ok (x, tcp') →
      Call tmem umem s { s with up := { s.up with tcp := tcp' } } .quiet
  /-- A socket call on the UDP host. -/
  | udpCall {s : State R MB M Bf Rn Rw Ow UX UM UP UR UAD}
      {q : fictionet_interface_datagrams_with_ports.ToUdp Usize (Slice U8)} {out out' : Slice U8}
      {x : Option (fictionet_interface_datagrams_with_ports.FromUdp Usize Usize
        fictionet_interface_datagrams.IcmpMessage)}
      {udp' : fictionet_layer_udp.Udp UX UM UP UR UAD} :
      fictionet_layer_udp.Udp.call umem s.up.udp s.stack.last_now q out = ok (x, udp', out') →
      Call tmem umem s { s with up := { s.up with udp := udp' } } .quiet
  /-- A connection row seated in the TCP host. -/
  | seat {s : State R MB M Bf Rn Rw Ow UX UM UP UR UAD} {place : Usize}
      {row : fictionet_layer_tcp.conn.Conn Bf Rn}
      {r : core.result.Result Unit (fictionet_layer_tcp.conn.Conn Bf Rn)}
      {tcp' : fictionet_layer_tcp.Tcp M Bf Rn Rw Ow} :
      fictionet_layer_tcp.Tcp.seat tmem s.up.tcp place row = ok (r, tcp') →
      Call tmem umem s { s with up := { s.up with tcp := tcp' } } .quiet
  /-- A connection row taken out of the TCP host. -/
  | unseat {s : State R MB M Bf Rn Rw Ow UX UM UP UR UAD} {place : Usize}
      {r : Option (fictionet_layer_tcp.conn.Conn Bf Rn)} {tcp' : fictionet_layer_tcp.Tcp M Bf Rn Rw Ow} :
      fictionet_layer_tcp.Tcp.unseat tmem s.up.tcp place = ok (r, tcp') →
      Call tmem umem s { s with up := { s.up with tcp := tcp' } } .quiet

end StackDriven
