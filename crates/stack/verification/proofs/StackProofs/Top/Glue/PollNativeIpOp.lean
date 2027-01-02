import FictionetLayerIp.Groups.Host_wrap_inside
import StackProofs.Acceptance.OnMemory
import StackProofs.Effect.SetReassemblyTimeout
import StackProofs.Effect.Stack.DrainNotice
import StackProofs.Effect.Tx.InsideRun
import StackProofs.Effect.Tx.LinkIpChain
import StackProofs.Lemmas.HeadlineBridges
import StackProofs.Lemmas.StackMemory
import StackProofs.Top.Driven.Seams

/-! The native operations on the stack's IP layer, each with what it was given and what it
answered. A run of the stack is, for IP, an ordered list of them. -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open fictionet_core fictionet_interface_datagrams fictionet_interface_packets
open fictionet_layer_ip fictionet_stack
open StackDriven (ipTakes)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

/-- What an arrival hands up. -/
abbrev IpArrivalAnswer := layer.Arrival (Up (Datagram (Slice U8)) (Errored (Slice U8))) Taken

/-- A transport's refusal of what IP handed up. -/
abbrev IpRefusal := layer.PairRefusal (Up (Datagram (Slice U8)) (Errored (Slice U8)))
  (PortUnreachable (Datagram (Slice U8)))

/-- One native operation on IP: its inputs and its answer. -/
inductive IpOp where
  | arrive (below : ToIp (Slice U8)) (answer : IpArrivalAnswer)
  | refused (why : IpRefusal)
  | pull (answer : layer.Pulled (Up (Datagram (Slice U8)) (Errored (Slice U8))))
  | release (why : Option (Option Refused))
  | header (request : IpSend U32 fictionet_interface_datagrams.Leading) (answer : layer.Sending (Frame U32) SendRefusal)
  | wrap (request : IpSend U32 fictionet_interface_datagrams.Leading) (room written : Slice U8)
  | want (request : IpSend U32 fictionet_interface_datagrams.Leading)
  | prepare (found : Option (layer.Header (Frame U32)))
  | emit (room written : Slice U8)
  | unsent (why : SendRefusal)
  | deferred
  | deferredFor (retry : layer.Retry)
  | takeFailed6 (answer : Option U128)
  | lowerProgress
  | unblocked
  /-- What IP owes the host itself is settled, at the head of a phase of egress. -/
  | settles
  /-- IP's clock moves and the owed messages that no longer fit are dropped, before the transports' turn between two frames of
  the layers below. -/
  | clocks
  /-- A transport's unit, given behind the header's place in `room`, stays inside the host, in the packet `written`. -/
  | crosses (request : IpSend U32 fictionet_interface_datagrams.Leading) (room written : Slice U8)
  | pathTooBig (lesson : TooBig)
  | pathMtuClock
  | acquiring (enabled : Bool)
  | configure (v4 : Array Cidr4 8#usize) (n4 : Usize) (v6 : Array Cidr6 8#usize) (n6 : Usize)
      (routing : fictionet_layer_ip.given.Routing) (accepted : Bool)
  | setAnyIp (on : Bool)
  | setLoopback (on : Bool)
  | setReassembly (time : U64) (accepted : Bool)
  | join4 (group : U32) (joined : Bool)
  | leave4 (group : U32) (left : Bool)
  | join6 (group : U128) (joined : Bool)
  | leave6 (group : U128) (left : Bool)

variable {im : IpMemory}

/-- `IpNativeCall op now ip after`: the literal native call `op`, given the clock `now`, took the
IP layer from `ip` to `after`. The stack's own setters have no clock of their own; they act at the
stack's last one. -/
inductive IpNativeCall : IpOp → U64 → StackEffect.StackIp im → StackEffect.StackIp im → Prop
  | arrive {now ip after below answer} (run : (ipTakes im).arrive ip now below = ok (answer, after)) :
      IpNativeCall (.arrive below answer) now ip after
  | refused {now ip after why} (run : (ipTakes im).refused ip now why = ok after) :
      IpNativeCall (.refused why) now ip after
  | pull {now ip after answer} (run : (ipTakes im).pull ip now = ok (answer, after)) :
      IpNativeCall (.pull answer) now ip after
  | release {now ip after why} (run : (ipTakes im).HoldsInst.release ip now why = ok after) :
      IpNativeCall (.release why) now ip after
  | header {now ip after request answer}
      (run : (ipTakes im).LayerInst.header ip request = ok (answer, after)) :
      IpNativeCall (.header request answer) now ip after
  | wrap {now ip after request room written}
      (run : (ipTakes im).LayerInst.wrap ip now request room = ok (after, written)) :
      IpNativeCall (.wrap request room written) now ip after
  | want {now ip after request} (run : (ipTakes im).LayerInst.want ip now request = ok after) :
      IpNativeCall (.want request) now ip after
  | prepare {now ip after found} (run : (ipTakes im).LayerInst.prepare ip now = ok (found, after)) :
      IpNativeCall (.prepare found) now ip after
  | emit {now ip after found room written}
      (front : Host.front (StackEffect.Tx.ipMem im) ip.host = ok (some found))
      (size : room.length = found.len.val)
      (run : (ipTakes im).LayerInst.emit ip now room = ok (after, written)) :
      IpNativeCall (.emit room written) now ip after
  | unsent {now ip after why} (run : (ipTakes im).LayerInst.unsent ip now why = ok after) :
      IpNativeCall (.unsent why) now ip after
  | deferred {now ip after} (run : (ipTakes im).LayerInst.deferred ip now = ok after) :
      IpNativeCall .deferred now ip after
  | deferredFor {now ip after retry}
      (run : (ipTakes im).LayerInst.deferred_for ip now retry = ok after) :
      IpNativeCall (.deferredFor retry) now ip after
  | takeFailed6 {now ip after answer}
      (run : (ipTakes im).LayerInst.take_failed_v6 ip = ok (answer, after)) :
      IpNativeCall (.takeFailed6 answer) now ip after
  | lowerProgress {now ip after} (run : (ipTakes im).LayerInst.lower_progress ip = ok after) :
      IpNativeCall .lowerProgress now ip after
  | unblocked {now ip after} (run : (ipTakes im).LayerInst.unblocked ip = ok after) :
      IpNativeCall .unblocked now ip after
  /-- The stack's own calls on IP at the head of a phase, taken as one: none when nothing is due. -/
  | settles {lm : _root_.Link.Calls.LinkMemory} {U : Type} {above : Upper U} {before after : stackOn! lm im} {upper upper' : U}
      (run : StackEffect.Tx.settleDue above before upper = ok (after, upper')) :
      IpNativeCall .settles before.last_now before.ip after.ip
  | clocks {now : U64} {ip : StackEffect.StackIp im} {ticked settled : StackDifftest.StackHost im}
      (ticks : Host.set_now (StackEffect.Tx.ipMem im) ip.host now = ok ticked)
      (drops : Host.settle_owed (StackEffect.Tx.ipMem im) ticked now = ok settled) :
      IpNativeCall .clocks now ip { ip with host := settled }
  /-- IP wraps the unit and takes the packet in, and then takes in what it owes the host itself for it. These are one
  call here: what IP is after them depends on the sockets between them. -/
  | crosses {U : Type} {above : Upper U} {now ip after request room written wrapped memory} {upper upper' : U}
      (wraps : Host.wrap_inside (StackEffect.Tx.ipMem im) ip.host now request room = ok (wrapped, written))
      (inside : StackEffect.Tx.InsideRun above now
        ({ ip with host := wrapped, reasm := { ip.reasm with memory := memory } }, upper) (after, upper')) :
      IpNativeCall (.crosses request room written) now ip after
  | pathTooBig {now ip after lesson}
      (run : Ip.path_too_big (StackEffect.Tx.ipMem im) ip now lesson = ok after) :
      IpNativeCall (.pathTooBig lesson) now ip after
  /-- The stack's own call, when a drain finds nothing to do. -/
  | pathMtuClock {now : U64} {ip : StackEffect.StackIp im} {host : StackDifftest.StackHost im}
      (run : Host.path_mtu_clock (StackEffect.Tx.ipMem im) ip.host now = ok host) :
      IpNativeCall .pathMtuClock now ip { ip with host := host }
  | acquiring {now ip after enabled}
      (run : Ip.set_acquiring4 (StackEffect.Tx.ipMem im) ip enabled = ok after) :
      IpNativeCall (.acquiring enabled) now ip after
  | configure {lm : _root_.Link.Calls.LinkMemory} {before after : stackOn! lm im} {v4 n4 v6 n6 routing accepted}
      (run : Stack.configure lm.mem im.mem before v4 n4 v6 n6 routing = ok (accepted, after)) :
      IpNativeCall (.configure v4 n4 v6 n6 routing accepted) before.last_now before.ip after.ip
  | setAnyIp {lm : _root_.Link.Calls.LinkMemory} {before after : stackOn! lm im} {on}
      (run : Stack.set_any_ip lm.mem im.mem before on = ok after) :
      IpNativeCall (.setAnyIp on) before.last_now before.ip after.ip
  | setLoopback {lm : _root_.Link.Calls.LinkMemory} {before after : stackOn! lm im} {on}
      (run : Stack.set_loopback lm.mem im.mem before on = ok after) :
      IpNativeCall (.setLoopback on) before.last_now before.ip after.ip
  | setReassembly {lm : _root_.Link.Calls.LinkMemory} {before after : stackOn! lm im} {timeout accepted}
      (run : Stack.set_reassembly_timeout lm.mem im.mem before timeout = ok (accepted, after)) :
      IpNativeCall (.setReassembly (StackEffect.millis timeout) accepted) before.last_now before.ip after.ip
  | join4 {lm : _root_.Link.Calls.LinkMemory} {before after : stackOn! lm im} {group joined}
      (run : Stack.join_group4 lm.mem im.mem before group = ok (joined, after)) :
      IpNativeCall (.join4 group joined) before.last_now before.ip after.ip
  | leave4 {lm : _root_.Link.Calls.LinkMemory} {before after : stackOn! lm im} {group left}
      (run : Stack.leave_group4 lm.mem im.mem before group = ok (left, after)) :
      IpNativeCall (.leave4 group left) before.last_now before.ip after.ip
  | join6 {lm : _root_.Link.Calls.LinkMemory} {before after : stackOn! lm im} {group joined}
      (run : Stack.join_group6 lm.mem im.mem before group = ok (joined, after)) :
      IpNativeCall (.join6 group joined) before.last_now before.ip after.ip
  | leave6 {lm : _root_.Link.Calls.LinkMemory} {before after : stackOn! lm im} {group left}
      (run : Stack.leave_group6 lm.mem im.mem before group = ok (left, after)) :
      IpNativeCall (.leave6 group left) before.last_now before.ip after.ip

/-- One native call of a run: the operation, the clock it was given, and the IP layer before and
after it. -/
structure IpCallAt (im : IpMemory) where
  op : IpOp
  now : U64
  before : StackEffect.StackIp im
  after : StackEffect.StackIp im

end StackGlue.Poll
