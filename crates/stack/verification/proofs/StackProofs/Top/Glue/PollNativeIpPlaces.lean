import StackProofs.Top.Glue.PollNativeIpCompletes
import StackProofs.Top.Glue.PollNativeIpOp

/-! The literal hosts inside a native call on IP at which its owed messages are read or written.
Each is computed from the host the call found by the native steps before it, in their order. So
each place is one host of that very call, and no other host can stand for it. -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open fictionet_layer_ip fictionet_stack
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {im : IpMemory}

/-- The clocks one native call can act at: the one it was given and the one the host had when
it began, each also as `call_time` cuts it. -/
def IpCallClock (asked start clock : U64) : Prop :=
  clock = asked ∨ clock = start ∨ clock.val = min asked.val (U64.max - 1) ∨ clock.val = min start.val (U64.max - 1)

/-- The clocks of a call. -/
abbrev IpCallAt.clock (call : IpCallAt im) : U64 → Prop := IpCallClock call.now call.before.host.now

/-- The IP layer at which `v4::arrive` starts: the clock was set when the host has IPv4 routes. -/
def Entered4 (call : IpCallAt im) (now : U64) (ip : StackEffect.StackIp im) : Prop :=
  fictionet_core.layer.call_time call.now = ok now ∧ ∃ host,
    (if (call.before.host.routes4_len != 0#usize) = true then Host.set_now (ipMem im) call.before.host now
      else ok call.before.host) = ok host ∧ ip = { call.before with host := host }

/-- The messages that outgrew their path are dropped when `full` says that the ring stands in the
way. The call goes on only when it stands in the way no more. -/
def Settled (full : StackDifftest.StackHost im → Prop) (host : StackDifftest.StackHost im) (now : U64)
    (settled : StackDifftest.StackHost im) : Prop :=
  (full host ∧ Host.settle_owed (ipMem im) host now = ok settled ∧ ¬ full settled) ∨
    (¬ full host ∧ settled = host)

/-- The clock of `v4::icmp`: a tick, and exactly that clock when the host has IPv4 routes. -/
def Clocked4 (host : StackDifftest.StackHost im) (now : U64) (ready : StackDifftest.StackHost im) : Prop :=
  ∃ clock moved, Host.tick (ipMem im) host now = ok (clock, moved) ∧
    (if (moved.routes4_len != 0#usize) = true then Host.set_now (ipMem im) moved clock else ok moved) = ok ready

/-- The host at which `v4::icmp` reads a Redirect: the call entered IPv4, and the clock has moved. -/
def ReadyRedirect4 (call : IpCallAt im) (ready : StackDifftest.StackHost im) : Prop :=
  ∃ now entered, Entered4 call now entered ∧ Clocked4 entered.host now ready

/-- An ICMP message of an IPv4 datagram for this host: its octets, whole and with a good checksum. -/
def Message4 (header : fictionet_proto_ip.ipv4.Header) (unit message : Slice U8) : Prop :=
  header.protocol = v4.ICMP ∧
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) unit
      { start := header.header_len, «end» := header.total_len } = ok message ∧
    8 ≤ message.length ∧ fictionet_codec.checksum.internet message = ok 0#u16

/-- The Redirect that this very call learns from, with the host it finds: decoded from the
datagram that arrived, or from the one that the arriving fragment completed, read from its slot.
`sender` is that datagram's source, and `message` its ICMP message. -/
inductive Redirected (call : IpCallAt im) : StackDifftest.StackHost im → U32 → Slice U8 → Prop
  | whole {packet message : Slice U8} {link : fictionet_interface_packets.LinkCast} {answer : _}
      {header : fictionet_proto_ip.ipv4.Header} {cast : v4.Cast4} {ready : StackDifftest.StackHost im}
      {now : U64} {entered : StackEffect.StackIp im}
      (op : call.op = .arrive (.Packet (.Ipv4 packet link)) answer) (enters : Entered4 call now entered)
      (decoded : v4.taken_ingress packet = ok (some header))
      (addressed : v4.Host.addressed4 (ipMem im) entered.host header.source header.destination link = ok cast)
      (ours : cast ≠ .Not) (unbroken : v4.is_fragment header = ok false)
      (reads : Message4 header packet message) (kind : Slice.index_usize message 0#usize = ok 5#u8)
      (place : ReadyRedirect4 call ready) : Redirected call ready header.source message
  | completed {packet unit message : Slice U8} {link : fictionet_interface_packets.LinkCast} {answer : _}
      {first header : fictionet_proto_ip.ipv4.Header} {cast arrived : v4.Cast4} {now : U64}
      {middle : StackEffect.StackIp im} {slot : Usize} {found : _} {entered : StackEffect.StackIp im}
      (op : call.op = .arrive (.Packet (.Ipv4 packet link)) answer)
      (opened : v4.taken_ingress packet = ok (some first))
      (reached : v4.Host.addressed4 (ipMem im) entered.host first.source first.destination link = ok arrived)
      (here : arrived ≠ .Not) (fragment : v4.is_fragment first = ok true)
      (enters : Entered4 call now entered)
      (completes : Completes4 entered middle now link packet slot) (joins : Unit4 middle.reasm slot unit)
      (kept : reasm.Reassembly.slot (ipMem im) middle.reasm slot = ok found)
      (untaken : v4.held (ipMem im) middle.host found.cast unit = ok none)
      (decoded : v4.taken unit = ok (some header))
      (addressed : v4.Host.addressed4 (ipMem im) middle.host header.source header.destination found.cast = ok cast)
      (ours : cast ≠ .Not) (reads : Message4 header unit message)
      (kind : Slice.index_usize message 0#usize = ok 5#u8) : Redirected call middle.host header.source message

end StackGlue.Poll
