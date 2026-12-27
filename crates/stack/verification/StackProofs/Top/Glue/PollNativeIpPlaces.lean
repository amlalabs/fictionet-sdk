import StackProofs.Top.Glue.PollNativeIpCompletes
import StackProofs.Top.Glue.PollNativeIpOp

/-! The literal hosts inside a native call on IP at which its owed messages are read or written.
Each is computed from the host the call found by the native steps before it, in their order. So
each place is one host of that very call, and no other host can stand for it. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip fictionet_stack
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- The clocks one native call can act at: the one it was given and the one the host had when
it began, each also as `call_time` cuts it. -/
def IpCallClock (asked start clock : U64) : Prop :=
  clock = asked ∨ clock = start ∨ clock.val = min asked.val (U64.max - 1) ∨ clock.val = min start.val (U64.max - 1)

/-- The clocks of a call. -/
abbrev IpCallAt.clock (call : IpCallAt R MB) : U64 → Prop := IpCallClock call.now call.before.host.now

/-- The IP layer at which `v4::arrive` starts: the clock was set when the host has IPv4 routes. -/
def Entered4 (call : IpCallAt R MB) (now : U64) (ip : StackEffect.StackIp R MB) : Prop :=
  fictionet_core.layer.call_time call.now = ok now ∧ ∃ host,
    (if (call.before.host.routes4_len != 0#usize) = true then Host.set_now (ipMem R MB) call.before.host now
      else ok call.before.host) = ok host ∧ ip = { call.before with host := host }

/-- One call enters IPv4 at one clock and one IP layer. -/
theorem Entered4.one {call : IpCallAt R MB} {now now' : U64} {first second : StackEffect.StackIp R MB}
    (one : Entered4 call now first) (two : Entered4 call now' second) : now' = now ∧ second = first := by
  obtain ⟨asked, host, moved, rfl⟩ := one
  obtain ⟨asked', host', moved', rfl⟩ := two
  cases Library.ok_inj (asked.symm.trans asked')
  cases Library.ok_inj (moved.symm.trans moved')
  exact ⟨rfl, rfl⟩

/-- The messages that outgrew their path are dropped when `full` says that the ring stands in the
way. The call goes on only when it stands in the way no more. -/
def Settled (full : StackDifftest.StackHost R MB → Prop) (host : StackDifftest.StackHost R MB) (now : U64)
    (settled : StackDifftest.StackHost R MB) : Prop :=
  (full host ∧ Host.settle_owed (ipMem R MB) host now = ok settled ∧ ¬ full settled) ∨
    (¬ full host ∧ settled = host)

/-- The clock of `v4::icmp`: a tick, and exactly that clock when the host has IPv4 routes. -/
def Clocked4 (host : StackDifftest.StackHost R MB) (now : U64) (ready : StackDifftest.StackHost R MB) : Prop :=
  ∃ clock moved, Host.tick (ipMem R MB) host now = ok (clock, moved) ∧
    (if (moved.routes4_len != 0#usize) = true then Host.set_now (ipMem R MB) moved clock else ok moved) = ok ready

/-- The host at which `v4::icmp` answers an Echo Request that came whole: the call entered IPv4,
the reply ring has room, and the clock has moved. -/
def Ready4 (call : IpCallAt R MB) (ready : StackDifftest.StackHost R MB) : Prop :=
  ∃ now entered settled, Entered4 call now entered ∧
    Settled (fun host => host.icmp.len >= host.icmp.count) entered.host now settled ∧ Clocked4 settled now ready

/-- The host at which `v4::icmp` reads a Redirect: the call entered IPv4, and the clock has moved. -/
def ReadyRedirect4 (call : IpCallAt R MB) (ready : StackDifftest.StackHost R MB) : Prop :=
  ∃ now entered, Entered4 call now entered ∧ Clocked4 entered.host now ready

theorem ReadyRedirect4.one {call : IpCallAt R MB} {first second : StackDifftest.StackHost R MB}
    (one : ReadyRedirect4 call first) (two : ReadyRedirect4 call second) : first = second := by
  obtain ⟨_, _, a1, _, _, a2, a3⟩ := one
  obtain ⟨_, _, b1, _, _, b2, b3⟩ := two
  obtain ⟨rfl, rfl⟩ := a1.one b1
  cases Library.ok_inj (a2.symm.trans b2)
  exact Library.ok_inj (a3.symm.trans b3)

theorem Ready4.one {call : IpCallAt R MB} {first second : StackDifftest.StackHost R MB}
    (one : Ready4 call first) (two : Ready4 call second) :
    first = second := by
  obtain ⟨_, entered, settled, a1, settles, _, _, a2, a3⟩ := one
  obtain ⟨_, _, other, b1, again, _, _, b2, b3⟩ := two
  obtain ⟨rfl, rfl⟩ := a1.one b1
  have same : settled = other := by
    rcases settles with ⟨full, run, _⟩ | ⟨free, rfl⟩ <;> rcases again with ⟨full', run', _⟩ | ⟨free', rfl⟩
    · exact Library.ok_inj (run.symm.trans run')
    · exact (free' full).elim
    · exact (free full').elim
    · rfl
  subst same
  cases Library.ok_inj (a2.symm.trans b2)
  exact Library.ok_inj (a3.symm.trans b3)

/-- An ICMP message of an IPv4 datagram for this host: its octets, whole and with a good checksum. -/
def Message4 (header : fictionet_proto_ip.ipv4.Header) (unit message : Slice U8) : Prop :=
  header.protocol = v4.ICMP ∧
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) unit
      { start := header.header_len, «end» := header.total_len } = ok message ∧
    8 ≤ message.length ∧ fictionet_codec.checksum.internet message = ok 0#u16

/-- The Redirect that this very call learns from, with the host it finds: decoded from the
datagram that arrived, or from the one that the arriving fragment completed, read from its slot.
`sender` is that datagram's source, and `message` its ICMP message. -/
inductive Redirected (call : IpCallAt R MB) : StackDifftest.StackHost R MB → U32 → Slice U8 → Prop
  | whole {packet message : Slice U8} {link : fictionet_interface_packets.LinkCast} {answer : _}
      {header : fictionet_proto_ip.ipv4.Header} {cast : v4.Cast4} {ready : StackDifftest.StackHost R MB}
      {now : U64} {entered : StackEffect.StackIp R MB}
      (op : call.op = .arrive (.Packet (.Ipv4 packet link)) answer) (enters : Entered4 call now entered)
      (decoded : v4.taken_ingress packet = ok (some header))
      (addressed : v4.Host.addressed4 (ipMem R MB) entered.host header.source header.destination link = ok cast)
      (ours : cast ≠ .Not) (unbroken : v4.is_fragment header = ok false)
      (reads : Message4 header packet message) (kind : Slice.index_usize message 0#usize = ok 5#u8)
      (place : ReadyRedirect4 call ready) : Redirected call ready header.source message
  | completed {packet unit message : Slice U8} {link : fictionet_interface_packets.LinkCast} {answer : _}
      {first header : fictionet_proto_ip.ipv4.Header} {cast arrived : v4.Cast4} {now : U64}
      {middle : StackEffect.StackIp R MB} {slot : Usize} {found : _} {entered : StackEffect.StackIp R MB}
      (op : call.op = .arrive (.Packet (.Ipv4 packet link)) answer)
      (opened : v4.taken_ingress packet = ok (some first))
      (reached : v4.Host.addressed4 (ipMem R MB) entered.host first.source first.destination link = ok arrived)
      (here : arrived ≠ .Not) (fragment : v4.is_fragment first = ok true)
      (enters : Entered4 call now entered)
      (completes : Completes4 entered middle now link packet slot) (joins : Unit4 middle.reasm slot unit)
      (kept : reasm.Reassembly.slot (ipMem R MB) middle.reasm slot = ok found)
      (untaken : v4.held (ipMem R MB) middle.host found.cast unit = ok none)
      (decoded : v4.taken unit = ok (some header))
      (addressed : v4.Host.addressed4 (ipMem R MB) middle.host header.source header.destination found.cast = ok cast)
      (ours : cast ≠ .Not) (reads : Message4 header unit message)
      (kind : Slice.index_usize message 0#usize = ok 5#u8) : Redirected call middle.host header.source message

end StackGlue.Poll
