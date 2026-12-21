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

/-- The arrival of an IPv4 datagram. -/
def IpOp.Datagram4 (op : IpOp) : Prop := ∃ packet link answer, op = .arrive (.Packet (.Ipv4 packet link)) answer

/-- The arrival of an IPv6 packet. -/
def IpOp.Packet6 (op : IpOp) : Prop := ∃ packet group answer, op = .arrive (.Packet (.Ipv6 packet group)) answer

/-- The operations that settle the queue or end a reassembly: an arrival of either family, and
`prepare`. -/
def IpOp.Settles (op : IpOp) : Prop := op.Datagram4 ∨ op.Packet6 ∨ ∃ found, op = .prepare found

/-- The IP layer at which `v6::arrive` starts: the clock was set when the host has IPv6 routes. -/
def Entered6 (call : IpCallAt R MB) (now : U64) (ip : StackEffect.StackIp R MB) : Prop :=
  fictionet_core.layer.call_time call.now = ok now ∧ ∃ host,
    (if (call.before.host.routes6_len != 0#usize) = true then Host.set_now (ipMem R MB) call.before.host now
      else ok call.before.host) = ok host ∧ ip = { call.before with host := host }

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

/-- The host at which `v4::icmp` acts on a datagram that came whole: the call entered IPv4,
`full` holds no more, and the clock has moved. -/
def ReadyAt4 (full : StackDifftest.StackHost R MB → Prop) (call : IpCallAt R MB)
    (ready : StackDifftest.StackHost R MB) : Prop :=
  ∃ now entered settled, Entered4 call now entered ∧
    Settled full entered.host now settled ∧ Clocked4 settled now ready

/-- The host at which `v4::icmp` answers an Echo Request: the reply ring has room. -/
abbrev Ready4 (call : IpCallAt R MB) (ready : StackDifftest.StackHost R MB) : Prop :=
  ReadyAt4 (fun host => host.icmp.len >= host.icmp.count) call ready

/-- The host at which `v4::icmp` reads a Redirect: nothing is owed any more. -/
abbrev ReadyRedirect4 (call : IpCallAt R MB) (ready : StackDifftest.StackHost R MB) : Prop :=
  ReadyAt4 (fun host => host.icmp.len > 0#usize) call ready

theorem ReadyAt4.one {full : StackDifftest.StackHost R MB → Prop} {call : IpCallAt R MB}
    {first second : StackDifftest.StackHost R MB} (one : ReadyAt4 full call first) (two : ReadyAt4 full call second) :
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

/-- The host, with its clock, at which IPv6 acts on a packet that came whole: `full` holds no
more, and the clock has moved. -/
def ReadyAt6 (full : StackDifftest.StackHost R MB → Prop) (call : IpCallAt R MB) (clock : U64)
    (ready : StackDifftest.StackHost R MB) : Prop :=
  ∃ now entered settled, Entered6 call now entered ∧
    Settled full entered.host now settled ∧
    Host.tick (ipMem R MB) settled now = ok (clock, ready)

/-- The host, with its clock, at which IPv6 answers a packet that came whole: the ring has room,
and the clock has moved. -/
abbrev Ready6 (call : IpCallAt R MB) (clock : U64) (ready : StackDifftest.StackHost R MB) : Prop :=
  ReadyAt6 (fun host => host.icmp.len >= host.icmp.count) call clock ready

/-- The packet is an ICMPv6 Echo Request: its ICMPv6 type byte, read where the decoded header
says the ICMPv6 message starts, is 128. -/
def EchoAsks6 (packet : Slice U8) : Prop :=
  ∃ header at_, fictionet_proto_ip.ipv6.decode
      fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes packet = ok (.Ok header) ∧
    header.tail = .Upper 58#u8 at_ ∧ ∃ hlt : at_.val < packet.length, packet.val[at_.val] = 128#u8

/-- The host, with its clock, at which IPv6 answers an ICMPv6 message that came whole: the ring
has room for an Echo Request, and the clock has moved. -/
abbrev ReadyIcmp6 (packet : Slice U8) (call : IpCallAt R MB) (clock : U64)
    (ready : StackDifftest.StackHost R MB) : Prop :=
  ReadyAt6 (fun host => EchoAsks6 packet ∧ host.icmp.len >= host.icmp.count) call clock ready

/-- The first half of `Ip::prepare`: the host before it looks at what is owed. -/
def prepareClocked (ip : StackEffect.StackIp R MB) (now : U64) : Result (StackDifftest.StackHost R MB) := do
  let wake ←
    if ip.host.want_wake != core.num.U64.MAX then do
      let eff ← if now > ip.host.now then ok now else ok ip.host.now
      if ip.host.want_wake = 0#u64 then
        let last ← core.num.U64.MAX - 1#u64
        if eff < last then eff + 1#u64 else ok last
      else if ip.host.want_wake <= eff then ok core.num.U64.MAX else ok ip.host.want_wake
    else ok ip.host.want_wake
  let routes ← lift (ip.host.routes4_len ||| ip.host.routes6_len)
  let moved ←
    if routes != 0#usize then Host.set_now (ipMem R MB) { ip.host with want_wake := wake } now
    else ok { ip.host with want_wake := wake }
  let aged ←
    if moved.ident4_wake != 0#u64 then
      if moved.ident4_wake <= now then do
        let (_, ticked) ← Host.tick (ipMem R MB) moved now
        ok { ticked with ident4_wake := 0#u64 }
      else if moved.ident4_wake <= moved.now then do
        let (_, ticked) ← Host.tick (ipMem R MB) moved now
        ok { ticked with ident4_wake := 0#u64 }
      else ok moved
    else ok moved
  Host.path_mtu_clock (ipMem R MB) aged now

/-- `Ip::prepare` up to the reassemblies whose time is over: the messages that outgrew their path
are gone. -/
def prepareSettled (ip : StackEffect.StackIp R MB) (now : U64) : Result (StackDifftest.StackHost R MB) := do
  let clocked ← prepareClocked ip now
  if clocked.icmp.len != 0#usize then Host.settle_owed (ipMem R MB) clocked now else ok clocked

/-- The host and clock at which a call looks for messages that outgrew their path. -/
inductive Settling (call : IpCallAt R MB) : StackDifftest.StackHost R MB → U64 → Prop
  | arrive4 {now : U64} {entered : StackEffect.StackIp R MB} (op : call.op.Datagram4) (enters : Entered4 call now entered) :
      Settling call entered.host now
  | arrive6 {now : U64} {entered : StackEffect.StackIp R MB} (op : call.op.Packet6) (enters : Entered6 call now entered) :
      Settling call entered.host now
  | prepare {now : U64} {found : _} {clocked : StackDifftest.StackHost R MB} (op : call.op = .prepare found)
      (clock : fictionet_core.layer.call_time call.now = ok now) (run : prepareClocked call.before now = ok clocked) :
      Settling call clocked now

/-- `Ip::expire` from `ip` at slot `at_` comes to `there` at slot `slot`: each slot before was
asked, and one whose time was over ended, with its message. -/
inductive ExpireReaches (now : U64) :
    StackEffect.StackIp R MB → Usize → StackEffect.StackIp R MB → Usize → Prop
  | here (ip : StackEffect.StackIp R MB) (slot : Usize) : ExpireReaches now ip slot ip slot
  | kept {ip there : StackEffect.StackIp R MB} {at_ next slot : Usize} (active : at_ < ip.reasm.count)
      (live : reasm.Reassembly.expired (ipMem R MB) ip.reasm at_ now = ok false) (step : at_ + 1#usize = ok next)
      (rest : ExpireReaches now ip next there slot) : ExpireReaches now ip at_ there slot
  | ended {ip freed there : StackEffect.StackIp R MB} {at_ next slot : Usize} (active : at_ < ip.reasm.count)
      (over : reasm.Reassembly.expired (ipMem R MB) ip.reasm at_ now = ok true)
      (ends : Ip.end_slot (ipMem R MB) ip at_ now = ok freed) (step : at_ + 1#usize = ok next)
      (rest : ExpireReaches now freed next there slot) : ExpireReaches now ip at_ there slot

/-- `Ip::expire`, as `prepare` calls it, from the host settled there, at its own clock. -/
def PrepareExpires (call : IpCallAt R MB) (effective : U64) (ip : StackEffect.StackIp R MB) : Prop :=
  ∃ found now settled, call.op = .prepare found ∧ fictionet_core.layer.call_time call.now = ok now ∧
    prepareSettled call.before now = ok settled ∧
    (if now > settled.now then ok now else ok settled.now) = ok effective ∧ ip = { call.before with host := settled }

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

/-- The tests of `v4::handle_redirect`, in its order: whether the host learns this Redirect. One
that it does not learn writes nothing. A gateway in 0.0.0.0/8 or a multicast one is never
learned, like a broadcast one, the sender itself and an address the host sends from; nor is a
Redirect about a datagram from an address the host does not send from. -/
def redirectLearned (host : StackDifftest.StackHost R MB) (sender : U32) (message : Slice U8) : Result Bool := do
  if Slice.len message < 28#usize then ok false
  else
    let code ← Slice.index_usize message 1#usize
    if code > 3#u8 then ok false
    else
      let g0 ← Slice.index_usize message 4#usize
      let g1 ← Slice.index_usize message 5#usize
      let g2 ← Slice.index_usize message 6#usize
      let g3 ← Slice.index_usize message 7#usize
      let gateway ← lift (core.num.U32.from_be_bytes (Array.make 4#usize [g0, g1, g2, g3]))
      let quote ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8) message
        { start := 8#usize }
      let first ← Slice.index_usize quote 0#usize
      let version ← first >>> 4#i32
      let words ← lift (first &&& 15#u8)
      let again ← lift (first &&& 15#u8)
      let length ← lift (UScalar.cast .Usize again)
      let octets ← length * 4#usize
      if (((Slice.len quote < 20#usize) || (version != 4#u8)) || (words < 5#u8)) || (Slice.len quote < octets) then
        ok false
      else
        let near ← v4.on_arrival_net (ipMem R MB) host gateway
        let broadcast ←
          if near then do
            let top ← gateway >>> 24#i32
            let nibble ← gateway >>> 28#i32
            if (top = 0#u32) || (nibble = 14#u32) then ok true
            else v4.broadcast_hop4 (ipMem R MB) host gateway
          else ok true
        if broadcast then ok false
        else if gateway = sender then ok false
        else do
          let ours ← Host.sends_from4 (ipMem R MB) host gateway
          if ours then ok false
          else
            let tos ← Slice.index_usize quote 1#usize
            let s0 ← Slice.index_usize quote 12#usize
            let s1 ← Slice.index_usize quote 13#usize
            let s2 ← Slice.index_usize quote 14#usize
            let s3 ← Slice.index_usize quote 15#usize
            let source ← lift (core.num.U32.from_be_bytes (Array.make 4#usize [s0, s1, s2, s3]))
            let sent ← Host.sends_from4 (ipMem R MB) host source
            if sent then
              let d0 ← Slice.index_usize quote 16#usize
              let d1 ← Slice.index_usize quote 17#usize
              let d2 ← Slice.index_usize quote 18#usize
              let d3 ← Slice.index_usize quote 19#usize
              let destination ← lift (core.num.U32.from_be_bytes (Array.make 4#usize [d0, d1, d2, d3]))
              let direct ← Host.is_direct4 (ipMem R MB) host source destination
              if direct then ok false
              else
                let hop ← Host.next_hop4_for_at (ipMem R MB) host source destination tos host.now
                match hop with
                | none => ok false
                | some hop => ok (hop = sender)
            else ok false

end StackGlue.Poll
