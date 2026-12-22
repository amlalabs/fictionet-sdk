import StackProofs.Top.Glue.PollNativeConfigureOwedReached
import StackProofs.Top.Glue.PollNativeIpPlaces
import StackProofs.Top.Glue.PollNativeConfigureGateway

/-! The literal stages inside a native call on IP at which its owed messages change: the
writer that ran, with its arguments, and the host that a check of the messages ran on. Both
are tied to the operation, to the two ends of the call and to the one host that the native steps
before them compute. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip fictionet_stack
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- The native function that wrote an owed message. -/
inductive IpOwedWriter where
  | echo4 | refused4 | timedOut4
  | echo6 | refused6 | timedOut6 | parameter6
  | igmpReport | igmpLeave | mldReport

/-- A writer with the arguments it was called with. -/
inductive IpOwedWriting (R MB : Usize) where
  | echo4 (header : fictionet_proto_ip.ipv4.Header) (request : fictionet_proto_ip.icmp.Echo) (packet : Slice U8)
  | refused4 (now : U64) (cast : fictionet_interface_packets.LinkCast) (packet : Slice U8) (why : Refused)
  | timedOut4 (gathered : StackReasm R MB) (slot : Usize) (now : U64)
  | echo6 (now : U64) (fragments : Bool) (packet : Slice U8)
  | echoWhole6 (header : fictionet_proto_ip.ipv6.Packet) (at_ : Usize) (packet : Slice U8)
  | refused6 (now : U64) (cast : fictionet_interface_packets.LinkCast) (packet : Slice U8) (why : Refused)
  | timedOut6 (gathered : StackReasm R MB) (slot : Usize) (now : U64)
  | parameter6 (now : U64) (cast : fictionet_interface_packets.LinkCast) (packet : Slice U8) (problem : v6.Problem)
  | igmpReport (group : U32)
  | igmpLeave (group : U32)
  | mldReport (group : U128) (join : Bool)

namespace IpOwedWriting

def writer : IpOwedWriting R MB → IpOwedWriter
  | .echo4 .. => .echo4
  | .refused4 .. => .refused4
  | .timedOut4 .. => .timedOut4
  | .echo6 .. | .echoWhole6 .. => .echo6
  | .refused6 .. => .refused6
  | .timedOut6 .. => .timedOut6
  | .parameter6 .. => .parameter6
  | .igmpReport .. => .igmpReport
  | .igmpLeave .. => .igmpLeave
  | .mldReport .. => .mldReport

/-- The literal native call of the writer, from `host` to `after`. -/
def Ran (host after : StackDifftest.StackHost R MB) : IpOwedWriting R MB → Prop
  | .echo4 header request packet => v4.echo (ipMem R MB) host header request packet = ok after
  | .refused4 now cast packet why => v4.refused (ipMem R MB) host now cast packet why = ok after
  | .timedOut4 gathered slot now => v4.timed_out (ipMem R MB) host gathered slot now = ok after
  | .echo6 now fragments packet => ∃ answer, v6.icmp (ipMem R MB) host now fragments packet = ok (answer, after)
  | .echoWhole6 header at_ packet => v6.echo_whole (ipMem R MB) host header at_ packet = ok after
  | .refused6 now cast packet why => v6.refused (ipMem R MB) host now cast packet why = ok after
  | .timedOut6 gathered slot now => v6.timed_out (ipMem R MB) host gathered slot now = ok after
  | .parameter6 now cast packet problem => v6.parameter (ipMem R MB) host now cast packet problem = ok after
  | .igmpReport group => ∃ queued, Host.emit_igmp_report (ipMem R MB) host group = ok (queued, after)
  | .igmpLeave group => ∃ queued, Host.emit_igmp_leave (ipMem R MB) host group = ok (queued, after)
  | .mldReport group join => ∃ queued, Host.emit_mld_report (ipMem R MB) host group join = ok (queued, after)

end IpOwedWriting

/-- The whole IPv4 datagram the call works on, at `host`: the one that arrived, or the one that
the arriving fragment completed, read from its slot. -/
def Whole4 (call : IpCallAt R MB) (host : StackDifftest.StackHost R MB) (header : fictionet_proto_ip.ipv4.Header)
    (packet : Slice U8) : Prop :=
  ∃ bytes link answer, call.op = .arrive (.Packet (.Ipv4 bytes link)) answer ∧
    ((packet = bytes ∧ v4.taken_ingress bytes = ok (some header) ∧ Ready4 call host) ∨
      ∃ now entered middle slot, Entered4 call now entered ∧
        Completes4 entered middle now link bytes slot ∧ Unit4 middle.reasm slot packet ∧
        v4.taken packet = ok (some header) ∧ host = middle.host)

/-- The whole IPv6 packet that the arriving fragment completed, read from its slot, at `host`. -/
def Joined6 (call : IpCallAt R MB) (host : StackDifftest.StackHost R MB)
    (cast : fictionet_interface_packets.LinkCast) (packet : Slice U8) : Prop :=
  ∃ bytes group answer now entered link header at_ middle slot,
    call.op = .arrive (.Packet (.Ipv6 bytes group)) answer ∧ Entered6 call now entered ∧
    cast6 group = ok link ∧ fictionet_proto_ip.ipv6.decode
      fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes bytes = ok (.Ok header) ∧
    header.tail = .Fragment at_ ∧ Completes6 entered middle now link bytes header at_ slot ∧
    Unit6 middle.reasm slot cast packet ∧ host = middle.host

/-- The reassembly in slot `slot` of `gathered` ends in this call, and its message is made at
`host`, whose clock is the later of its own and `now`, at the time `now`: the slot of the arriving fragment's own key, or one that `prepare`
came to after it ended those before. -/
inductive Expiring (call : IpCallAt R MB) :
    StackDifftest.StackHost R MB → StackReasm R MB → Usize → U64 → Prop
  | arrived4 {bytes : Slice U8} {link : _} {answer : _} {header : fictionet_proto_ip.ipv4.Header}
      {entered : StackEffect.StackIp R MB} {asked effective now moved : U64} {slot : Usize}
      (op : call.op = .arrive (.Packet (.Ipv4 bytes link)) answer)
      (opened : v4.taken_ingress bytes = ok (some header))
      (enters : Entered4 call asked entered)
      (later : (if asked > entered.host.now then ok asked else ok entered.host.now) = ok effective)
      (finds : reasm.Reassembly.find (ipMem R MB) call.before.reasm (key4 header) = ok slot)
      (active : slot < call.before.reasm.count)
      (over : reasm.Reassembly.expired (ipMem R MB) call.before.reasm slot effective = ok true)
      (cut : fictionet_core.layer.call_time effective = ok now)
      (keeps : (if now > entered.host.now then ok now else ok entered.host.now) = ok moved) :
      Expiring call { entered.host with now := moved } call.before.reasm slot now
  | arrived6 {bytes : Slice U8} {group : Bool} {answer : _} {header : fictionet_proto_ip.ipv6.Packet} {at_ : Usize}
      {fragment : fictionet_proto_ip.ipv6.Fragment} {entered : StackEffect.StackIp R MB} {asked effective now moved : U64}
      {slot : Usize} (op : call.op = .arrive (.Packet (.Ipv6 bytes group)) answer)
      (enters : Entered6 call asked entered)
      (decoded : fictionet_proto_ip.ipv6.decode
        fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes bytes = ok (.Ok header))
      (opened : fictionet_proto_ip.ipv6.fragment_at bytes at_ = ok (some fragment))
      (later : (if asked > entered.host.now then ok asked else ok entered.host.now) = ok effective)
      (finds : reasm.Reassembly.find (ipMem R MB) call.before.reasm (key6 header fragment) = ok slot)
      (active : slot < call.before.reasm.count)
      (over : reasm.Reassembly.expired (ipMem R MB) call.before.reasm slot effective = ok true)
      (cut : fictionet_core.layer.call_time effective = ok now)
      (keeps : (if now > entered.host.now then ok now else ok entered.host.now) = ok moved) :
      Expiring call { entered.host with now := moved } call.before.reasm slot now
  | prepared {effective clock now moved : U64} {start there : StackEffect.StackIp R MB} {slot : Usize}
      (starts : PrepareExpires call effective start) (cut : fictionet_core.layer.call_time effective = ok clock)
      (reaches : ExpireReaches clock start 0#usize there slot) (active : slot < there.reasm.count)
      (over : reasm.Reassembly.expired (ipMem R MB) there.reasm slot clock = ok true)
      (again : fictionet_core.layer.call_time clock = ok now)
      (keeps : (if now > there.host.now then ok now else ok there.host.now) = ok moved) :
      Expiring call { there.host with now := moved } there.reasm slot now

/-- The datagram that the layer above refused, with its frame's cast and the reason: the one it was
handed, or the one IP held for it, read from its slot. The message is made once the clock of the
host the call found has moved. -/
def Refusing (call : IpCallAt R MB) (host : StackDifftest.StackHost R MB) (now : U64)
    (cast : fictionet_interface_packets.LinkCast) (packet : Slice U8) (why : Refused) : Prop :=
  Host.tick (ipMem R MB) call.before.host call.now = ok (now, host) ∧
  ((∃ refusal datagram, call.op = .refused refusal ∧ refusal_of refusal = ok (some (datagram, why)) ∧
      datagram.packet = packet ∧ datagram.link = cast) ∨
    ∃ found, call.op = .release (some (some why)) ∧
      reasm.Reassembly.slot (ipMem R MB) call.before.reasm call.before.reasm.holding = ok found ∧
      reasm.Reassembly.unit (ipMem R MB) call.before.reasm call.before.reasm.holding = ok packet ∧ found.cast = cast)

namespace IpOwedWriting

/-- The operation calls this writer at `host`, with these very arguments: the datagram or packet
that arrived or was completed, the slot whose time is over, the datagram a transport refused
and its reason, or the group. `host` is the one host that the native steps before it compute. -/
def Of (call : IpCallAt R MB) (host : StackDifftest.StackHost R MB) : IpOwedWriting R MB → Prop
  | .echo4 header _ packet => Whole4 call host header packet
  | .echo6 now fragments packet => fragments = false ∧ ReadyIcmp6 packet call now host ∧
      ∃ group answer, call.op = .arrive (.Packet (.Ipv6 packet group)) answer
  | .echoWhole6 header at_ packet => (∃ cast, Joined6 call host cast packet) ∧
      fictionet_proto_ip.ipv6.decode fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes
        packet = ok (.Ok header) ∧ header.tail = .Upper 58#u8 at_
  | .parameter6 now cast packet problem =>
      ((Ready6 call now host ∧
          ∃ group answer, call.op = .arrive (.Packet (.Ipv6 packet group)) answer ∧ cast6 group = ok cast) ∨
        (Joined6 call host cast packet ∧ now = host.now)) ∧
      ∃ refusal, fictionet_proto_ip.ipv6.decode
          fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes packet = ok (.Err refusal) ∧
        v6.problem_of refusal = ok (some problem)
  | .refused4 now cast packet why | .refused6 now cast packet why => Refusing call host now cast packet why
  | .timedOut4 gathered slot now | .timedOut6 gathered slot now => Expiring call host gathered slot now
  | .igmpReport group => ∃ joined new, call.op = .join4 group joined ∧
      Host.join_group4 (ipMem R MB) call.before.host group = ok (new, host)
  | .igmpLeave group => ∃ left was, call.op = .leave4 group left ∧
      Host.leave_group4 (ipMem R MB) call.before.host group = ok (was, host)
  | .mldReport group true => ∃ joined new, call.op = .join6 group joined ∧
      Host.join_group6 (ipMem R MB) call.before.host group = ok (new, host)
  | .mldReport group false => ∃ left was, call.op = .leave6 group left ∧
      Host.leave_group6 (ipMem R MB) call.before.host group = ok (was, host)

end IpOwedWriting

/-- What the link reported of the IPv6 addresses or the router, written down by the literal
loops, and whether that changed anything. A report that changes nothing checks nothing. -/
inductive SixReported (six : Configured6) : IpOp → Configured6 → Bool → Prop
  | assigned {address addresses len assigned deprecated gateway router changes answer changed}
      (run : Ip.address6_loop0 address six false 0#usize =
        ok (addresses, len, assigned, deprecated, gateway, router, changes, changed)) :
      SixReported six (.arrive (.Address (.Assigned address)) answer)
        ⟨addresses, len, assigned, deprecated, gateway, router, changes⟩ changed
  | duplicate {address own addresses len assigned deprecated gateway router changes answer changed}
      (run : Ip.address6_loop1 address six false 0#usize =
        ok (addresses, len, assigned, deprecated, gateway, router, changes, changed)) :
      SixReported six (.arrive (.Address (.Duplicate address own)) answer)
        ⟨addresses, len, assigned, deprecated, gateway, router, changes⟩ changed
  | invalid {address addresses len assigned deprecated gateway router changes answer changed}
      (run : Ip.address6_loop2 address six false 0#usize =
        ok (addresses, len, assigned, deprecated, gateway, router, changes, changed)) :
      SixReported six (.arrive (.Address (.Invalid address)) answer)
        ⟨addresses, len, assigned, deprecated, gateway, router, changes⟩ changed
  | deprecated {address addresses len assigned deprecated gateway router changes answer changed}
      (run : Ip.deprecate6_loop address true six false 0#usize =
        ok (addresses, len, assigned, deprecated, gateway, router, changes, changed)) :
      SixReported six (.arrive (.Address (.Deprecated address)) answer)
        ⟨addresses, len, assigned, deprecated, gateway, router, changes⟩ changed
  | preferred {address addresses len assigned deprecated gateway router changes answer changed}
      (run : Ip.deprecate6_loop address false six false 0#usize =
        ok (addresses, len, assigned, deprecated, gateway, router, changes, changed)) :
      SixReported six (.arrive (.Address (.Preferred address)) answer)
        ⟨addresses, len, assigned, deprecated, gateway, router, changes⟩ changed
  | router {parameters answer} (new : six.router ≠ parameters.router) :
      SixReported six (.arrive (.Parameters parameters) answer) { six with router := parameters.router } true

/-- The host that a report of the link finds: the call's first one, with the link's parameters
written first when it brings them. -/
def ReportStart (call : IpCallAt R MB) (host : StackDifftest.StackHost R MB) : Prop :=
  (∃ report answer, call.op = .arrive (.Address report) answer ∧ host = call.before.host) ∨
    ∃ parameters answer, call.op = .arrive (.Parameters parameters) answer ∧
      Host.link_parameters (ipMem R MB) call.before.host parameters = ok host

/-- The host `Ip::apply6` checks the owed IPv6 messages on: the addresses held again, the
preferred before the deprecated ones, and the router chosen. -/
structure Applied6 (host : StackDifftest.StackHost R MB) (six : Configured6)
    (changed : StackDifftest.StackHost R MB) : Prop where
  stages : ∃ preferred installed : StackDifftest.StackHost R MB,
    Host.hold6 (ipMem R MB) { host with six := six, v6_len := 0#usize } false = ok preferred ∧
    Host.hold6 (ipMem R MB) preferred true = ok installed ∧
    changed = { installed with
      config := { installed.config with
        gateway6 := if installed.six.gateway != 0#u128 then installed.six.gateway else installed.six.router }
      last6 := (0#u128, 0#u128, none)
      last6_until := core.num.U64.MAX }

/-- The literal check of one family at `changed`, or the code's skip on an empty ring. -/
def CheckedAt (now : U64) (family : reasm.Version) (changed after : StackDifftest.StackHost R MB) : Prop :=
  Host.revalidate_owed (ipMem R MB) changed now family = ok after ∨ (changed.icmp.len = 0#usize ∧ after = changed)

/-- The literal transitions of a call that check the owed messages of one family: from `host`,
which the call had reached, to `changed`, with the new settings, and to `after`, which the check
returned. A call has no other such check. -/
inductive IpOwedRecheck (call : IpCallAt R MB) : reasm.Version → StackDifftest.StackHost R MB →
    StackDifftest.StackHost R MB → StackDifftest.StackHost R MB → U64 → Prop
  /-- `set_any_ip`: the setting is written, and IPv4 is checked at that host. -/
  | anyIp4 {on : Bool} {after : StackDifftest.StackHost R MB} (op : call.op = .setAnyIp on)
      (run : Host.revalidate_owed (ipMem R MB)
        { call.before.host with config := { call.before.host.config with any_ip := on } } call.now .V4 = ok after) :
      IpOwedRecheck call .V4 call.before.host
        { call.before.host with config := { call.before.host.config with any_ip := on } } after call.now
  /-- `set_any_ip`: IPv6 is checked at the host the IPv4 check returned. -/
  | anyIp6 {on : Bool} {first after : StackDifftest.StackHost R MB} (op : call.op = .setAnyIp on)
      (before : Host.revalidate_owed (ipMem R MB)
        { call.before.host with config := { call.before.host.config with any_ip := on } } call.now .V4 = ok first)
      (run : Host.revalidate_owed (ipMem R MB) first call.now .V6 = ok after) :
      IpOwedRecheck call .V6 first first after call.now
  /-- `configure`: IPv4 is checked after the routes and the Redirect are in. -/
  | configure4 {before out : Stack R MB} {v4 n4 v6 n6 routing} (op : call.op = .configure v4 n4 v6 n6 routing true)
      (starts : before.ip = call.before) (clock : before.last_now = call.now) (ends : out.ip = call.after)
      (stages : NativeStackConfigureStages before v4 n4 v6 n6 routing out) :
      IpOwedRecheck call .V4 call.before.host stages.gw.kept stages.gatewaySet.host call.now
  /-- `configure`: IPv6 is checked at the host the IPv4 check returned, with the IPv6 addresses
  and router now held. -/
  | configure6 {before out : Stack R MB} {v4 n4 v6 n6 routing} {after : StackDifftest.StackHost R MB}
      (op : call.op = .configure v4 n4 v6 n6 routing true)
      (starts : before.ip = call.before) (clock : before.last_now = call.now) (ends : out.ip = call.after)
      (stages : NativeStackConfigureStages before v4 n4 v6 n6 routing out)
      (six : Configure6OwedStages stages.gatewaySet stages.configuredV6
        before.last_now stages.valid6 routing.gateway6)
      (run : CheckedAt call.now .V6 six.routed after) :
      IpOwedRecheck call .V6 stages.gatewaySet.host six.routed after call.now
  /-- A report of the link on an IPv6 address or the router. -/
  | reported {host changed after : StackDifftest.StackHost R MB} {six : Configured6} {now : U64}
      (starts : ReportStart call host) (clock : fictionet_core.layer.call_time call.now = ok now) (report : SixReported host.six call.op six true)
      (applied : Applied6 host six changed) (run : CheckedAt now .V6 changed after) :
      IpOwedRecheck call .V6 host changed after now

/-- The operations whose native run makes, checks and ends no owed message. -/
def IpOp.Plain : IpOp → Prop
  | .wrap .. | .want .. | .pathTooBig .. | .acquiring .. | .setLoopback .. | .setReassembly .. => True
  | _ => False

/-- The literal stages of a call that make, check and end no message. Each computes the host it
leaves from the one it finds, by the native function that the call runs there, and none leaves a
host of its own. -/
inductive IpOwedPause (call : IpCallAt R MB) : StackDifftest.StackHost R MB → StackDifftest.StackHost R MB → Prop
  | tick {host after : StackDifftest.StackHost R MB} {now clock : U64} (time : call.clock now)
      (run : Host.tick (ipMem R MB) host now = ok (clock, after)) : IpOwedPause call host after
  | setNow {host after : StackDifftest.StackHost R MB} {now : U64} (time : call.clock now)
      (run : Host.set_now (ipMem R MB) host now = ok after) : IpOwedPause call host after
  /-- A fragment that opened a slot, or a reassembly that ends, sets the clock. -/
  | clock (op : call.op.Settles) (host : StackDifftest.StackHost R MB) {now : U64} (time : call.clock now) :
      IpOwedPause call host { host with now := now }
  /-- The writer ran and made nothing. -/
  | silent {host after : StackDifftest.StackHost R MB} {writing : IpOwedWriting R MB}
      (of : writing.Of call host) (ran : writing.Ran host after) : IpOwedPause call host after
  /-- `prepare` writes when a refused send and the fragment identifiers are due again. -/
  | waking {found : _} (op : call.op = .prepare found) (wake : U64) :
      IpOwedPause call call.before.host { call.before.host with want_wake := wake }
  | aged {found : _} (op : call.op = .prepare found) (host : StackDifftest.StackHost R MB) :
      IpOwedPause call host { host with ident4_wake := 0#u64 }
  | parameters {parameters : _} {answer : _} {after : StackDifftest.StackHost R MB}
      (op : call.op = .arrive (.Parameters parameters) answer)
      (run : Host.link_parameters (ipMem R MB) call.before.host parameters = ok after) :
      IpOwedPause call call.before.host after
  | joined4 {group : U32} {joined new : Bool} {after : StackDifftest.StackHost R MB}
      (op : call.op = .join4 group joined)
      (run : Host.join_group4 (ipMem R MB) call.before.host group = ok (new, after)) :
      IpOwedPause call call.before.host after
  | left4 {group : U32} {left was : Bool} {after : StackDifftest.StackHost R MB}
      (op : call.op = .leave4 group left)
      (run : Host.leave_group4 (ipMem R MB) call.before.host group = ok (was, after)) :
      IpOwedPause call call.before.host after
  | joined6 {group : U128} {joined new : Bool} {after : StackDifftest.StackHost R MB}
      (op : call.op = .join6 group joined)
      (run : Host.join_group6 (ipMem R MB) call.before.host group = ok (new, after)) :
      IpOwedPause call call.before.host after
  | left6 {group : U128} {left was : Bool} {after : StackDifftest.StackHost R MB}
      (op : call.op = .leave6 group left)
      (run : Host.leave_group6 (ipMem R MB) call.before.host group = ok (was, after)) :
      IpOwedPause call call.before.host after
  /-- The whole native run of an operation that concerns no owed message (`IpCallAt.Ran`). -/
  | whole (op : call.op.Plain) : IpOwedPause call call.before.host call.after.host
  /-- A report of the link that changed nothing writes its record back. -/
  | unreported {host : StackDifftest.StackHost R MB} {six : Configured6} (starts : ReportStart call host)
      (report : SixReported host.six call.op six false) : IpOwedPause call host { host with six := six }
  /-- After the last check, `apply6` counts the change of the IPv6 addresses, and the call returns. -/
  | counted {host changed checked : StackDifftest.StackHost R MB} {now : U64} {changes : _}
      (last : IpOwedRecheck call .V6 host changed checked now)
      (count : core.num.U64.wrapping_add checked.six.changes 1#u64 = changes)
      (ends : { checked with six := { checked.six with changes := changes } } = call.after.host) :
      IpOwedPause call checked call.after.host

/-- What gives an owed message a new decision after it was made: a check of one family, or a
Redirect. -/
inductive IpOwedCheck where
  | family (of : reasm.Version)
  | redirect (sender : U32) (message : Slice U8)

/-- The checks and Redirects of a call, all of them and in the order the native code makes them.
None can be left out, also where it leaves every message and the host as they were. -/
def IpCallAt.Checks (call : IpCallAt R MB) (checks : List IpOwedCheck) : Prop :=
  match call.op with
  | .setAnyIp _ | .configure _ _ _ _ _ true => checks = [.family .V4, .family .V6]
  | .arrive (.Address _) _ | .arrive (.Parameters _) _ =>
      ((∃ six, SixReported call.before.host.six call.op six true) ∧ checks = [.family .V6]) ∨
        ((¬ ∃ six, SixReported call.before.host.six call.op six true) ∧ checks = [])
  | .arrive (.Packet (.Ipv4 _ _)) _ =>
      (∃ host sender message, Redirected call host sender message ∧ checks = [.redirect sender message]) ∨
        ((¬ ∃ host sender message, Redirected call host sender message) ∧ checks = [])
  | _ => checks = []

end StackGlue.Poll
