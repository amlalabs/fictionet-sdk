import StackProofs.Top.Glue.PollEntryIpConfigNative
import IpLayer.Top.Multicast.WriteMldReportPacket
import FictionetStack.Groups.Stack_join_group4
import FictionetStack.Groups.Stack_leave_group4
import FictionetStack.Groups.Stack_join_group6
import FictionetStack.Groups.Stack_leave_group6

/-! What the public `Stack.join_group4`, `leave_group4`, `join_group6` and `leave_group6` do:
the group table they return, and the one IGMPv2 or MLDv2 message they leave in IP's control
ring, or none. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open FictionetSpec.Ip
open StackEffect.Tx (ipMem)
open IpLayerWire (addrOf)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- The IPv4 groups joined, in table order. -/
def liveGroups4 (ip : StackDriven.IpState R MB) : List U32 :=
  ip.host.groups4.val.take ip.host.groups4_len.val

/-- The IPv6 groups joined, in table order. -/
def liveGroups6 (ip : StackDriven.IpState R MB) : List U128 :=
  ip.host.groups6.val.take ip.host.groups6_len.val

/-- The source of an IGMP message: the first IPv4 address held, or 0.0.0.0 when none is. -/
def multicastSource4 (ip : StackDriven.IpState R MB) : U32 :=
  match liveAddrs4 ip with
  | [] => 0#u32
  | held :: _ => held.address

/-- The first link-local address of `held`, or `::` when there is none. -/
def linkLocalSource6 : List Cidr6 → U128
  | [] => 0#u128
  | held :: rest =>
    if MulticastWire.v6IsLinkLocal held.address.bv.toNat = true then held.address
    else linkLocalSource6 rest

/-- The source of an MLDv2 Report: the first link-local address held, or `::`. -/
def multicastSource6 (ip : StackDriven.IpState R MB) : U128 := linkLocalSource6 (liveAddrs6 ip)

/-- The 28 octets of an IGMPv2 message in IPv4: no options, Identification 0, Don't Fragment,
Time to Live 1, protocol 2. -/
def igmpPacket (kind : Igmp2Kind) (src dst group : U32) : List UInt8 :=
  withChecksum ([0x45, 0, 0, 28, 0, 0, 0x40, 0, 1, 2, 0, 0] ++ natBytes 4 src.val ++
    natBytes 4 dst.val) 10 ++
  withChecksum ([UInt8.ofNat kind.wireType, 0, 0, 0] ++ natBytes 4 group.val) 2

/-- The 68 octets of an MLDv2 Report with one record in IPv6: no extension header, Hop Limit 1,
Next Header 58, to ff02::16. -/
def mldPacket (kind : Mld2RecordType) (src group : U128) : List UInt8 :=
  [0x60, 0, 0, 0, 0, 28, 58, 1] ++ natBytes 16 src.val ++ natBytes 16 mldAllMldv2Routers.toNat ++
  (withChecksum (pseudoHeader6 src.bv mldAllMldv2Routers 28 58 ++
    [143, 0, 0, 0, 0, 0, 0, 1, UInt8.ofNat kind.wireType, 0, 0, 0] ++ natBytes 16 group.val)
    42).drop 40

/-- One of the four public group calls. -/
inductive MulticastCall where
  | join4 (group : U32)
  | leave4 (group : U32)
  | join6 (group : U128)
  | leave6 (group : U128)

/-- The native call. -/
def MulticastCall.run (s : Stack R MB) : MulticastCall → Result (Bool × Stack R MB)
  | .join4 group => Stack.join_group4 s group
  | .leave4 group => Stack.leave_group4 s group
  | .join6 group => Stack.join_group6 s group
  | .leave6 group => Stack.leave_group6 s group

/-- The next hop the native call stores with its message. -/
def MulticastCall.hop : MulticastCall → addresses.Address
  | .join4 group => .V4 (core.num.U32.to_be_bytes group)
  | .leave4 _ => .V4 (core.num.U32.to_be_bytes igmp.ALL_ROUTERS)
  | .join6 _ | .leave6 _ => .V6 (core.num.U128.to_be_bytes mld.ALL_MLDV2_ROUTERS)

/-- The octets of the call's message. Its source is read from the addresses IP holds. -/
def MulticastCall.octets (ip : StackDriven.IpState R MB) : MulticastCall → List UInt8
  | .join4 group => igmpPacket .v2Report (multicastSource4 ip) group group
  | .leave4 group => igmpPacket .leave (multicastSource4 ip) igmp.ALL_ROUTERS group
  | .join6 group => mldPacket .changeToExclude (multicastSource6 ip) group
  | .leave6 group => mldPacket .changeToInclude (multicastSource6 ip) group

/-- The frame IP owes for the call. -/
def MulticastCall.frame (ip : StackDriven.IpState R MB) (call : MulticastCall) :
    StackBoundary.Frame :=
  ⟨addrOf call.hop, call.octets ip, 0⟩

/-- A join of `group` at the table `old` of at most `room` groups: the answer and the table after.
A group already joined answers `true` and the table stays. -/
inductive GroupJoin {α : Type} (reportable : Prop) (group : α) (room : Nat) (old : List α) :
    Bool → List α → Prop where
  | notReportable (no : ¬ reportable) : GroupJoin reportable group room old false old
  | tableFull (yes : reportable) (absent : group ∉ old) (full : old.length = room) :
      GroupJoin reportable group room old false old
  | already (yes : reportable) (held : group ∈ old) : GroupJoin reportable group room old true old
  | added (yes : reportable) (absent : group ∉ old) (space : old.length < room) :
      GroupJoin reportable group room old true (old ++ [group])

/-- A leave of `group` at the table `old`: the last entry moves into the place of the first entry
that is `group`. -/
inductive GroupLeave {α : Type} (reportable : Prop) (group : α) (old : List α) :
    Bool → List α → Prop where
  | notReportable (no : ¬ reportable) : GroupLeave reportable group old false old
  | absent (yes : reportable) (absent : group ∉ old) : GroupLeave reportable group old false old
  | removed (yes : reportable) (before after : List α) (last : α)
      (first : group ∉ before) (split : old = before ++ group :: after)
      (lastEq : old.getLast? = some last) :
      GroupLeave reportable group old true ((old.set before.length last).dropLast)

/-- What the call does to the two group tables. The other family's table is the same array with
the same length. -/
def MulticastCall.Groups (ip ip' : StackDriven.IpState R MB) (joined : Bool) :
    MulticastCall → Prop
  | .join4 group =>
    GroupJoin (igmpReportableGroup group.bv) group 8 (liveGroups4 ip) joined (liveGroups4 ip') ∧
      ip'.host.groups6 = ip.host.groups6 ∧ ip'.host.groups6_len = ip.host.groups6_len
  | .leave4 group =>
    GroupLeave (igmpReportableGroup group.bv) group (liveGroups4 ip) joined (liveGroups4 ip') ∧
      ip'.host.groups6 = ip.host.groups6 ∧ ip'.host.groups6_len = ip.host.groups6_len
  | .join6 group =>
    GroupJoin (mldReportableGroup group.bv) group 8 (liveGroups6 ip) joined (liveGroups6 ip') ∧
      ip'.host.groups4 = ip.host.groups4 ∧ ip'.host.groups4_len = ip.host.groups4_len
  | .leave6 group =>
    GroupLeave (mldReportableGroup group.bv) group (liveGroups6 ip) joined (liveGroups6 ip') ∧
      ip'.host.groups4 = ip.host.groups4 ∧ ip'.host.groups4_len = ip.host.groups4_len

/-- The ring slot after the last message owed. -/
def nextControlSlot (ip : StackDriven.IpState R MB) : Nat :=
  (ip.host.icmp.start.val + ip.host.icmp.len.val) % ip.host.icmp.count.val

/-- One message was counted in: it is in the next slot with its length, hop and octets, and every
other slot and octet of the ring is the one before. -/
structure ControlAppended (ip ip' : StackDriven.IpState R MB) (hop : addresses.Address)
    (octets : List UInt8) : Prop where
  room : ip.host.icmp.len.val < ip.host.icmp.count.val
  fits : octets.length ≤ ip.host.icmp.size.val
  start_eq : ip'.host.icmp.start = ip.host.icmp.start
  count_eq : ip'.host.icmp.count = ip.host.icmp.count
  size_eq : ip'.host.icmp.size = ip.host.icmp.size
  len_eq : ip'.host.icmp.len.val = ip.host.icmp.len.val + 1
  message : ∃ length : Usize, length.val = octets.length ∧
    ip'.host.icmp.queue.val[nextControlSlot ip]? = some ⟨length, hop⟩
  octets_eq : ((ip'.host.icmp.bytes.val.drop (nextControlSlot ip * ip.host.icmp.size.val)).take
    octets.length).map (fun x : U8 => UInt8.ofBitVec x.bv) = octets
  other_messages : ∀ slot, slot ≠ nextControlSlot ip →
    ip'.host.icmp.queue.val[slot]? = ip.host.icmp.queue.val[slot]?
  other_octets : ∀ k, k < nextControlSlot ip * ip.host.icmp.size.val ∨
      nextControlSlot ip * ip.host.icmp.size.val + octets.length ≤ k →
    ip'.host.icmp.bytes.val[k]? = ip.host.icmp.bytes.val[k]?

/-- The stack `out` is `s` but for IP's two group tables and its control ring. -/
def MulticastKept (s out : Stack R MB) : Prop :=
  out = { s with ip := { s.ip with host := { s.ip.host with
    groups4 := out.ip.host.groups4, groups4_len := out.ip.host.groups4_len
    groups6 := out.ip.host.groups6, groups6_len := out.ip.host.groups6_len
    icmp := out.ip.host.icmp } } }

/-- What a successful group call answers (`joined`), returns (`out`) and leaves owed (`after`)
when `owed` was owed before.
* `refused`: the stack is the one before.
* `ringFull`: the groups are as the call says, and the ring had no place: it is unchanged, and no
  message exists.
* `queued`: the call's one message is owed, last. -/
inductive MulticastReceipt (call : MulticastCall) (s : Stack R MB)
    (owed : List StackBoundary.Frame) : Bool → Stack R MB → List StackBoundary.Frame → Prop where
  | refused (groups : call.Groups s.ip s.ip false) : MulticastReceipt call s owed false s owed
  | ringFull (out : Stack R MB) (groups : call.Groups s.ip out.ip true)
      (kept : MulticastKept s out) (full : s.ip.host.icmp.len = s.ip.host.icmp.count)
      (ring : out.ip.host.icmp = s.ip.host.icmp) : MulticastReceipt call s owed true out owed
  | queued (out : Stack R MB) (groups : call.Groups s.ip out.ip true)
      (kept : MulticastKept s out)
      (appended : ControlAppended s.ip out.ip call.hop (call.octets s.ip)) :
      MulticastReceipt call s owed true out (owed ++ [call.frame s.ip])

/-- What the call reads of IP: the two tables fit, the ring owes `owed`, and a ring slot holds
the longest of the four messages. -/
structure MulticastReady (ip : StackDriven.IpState R MB) (owed : List StackBoundary.Frame) :
    Prop where
  groups4 : ip.host.groups4_len.val ≤ 8
  groups6 : ip.host.groups6_len.val ≤ 8
  addresses4 : ip.host.v4_len.val ≤ 4
  addresses6 : ip.host.v6_len.val ≤ 4
  countHalf : ip.host.icmp.count.val + ip.host.icmp.count.val ≤ Usize.max
  slot : 68 ≤ ip.host.icmp.size.val
  owes : IpLayerQueue.Owes (ipMem R MB) ip.host.icmp owed

/-- The octets are the RFC message of the call, from the source IP holds for it. -/
inductive MulticastMessage (cfg : Ipv6Config) (ip : StackDriven.IpState R MB) :
    MulticastCall → List UInt8 → Prop where
  | join4 (group : U32) (octets : List UInt8) (d : Ipv4Datagram)
      (encodes : Ipv4Encodes d octets) (source : d.header.src = (multicastSource4 ip).bv)
      (plain : d.header.options = [])
      (report : Igmp2JoinReport group.bv d.header.dst d.header.ttl.toNat d.header.protocol.toNat
        d.payload) : MulticastMessage cfg ip (.join4 group) octets
  | leave4 (group : U32) (octets : List UInt8) (d : Ipv4Datagram)
      (encodes : Ipv4Encodes d octets) (source : d.header.src = (multicastSource4 ip).bv)
      (plain : d.header.options = [])
      (leave : Igmp2LeaveMessage group.bv d.header.dst d.header.ttl.toNat
        d.header.protocol.toNat d.payload) : MulticastMessage cfg ip (.leave4 group) octets
  | join6 (group : U128) (octets : List UInt8) (p : Ipv6Packet)
      (encodes : Ipv6Encodes cfg p octets) (source : p.header.src = (multicastSource6 ip).bv)
      (plain : p.exts = [])
      (report : Mld2JoinReport p.header.src p.header.dst group.bv p.header.hopLimit.toNat
        p.header.nextHeader.toNat p.body) : MulticastMessage cfg ip (.join6 group) octets
  | leave6 (group : U128) (octets : List UInt8) (p : Ipv6Packet)
      (encodes : Ipv6Encodes cfg p octets) (source : p.header.src = (multicastSource6 ip).bv)
      (plain : p.exts = [])
      (report : Mld2LeaveReport p.header.src p.header.dst group.bv p.header.hopLimit.toNat
        p.header.nextHeader.toNat p.body) : MulticastMessage cfg ip (.leave6 group) octets

end StackGlue.Poll
