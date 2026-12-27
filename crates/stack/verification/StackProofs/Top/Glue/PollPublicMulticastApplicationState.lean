import StackProofs.Top.Glue.PollEntryIpConfigNative
import IpLayer.Top.Multicast.MessageOctets
import Ip.Spec.RouterAlert
import FictionetStack.Groups.Stack_join_group4
import FictionetStack.Groups.Stack_leave_group4
import FictionetStack.Groups.Stack_join_group6
import FictionetStack.Groups.Stack_leave_group6
import IpLayer.Top.Form.Groups

/-! What the public `Stack.join_group4`, `leave_group4`, `join_group6` and `leave_group6` do:
the group table they return, and the one IGMPv2 or MLDv2 message they leave in IP's control
ring, or none. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open FictionetSpec.Ip
open StackEffect.Tx (ipMem)
open IpLayerWire (addrOf)
open IpLayerTop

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

/-- The source of an MLDv2 Report: the first link-local address held, or `::`. -/
def multicastSource6 (ip : StackDriven.IpState R MB) : U128 := linkLocalSource6 (liveAddrs6 ip)

/-- The native call. -/
def _root_.IpLayerTop.MulticastCall.run (s : Stack R MB) : MulticastCall → Result (Bool × Stack R MB)
  | .join4 group => Stack.join_group4 s group
  | .leave4 group => Stack.leave_group4 s group
  | .join6 group => Stack.join_group6 s group
  | .leave6 group => Stack.leave_group6 s group

/-- The octets of the call's message. Its source is read from the addresses IP holds. -/
def _root_.IpLayerTop.MulticastCall.octets (ip : StackDriven.IpState R MB) : MulticastCall → List UInt8
  | .join4 group => igmpPacket .v2Report (multicastSource4 ip) group group
  | .leave4 group => igmpPacket .leave (multicastSource4 ip) igmp.ALL_ROUTERS group
  | .join6 group => mldPacket .changeToExclude (multicastSource6 ip) group
  | .leave6 group => mldPacket .changeToInclude (multicastSource6 ip) group

/-- The frame IP owes for the call. -/
def _root_.IpLayerTop.MulticastCall.frame (ip : StackDriven.IpState R MB) (call : MulticastCall) :
    StackBoundary.Frame :=
  ⟨addrOf call.hop, call.octets ip, 0⟩

/-- What the call does to the two group tables. The other family's table is the same array with
the same length. -/
def _root_.IpLayerTop.MulticastCall.Groups (ip ip' : StackDriven.IpState R MB) (joined : Bool) :
    MulticastCall → Prop
  | .join4 group =>
    GroupJoin (igmpReportableGroup group.bv) group 8 (liveGroups4 ip) joined (liveGroups4 ip') ∧
      ip'.host.groups6 = ip.host.groups6 ∧ ip'.host.groups6_len = ip.host.groups6_len
  | .leave4 group =>
    GroupLeave (igmpReportableGroup group.bv) group (liveGroups4 ip) joined (liveGroups4 ip') ∧
      ip'.host.groups6 = ip.host.groups6 ∧ ip'.host.groups6_len = ip.host.groups6_len
  | .join6 group =>
    GroupJoin (1280 ≤ ip.host.config.mtu.val ∧ mldReportableGroup group.bv) group 8 (liveGroups6 ip) joined (liveGroups6 ip') ∧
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

/-- What the call reads of IP: the two tables fit, the ring owes `owed`, and a ring slot holds the
IGMP messages, and the MLD message where IPv6 runs, as it does where an IPv6 group is held. -/
structure MulticastReady (ip : StackDriven.IpState R MB) (owed : List StackBoundary.Frame) :
    Prop where
  groups4 : ip.host.groups4_len.val ≤ 8
  groups6 : ip.host.groups6_len.val ≤ 8
  addresses4 : ip.host.v4_len.val ≤ 4
  addresses6 : ip.host.v6_len.val ≤ 4
  countHalf : ip.host.icmp.count.val + ip.host.icmp.count.val ≤ Usize.max
  slot : 32 ≤ ip.host.icmp.size.val
  slot6 : 1280 ≤ ip.host.config.mtu.val → 76 ≤ ip.host.icmp.size.val
  held6 : liveGroups6 ip ≠ [] → 1280 ≤ ip.host.config.mtu.val
  owes : IpLayerQueue.Owes (ipMem R MB) ip.host.icmp owed

/-- The octets are the RFC message of the call, from the source IP holds for it. -/
inductive MulticastMessage (cfg : Ipv6Config) (ip : StackDriven.IpState R MB) :
    MulticastCall → List UInt8 → Prop where
  | join4 (group : U32) (octets : List UInt8) (d : Ipv4Datagram)
      (encodes : Ipv4Encodes d octets) (source : d.header.src = (multicastSource4 ip).bv)
      (options : d.header.options = [.routerAlert 0#16]) (alert : Igmp2RouterAlert d)
      (report : Igmp2JoinReport group.bv d.header.dst d.header.ttl.toNat d.header.protocol.toNat
        d.payload) : MulticastMessage cfg ip (.join4 group) octets
  | leave4 (group : U32) (octets : List UInt8) (d : Ipv4Datagram)
      (encodes : Ipv4Encodes d octets) (source : d.header.src = (multicastSource4 ip).bv)
      (options : d.header.options = [.routerAlert 0#16]) (alert : Igmp2RouterAlert d)
      (leave : Igmp2LeaveMessage group.bv d.header.dst d.header.ttl.toNat
        d.header.protocol.toNat d.payload) : MulticastMessage cfg ip (.leave4 group) octets
  | join6 (group : U128) (octets : List UInt8) (p : Ipv6Packet) (protocol offset : Nat)
      (encodes : Ipv6Encodes cfg p octets) (source : p.header.src = (multicastSource6 ip).bv)
      (extensions : p.exts = [⟨40, .hopByHop [.routerAlert 0#16, .padN []], nhIcmpv6⟩])
      (alert : MldRouterAlert p) (upper : p.tail = .upper protocol offset)
      (report : Mld2JoinReport p.header.src p.header.dst group.bv p.header.hopLimit.toNat
        protocol p.body) : MulticastMessage cfg ip (.join6 group) octets
  | leave6 (group : U128) (octets : List UInt8) (p : Ipv6Packet) (protocol offset : Nat)
      (encodes : Ipv6Encodes cfg p octets) (source : p.header.src = (multicastSource6 ip).bv)
      (extensions : p.exts = [⟨40, .hopByHop [.routerAlert 0#16, .padN []], nhIcmpv6⟩])
      (alert : MldRouterAlert p) (upper : p.tail = .upper protocol offset)
      (report : Mld2LeaveReport p.header.src p.header.dst group.bv p.header.hopLimit.toNat
        protocol p.body) : MulticastMessage cfg ip (.leave6 group) octets

end StackGlue.Poll
