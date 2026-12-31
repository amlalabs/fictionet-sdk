import Ip.Spec.Multicast
import IpLayer.Lemmas.Wire

/-! The calls that join and leave a multicast group: the group table after the call, and the
one IGMPv2 or MLDv2 message that is due for it. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_layer_ip
open FictionetSpec.Ip
open IpLayerWire (addrOf)

set_option autoImplicit false

namespace IpLayerTop

/-- The first link-local address of `held`, or `::` when there is none. -/
def linkLocalSource6 : List Cidr6 → U128
  | [] => 0#u128
  | held :: rest =>
    if MulticastWire.v6IsLinkLocal held.address.bv.toNat = true then held.address
    else linkLocalSource6 rest

/-- The 32 octets of an IGMPv2 message in IPv4: Identification 0, Don't Fragment, Time to Live 1,
protocol 2, and the Router Alert option. -/
def igmpPacket (kind : Igmp2Kind) (src dst group : U32) : List UInt8 :=
  withChecksum ([0x46, 0, 0, 32, 0, 0, 0x40, 0, 1, 2, 0, 0] ++ natBytes 4 src.val ++
    natBytes 4 dst.val ++ [0x94, 4, 0, 0]) 10 ++
  withChecksum ([UInt8.ofNat kind.wireType, 0, 0, 0] ++ natBytes 4 group.val) 2

/-- The 76 octets of an MLDv2 Report with one record in IPv6: Hop Limit 1, to ff02::16, behind a
Hop-by-Hop Options header with the Router Alert of MLD and two octets of padding. -/
def mldPacket (kind : Mld2RecordType) (src group : U128) : List UInt8 :=
  [0x60, 0, 0, 0, 0, 36, 0, 1] ++ natBytes 16 src.val ++ natBytes 16 mldAllMldv2Routers.toNat ++
  [58, 0, 5, 2, 0, 0, 1, 0] ++
  (withChecksum (pseudoHeader6 src.bv mldAllMldv2Routers 28 58 ++
    [143, 0, 0, 0, 0, 0, 0, 1, UInt8.ofNat kind.wireType, 0, 0, 0] ++ natBytes 16 group.val)
    42).drop 40

/-- One of the four public group calls. -/
inductive MulticastCall where
  | join4 (group : U32)
  | leave4 (group : U32)
  | join6 (group : U128)
  | leave6 (group : U128)

/-- The next hop the native call stores with its message. -/
def MulticastCall.hop : MulticastCall → addresses.Address
  | .join4 group => .V4 (core.num.U32.to_be_bytes group)
  | .leave4 _ => .V4 (core.num.U32.to_be_bytes igmp.ALL_ROUTERS)
  | .join6 _ | .leave6 _ => .V6 (core.num.U128.to_be_bytes mld.ALL_MLDV2_ROUTERS)

/-- The group a call names: whether it is an IPv6 group, and its number. -/
def MulticastCall.names : MulticastCall → Bool × Nat
  | .join4 group | .leave4 group => (false, group.val)
  | .join6 group | .leave6 group => (true, group.val)

/-- The reports still due once that of `call` is: last, and in place of one still due about the same group. Linux keeps one record
for a group too: a leave adds it (`igmpv3_add_delrec`, `mld_add_delrec`), and a join before it went takes it out
(`igmpv3_del_delrec`, `mld_del_delrec`). -/
def MulticastCall.reportedLast (call : MulticastCall) (due : List MulticastCall) : List MulticastCall :=
  due.filter (fun old => decide (old.names ≠ call.names)) ++ [call]

/-- The groups left whose report is still due. -/
def leaving4 (due : List MulticastCall) : List U32 := due.filterMap fun | .leave4 group => some group | _ => none
def leaving6 (due : List MulticastCall) : List U128 := due.filterMap fun | .leave6 group => some group | _ => none

/-- A join of `group` at the table `old` of at most `room` groups, `leaving` being those left whose report is still due: the answer and
the table after. A group already joined answers `true` and the table stays. The host has places for `2 * room` reports: a join that
would need one more is refused, so none that is due is lost. -/
inductive GroupJoin {α : Type} (reportable : Prop) (group : α) (room : Nat) (leaving old : List α) :
    Bool → List α → Prop where
  | notReportable (no : ¬ reportable) : GroupJoin reportable group room leaving old false old
  | tableFull (yes : reportable) (absent : group ∉ old)
      (full : old.length = room ∨ (group ∉ leaving ∧ 2 * room ≤ old.length + leaving.length)) :
      GroupJoin reportable group room leaving old false old
  | already (yes : reportable) (held : group ∈ old) : GroupJoin reportable group room leaving old true old
  | added (yes : reportable) (absent : group ∉ old) (space : old.length < room)
      (place : group ∈ leaving ∨ old.length + leaving.length < 2 * room) :
      GroupJoin reportable group room leaving old true (old ++ [group])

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

/-- The octets of a group call's message, from the addresses held. -/
def MulticastCall.octetsFrom (addrs4 : List Cidr4) (addrs6 : List Cidr6) :
    MulticastCall → List UInt8
  | .join4 group => igmpPacket .v2Report ((addrs4.head?.map (·.address)).getD 0#u32) group group
  | .leave4 group =>
    igmpPacket .leave ((addrs4.head?.map (·.address)).getD 0#u32) igmp.ALL_ROUTERS group
  | .join6 group => mldPacket .changeToExclude (linkLocalSource6 addrs6) group
  | .leave6 group => mldPacket .changeToInclude (linkLocalSource6 addrs6) group

/-- The frame the report of a group call leaves in. -/
def MulticastCall.frameFrom (addrs4 : List Cidr4) (addrs6 : List Cidr6) (call : MulticastCall) :
    StackBoundary.Frame :=
  ⟨addrOf call.hop, call.octetsFrom addrs4 addrs6, 0⟩

/-- What a group call answers at the link MTU `mtu`, with the reports `due` before it, and the two tables after it. No IPv6 group is
joined on a link that does not carry IPv6 (RFC 8200 section 5, a link MTU of 1280 or more). -/
def MulticastCall.Tables (mtu : Usize) (due : List MulticastCall) (old4 : List U32) (old6 : List U128) (answer : Bool) (new4 : List U32)
    (new6 : List U128) : MulticastCall → Prop
  | .join4 group => GroupJoin (igmpReportableGroup group.bv) group 8 (leaving4 due) old4 answer new4 ∧ new6 = old6
  | .leave4 group => GroupLeave (igmpReportableGroup group.bv) group old4 answer new4 ∧ new6 = old6
  | .join6 group =>
    GroupJoin (1280 ≤ mtu.val ∧ mldReportableGroup group.bv) group 8 (leaving6 due) old6 answer new6 ∧ new4 = old4
  | .leave6 group => GroupLeave (mldReportableGroup group.bv) group old6 answer new6 ∧ new4 = old4

end IpLayerTop
