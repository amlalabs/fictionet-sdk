import RfcFormIpHost
import LayerRfc
import FictionetInterfacePackets
import FictionetInterfaceDatagrams

/-! # Shared `Machines.Reading` and configuration view for `crates/layers/ip` against `Whole.whole`

Lives in `core/verification/rfc-form` so every top theorem over `crates/layers/ip`
uses one shared, pinned `Reading` (satisfies `#stack_shape` Check C3 and
`#rfc_acceptance` Check 2) without depending on `FictionetLayerIp`. -/

open Aeneas Aeneas.Std
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace RfcFormIpReading

/-- Maximum IP packet length in octets (16-bit IPv4 Total Length / IPv6
non-jumbogram upper bound, RFC 791 section 3.1 / RFC 8200 section 3). -/
def ipMaxPacketLen : Nat := 65535

/-- Wire octets of a translated `List U8`. -/
def ipWire (l : List U8) : List UInt8 :=
  l.map (fun x : U8 => UInt8.ofBitVec x.bv)

/-- Wire octets of a translated `Address`. -/
def ipAddrOf : fictionet_core.addresses.Address → List UInt8
  | .V4 x => ipWire x.val
  | .V6 x => ipWire x.val

/-- `StackBoundary.LinkCast` of a translated `LinkCast`. -/
def ipCastOf : fictionet_interface_packets.LinkCast → StackBoundary.LinkCast
  | .Unicast => .unicast
  | .Multicast => .multicast
  | .Broadcast => .broadcast

/-- `StackBoundary.SendRefusal` of a translated `SendRefusal`. -/
def ipSendRefusalOf : fictionet_interface_datagrams.SendRefusal → StackBoundary.SendRefusal
  | .Arguments => .arguments
  | .NoRoute => .noRoute
  | .TooLarge _ => .tooLarge
  | .LocalNetwork => .localNetwork
  | .AddressUnreachable6 => .addressUnreachable6

/-- A translated `LinkParameters` read as `StackBoundary.LinkParameters`
(RFC 4861 6.3.2 `LinkMTU` and `CurHopLimit`, and the default router, RFC
4861 6.3.6; the router zero is none). -/
def ipLinkParametersOf (p : fictionet_interface_packets.LinkParameters) :
    StackBoundary.LinkParameters :=
  ⟨p.link_mtu.val, p.cur_hop_limit.val,
    if p.router = 0#u128 then none else some (natBytes 16 p.router.val)⟩

/-- A translated `AddressReport` read as `StackBoundary.AddressReport`. -/
def ipAddressReportOf : fictionet_interface_packets.AddressReport → StackBoundary.AddressReport
  | .Assigned a => .assigned (natBytes 16 a.val)
  | .Duplicate a d => .duplicate (natBytes 16 a.val) d
  | .Deprecated a => .deprecated (natBytes 16 a.val)
  | .Preferred a => .preferred (natBytes 16 a.val)
  | .Invalid a => .invalid (natBytes 16 a.val)

/-- 32-bit IPv4 prefix mask for prefix length `k`. -/
def ipMask4 (k : Nat) : BitVec 32 :=
  if k = 0 then (0#32 : BitVec 32)
  else if k ≥ 32 then BitVec.allOnes 32
  else BitVec.allOnes 32 <<< (32 - k)

/-- 128-bit IPv6 prefix mask for prefix length `k`. -/
def ipMask6 (k : Nat) : BitVec 128 :=
  if k = 0 then (0#128 : BitVec 128)
  else if k ≥ 128 then BitVec.allOnes 128
  else BitVec.allOnes 128 <<< (128 - k)

/-- Directed broadcast address of an IPv4 `(address, prefix)` entry. -/
def ipDirected (addr : U32) (pfx : U8) : BitVec 32 :=
  (addr.bv &&& ipMask4 pfx.val) ||| ~~~(ipMask4 pfx.val)

/-- The local representation of an IPv6 path `crates/layers/ip` keeps its PMTU under
(RFC 8201 5.2): the Path MTU entry its destination picks, `destination % 61`
(`fictionet_layer_ip.pmtu6_slot`). -/
def ipPmtuPath6 (k : PathKey) : PathKey :=
  ⟨true, [], [UInt8.ofNat (beNat k.destination 0 16 % 61)], 0⟩

/-- The IPv4 reassembly timeouts in milliseconds the IP layer takes: positive
(RFC 1122 3.3.2: "There MUST be a reassembly timeout") and at most half of
`u64::MAX`, so a deadline `now + timeout` fits. `Ip::build` refuses a
configuration with any other, and `Ip::set_reassembly_timeout_ms` refuses any
other and keeps the timeout it had. -/
def reassemblyTimeoutOk (ms : Nat) : Bool :=
  decide (0 < ms ∧ ms ≤ U64.max / 2)

/-- The IPv4 default gateway a number names: none for zero, else its octets. -/
def ipGateway4 (gateway4 : U32) : Option (List UInt8) :=
  if gateway4 = 0#u32 then none else some (natBytes 4 gateway4.val)

/-- The Redirect a caller took out, in octets. -/
def ipTakenRedirect : U32 × U32 × U8 × U32 × U32 → Whole.TakenRedirect
  | (source, destination, tos, gateway, router) =>
    { key := ⟨false, natBytes 4 source.val, natBytes 4 destination.val, tos.val⟩
      gateway := natBytes 4 gateway.val
      before := some (natBytes 4 router.val) }

/-- The `rfc/ip` `HostConfig` of the IP layer's configuration for the IPv6
addresses `held` (each as its octets and prefix length), the default router
`router` and the IPv4 default gateway `gateway4`: `ipHostOf` with those IPv6
addresses, that router and that gateway. -/
def ipHostAt (hopLimit : U8) (mtu : Usize)
    (e4 : List (U32 × U8)) (g4 : List U32) (g6 : List U128)
    (held : List (List UInt8 × Nat)) (router gateway4 : Option (List UInt8)) (loopback : Bool)
    (reasmMs : Nat) : HostConfig where
  local4 := fun a => e4.any (fun e => a == natBytes 4 e.1.val)
  broadcast4 := fun a => e4.any (fun e =>
    decide (e.2.val < 31) && a == natBytes 4 (ipDirected e.1 e.2).toNat)
  groups4 := fun a =>
    a == ([224, 0, 0, 1] : List UInt8) || g4.any (fun g => a == natBytes 4 g.val)
  own6 := fun a => held.any (fun e => a == e.1)
  anycast6 := fun _ => false
  groups6 := fun a =>
    a == (([255, 1] : List UInt8) ++ List.replicate 13 (0 : UInt8) ++ [1]) ||
    a == (([255, 2] : List UInt8) ++ List.replicate 13 (0 : UInt8) ++ [1]) ||
    held.any (fun e =>
      a == (([255, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 255] : List UInt8) ++ e.1.drop 13)) ||
    g6.any (fun g => a == natBytes 16 g.val)
  upper4 := fun n => decide (n ≠ 1)
  upper6 := fun n => decide (n ≠ 58 ∧ n ≠ 50 ∧ n ≠ 51)
  upperHeader := fun n => if n = 58 then 4 else if n = 17 then 8 else if n = 6 then 20 else 0
  knownOption6 := fun _ => false
  masks4 := fun a => (e4.filter fun e => a == natBytes 4 e.1.val).map fun e => ipMask4 e.2.val
  onNet4 := fun a => e4.any (fun e =>
    (BitVec.ofNat 32 (be32 a 0) &&& ipMask4 e.2.val) == (e.1.bv &&& ipMask4 e.2.val))
  onLink6 := fun a => held.any (fun e =>
    (BitVec.ofNat 128 (beNat a 0 16) &&& ipMask6 e.2) ==
      (BitVec.ofNat 128 (beNat e.1 0 16) &&& ipMask6 e.2))
  gateways4 := gateway4.toList
  gateways6 := router.toList
  mtu4 := mtu.val
  mtu6 := mtu.val
  emtu4 := max ipv4MinReassembly mtu.val
  emtu6 := max ipv6MinReassembly mtu.val
  timeout4 := max 1 reasmMs
  timeoutOk := reassemblyTimeoutOk
  mdl := max 120000 (max 1 reasmMs)
  defaultTtl := hopLimit.val
  defaultHopLimit := hopLimit.val
  unreachable6 := true
  discover4 := false
  discover6 := true
  pmtuPath6 := ipPmtuPath6
  loopback := loopback
  rejectOwnSource4 := !loopback

/-- The IPv6 addresses and default router of the IP layer's configuration at
the start, as `Ip::build` (`held6`) sets them: the addresses it was built
with (at most `fictionet_layer_ip::CONFIGURED6`, eight: `Ip::build` refuses
more), held from the start and configured, each marked assigned and not
deprecated, and the configured gateway; no router named by the link yet.

Marking them assigned is the stated Duplicate Address Detection exception of
RFC 4862 5.4 for the addresses a host is built with: they are installed as
for an interface whose `DupAddrDetectTransmits` is zero (RFC 4862 5.1: no
DAD on its tentative addresses), so they are never tentative. A later report
of the link still marks one a duplicate or invalid (`Six.report`). This is
not the configuration path `Ip::configure6` (`configured6_of`) takes: that
path starts every entry unassigned and holds none until the link reports it
unique (RFC 4862 5.4). -/
def ipSixOf (gateway6 : U128) (e6 : List (U128 × U8)) : Whole.Six where
  configured := e6.map fun e => ⟨(natBytes 16 e.1.val, e.2.val), true, false, false⟩
  held := e6.map fun e => (natBytes 16 e.1.val, e.2.val)
  gateway := if gateway6 = 0#u128 then none else some (natBytes 16 gateway6.val)
  router := none

/-- The host of the IP layer's configuration: `ipHostAt` for each list of
IPv6 addresses and default router, starting from `ipSixOf`, with places for
`slots` datagrams in reassembly (`Limits::slots`). `grows` says that the memory of its messages may grow. -/
def ipHostsOf (gateway4 : U32) (gateway6 : U128) (hopLimit : U8) (mtu : Usize) (reasmMs : U64)
    (loopback : Bool) (e4 : List (U32 × U8)) (e6 : List (U128 × U8))
    (g4 : List U32) (g6 : List U128) (slots : Nat) (grows : Prop := False) : Whole.Hosts where
  hostAt := ipHostAt hopLimit mtu e4 g4 g6
  six₀ := ipSixOf gateway6 e6
  gateway4₀ := ipGateway4 gateway4
  loopback₀ := loopback
  timeout4₀ := reasmMs.val
  slots₀ := slots
  grows₀ := grows

/-- Where the memory never grows, they are the hosts that lose no message: every rule is what it is without `grows`. -/
theorem ipHostsOf_never_grows {grows : Result Bool} (never : Machines.Storage.NeverGrows grows) (gateway4 : U32) (gateway6 : U128)
    (hopLimit : U8) (mtu : Usize) (reasmMs : U64) (loopback : Bool) (e4 : List (U32 × U8)) (e6 : List (U128 × U8))
    (g4 : List U32) (g6 : List U128) (slots : Nat) :
    ipHostsOf gateway4 gateway6 hopLimit mtu reasmMs loopback e4 e6 g4 g6 slots (grows = .ok true) =
      ipHostsOf gateway4 gateway6 hopLimit mtu reasmMs loopback e4 e6 g4 g6 slots :=
  congrArg _ (eq_false fun may => Bool.false_ne_true (Library.ok_inj (never.symm.trans may)))

/-- The `rfc/ip` `HostConfig` read from the IP layer's configuration,
initial CIDR addresses, and multicast groups. The formal state records
the backing arena's payload capacity as `reassembly_data4`, and the IPv4
size query reads EMTU_R from it (`Whole.emtu4Of`). -/
def ipHostOf (gateway4 : U32) (gateway6 : U128) (hopLimit : U8) (mtu : Usize) (reasmMs : U64)
    (loopback : Bool) (e4 : List (U32 × U8)) (e6 : List (U128 × U8))
    (g4 : List U32) (g6 : List U128) : HostConfig where
  local4 := fun a => e4.any (fun e => a == natBytes 4 e.1.val)
  broadcast4 := fun a => e4.any (fun e =>
    decide (e.2.val < 31) && a == natBytes 4 (ipDirected e.1 e.2).toNat)
  groups4 := fun a =>
    a == ([224, 0, 0, 1] : List UInt8) || g4.any (fun g => a == natBytes 4 g.val)
  own6 := fun a => e6.any (fun e => a == natBytes 16 e.1.val)
  anycast6 := fun _ => false
  groups6 := fun a =>
    a == (([255, 1] : List UInt8) ++ List.replicate 13 (0 : UInt8) ++ [1]) ||
    a == (([255, 2] : List UInt8) ++ List.replicate 13 (0 : UInt8) ++ [1]) ||
    e6.any (fun e =>
      a == (([255, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 255] : List UInt8) ++
        (natBytes 16 e.1.val).drop 13)) ||
    g6.any (fun g => a == natBytes 16 g.val)
  upper4 := fun n => decide (n ≠ 1)
  upper6 := fun n => decide (n ≠ 58 ∧ n ≠ 50 ∧ n ≠ 51)
  upperHeader := fun n => if n = 58 then 4 else if n = 17 then 8 else if n = 6 then 20 else 0
  knownOption6 := fun _ => false
  masks4 := fun a => (e4.filter fun e => a == natBytes 4 e.1.val).map fun e => ipMask4 e.2.val
  onNet4 := fun a => e4.any (fun e =>
    (BitVec.ofNat 32 (be32 a 0) &&& ipMask4 e.2.val) == (e.1.bv &&& ipMask4 e.2.val))
  onLink6 := fun a => e6.any (fun e =>
    (BitVec.ofNat 128 (beNat a 0 16) &&& ipMask6 e.2.val) == (e.1.bv &&& ipMask6 e.2.val))
  gateways4 := if gateway4 = 0#u32 then [] else [natBytes 4 gateway4.val]
  gateways6 := if gateway6 = 0#u128 then [] else [natBytes 16 gateway6.val]
  mtu4 := mtu.val
  mtu6 := mtu.val
  emtu4 := max ipv4MinReassembly mtu.val
  emtu6 := max ipv6MinReassembly mtu.val
  timeout4 := max 1 reasmMs.val
  timeoutOk := reassemblyTimeoutOk
  mdl := max 120000 (max 1 reasmMs.val)
  defaultTtl := hopLimit.val
  defaultHopLimit := hopLimit.val
  unreachable6 := true
  discover4 := false
  discover6 := true
  pmtuPath6 := ipPmtuPath6
  loopback := loopback
  rejectOwnSource4 := !loopback

/-- The host choices fixed by `crates/layers/ip`. -/
def ipHostChoices : Whole.Choices where
  rejectSourceRoute4 := true
  timestamps := false
  timestampOption := true
  recognizes6 := fun _ => false
  burst := 9
  perSecond := 1
  fragments4 := true
  fragments6 := true
  dropDuplicates6 := true
  dropPartialOverlap4 := true
  jumbograms6 := false
  tickMs := 100
  restrictPmtuToTransportOrEchoReply := true
  pmtuLowerOnly6 := true
  lastFragmentHeader6 := some 128
  oneRedirect4 := true

/-- An input command recorded at IP's upper boundary. The interface sends the
one-way acquisition setting; transports query sizes or report a validated path;
the stack sets loopback (`Ip::set_loopback`), the IPv4 reassembly timeout
(`Ip::set_reassembly_timeout_ms`), `any_ip` (`Ip::set_any_ip`) and the IPv4
default gateway, zero for none, with the Redirect it took out before, if any: its
source, destination, TOS, gateway, and first hop without it
(`Ip::set_gateway4`). -/
inductive IpCall where
  | maxSizes (q : U32 × U32 × U8)
  | pathTooBig (t : fictionet_interface_datagrams.TooBig)
  | acquiring (enabled : Bool)
  | loopback (on : Bool)
  | reassemblyTimeout (ms : U64)
  | anyIp (on : Bool)
  | gateway4 (gateway : U32) (learned : Option (U32 × U32 × U8 × U32 × U32))

/-- The answer to an `IpCall`: the sizes, that the report was taken, or that
the reassembly timeout was refused. -/
inductive IpAnswer where
  | sizes (a : U32 × U32)
  | taken
  | refused

/-- A translated `TooBig` read as `rfc/ip`'s `PathReport`. IPv4's Next-Hop
MTU is a 16-bit field (RFC 1191 4), read as the low 16 bits the layer reads. -/
def ipReportOf (t : fictionet_interface_datagrams.TooBig) : Whole.PathReport where
  ipv6 := match t.destination with | .V6 _ => true | .V4 _ => false
  destination := ipAddrOf t.destination
  mtu := match t.destination with | .V6 _ => t.mtu.val | .V4 _ => t.mtu.val % 65536
  total := t.quoted.1.val
  header := t.quoted.2.val

/-- A translated `IpSend` with the octets of its unit, read as `rfc/ip`'s `Send`: the first
`rq.options` of them are the IP options, and the transport's datagram is behind them. -/
noncomputable def ipSendOf (rq : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading)
    (unit : List UInt8) : Send where
  ipv6 := match rq.destination with | .V6 _ => true | .V4 _ => false
  source := ipAddrOf rq.source
  destination := ipAddrOf rq.destination
  protocol := rq.protocol.val
  tos := rq.tos.val
  hopLimit := rq.hop_limit.map (·.val)
  dfMode := match rq.df_mode with
    | .Dont => .Dont
    | .Want => .Want
    | .Do => .Do
  options := optionsTaken (match rq.destination with | .V6 _ => true | .V4 _ => false)
    (unit.take (optionsLength rq.options.len.val unit))
  payload := unit.drop (optionsLength rq.options.len.val unit)
  initializing := rq.initializing
  receiverLimit := rq.receiver_limit.map (·.val)

/-- A translated `IpSend` whose payload is its length, read as `rfc/ip`'s
`SendRequest`: a SEND whose octets the transport has not written. -/
def ipRequestOf (rq : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading) : Whole.SendRequest where
  ipv6 := match rq.destination with | .V6 _ => true | .V4 _ => false
  source := ipAddrOf rq.source
  destination := ipAddrOf rq.destination
  protocol := rq.protocol.val
  tos := rq.tos.val
  hopLimit := rq.hop_limit.map (·.val)
  dfMode := match rq.df_mode with
    | .Dont => .Dont
    | .Want => .Want
    | .Do => .Do
  optionLength := rq.options.len.val
  length := rq.payload.val
  initializing := rq.initializing
  receiverLimit := rq.receiver_limit.map (·.val)

/-- The request with the octets `unit` is the SEND `ipSendOf` reads. -/
theorem ipRequestOf_send (rq : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading)
    (unit : List UInt8) : (ipRequestOf rq).send unit = ipSendOf rq unit := rfl

/-- Specific destination read off a translated `Specific`. -/
def ipSpecOf (dst : List UInt8) : fictionet_interface_datagrams.Specific → Option (List UInt8)
  | .Destination => some dst
  | .Own4 a => some (ipWire a.val)
  | .Unknown => none
  | .Acquiring => none

/-- A datagram taken for an address being acquired (RFC 2131 4.1; RFC 1122
3.2.2), `Specific::Acquiring`: it came in a link-layer unicast, it is a
unicast delivery, its destination is no directed broadcast, and no ICMP
error may answer it. -/
def ipAcquiringWire (d : fictionet_interface_datagrams.Datagram (Slice U8)) : Prop :=
  d.specific = .Acquiring →
    d.link = .Unicast ∧ d.delivery = .Unicast ∧ d.directed_broadcast = false ∧
      d.reply_allowed = false

/-- The typed facts of a datagram IP hands a transport are those of its own
octets `w` (RFC 1122 3.4: RECV's src, dst and TOS; RFC 8200 3, 7): the
version of its header names the endpoints' family, the endpoints are the
header's source and destination, the traffic class is the IPv4 TOS octet or
the IPv6 Traffic Class, the options or extension headers begin behind the
fixed header and end where the unit begins, and the delivery and source classes are those the
carrier's classifiers give for those endpoints, the link's cast and IP's
broadcast and anycast verdicts. A datagram taken while acquiring an address
is the separately stated case `ipAcquiringWire`. -/
def ipDatagramWire (d : fictionet_interface_datagrams.Datagram (Slice U8)) : Prop :=
  let w := ipWire d.packet.val
  (match d.endpoints with
   | .V4 source destination =>
       byteAt w 0 / 16 = 4 ∧ natBytes 4 source.val = source4 w ∧
         natBytes 4 destination.val = destination4 w ∧ d.traffic_class.val = v4Tos w ∧
         d.options_start = 20#u8 ∧ d.options_apart = 0#u16
   | .V6 source destination =>
       byteAt w 0 / 16 = 6 ∧ natBytes 16 source.val = source6 w ∧
         natBytes 16 destination.val = destination6 w ∧
         d.traffic_class.val = trafficClass6 w ∧ d.options_start = 40#u8 ∧ d.options_apart = 0#u16) ∧
  d.endpoints.delivery d.link d.directed_broadcast = Aeneas.Std.Result.ok d.delivery ∧
  d.endpoints.source_class d.source_directed_broadcast d.source_anycast =
    Aeneas.Std.Result.ok d.source_class ∧
  ipAcquiringWire d

/-- The typed facts of an ICMP error IP hands a transport are those of its own
octets `w` (RFC 1122 3.2.2; RFC 4443 2.4; RFC 792; RFC 4443 2.1): its ICMP
type, code and four type-specific octets are the message's first, second and
fifth to eighth octets at `start`; the message ends the packet; the quote `q`
starts eight octets into the message. For IPv4 the error's header is `start`
octets long and the quote is an IPv4 header whose addresses, Total Length and
header length the record carries, its protocol the quote's Protocol, the
quoted transport octets starting after
that header (or at the end of a quote cut inside it). For IPv6 the quote is
an IPv6 header whose addresses the record carries, with no IPv4 length, and
the quoted transport octets start at `upper`, the upper-layer header its chain
of extension headers reaches for the record's protocol. The record's 16-bit
quoted header length is that header's offset in the quote, modulo 2^16: the
offset itself for every quote shorter than 65536 octets, which is every quote
in a packet that is not an RFC 2675 jumbogram. -/
def ipErroredWire (e : fictionet_interface_datagrams.Errored (Slice U8)) : Prop :=
  let w := ipWire e.packet.val
  let q := w.drop (e.start.val + 8)
  e.icmp.kind.val = byteAt w e.start.val ∧
  e.icmp.code.val = byteAt w (e.start.val + 1) ∧
  ipWire e.icmp.rest.val = slice w (e.start.val + 4) 4 ∧
  e.end.val = w.length ∧
  match e.control_endpoints, e.quoted_endpoints with
  | .V4 source destination, .V4 quotedSource quotedDestination =>
      byteAt w 0 / 16 = 4 ∧ e.start.val = v4HeaderLen w ∧
        natBytes 4 source.val = source4 w ∧ natBytes 4 destination.val = destination4 w ∧
        natBytes 4 quotedSource.val = source4 q ∧
        natBytes 4 quotedDestination.val = destination4 q ∧
        e.quoted_ip_len.val = v4TotalLength q ∧ e.quoted_header_len.val = v4HeaderLen q ∧
        e.protocol.val = v4Protocol q ∧ e.upper.val = e.start.val + 8 + min (v4HeaderLen q) q.length
  | .V6 source destination, .V6 quotedSource quotedDestination =>
      byteAt w 0 / 16 = 6 ∧
        natBytes 16 source.val = source6 w ∧ natBytes 16 destination.val = destination6 w ∧
        natBytes 16 quotedSource.val = source6 q ∧
        natBytes 16 quotedDestination.val = destination6 q ∧
        e.quoted_ip_len.val = 0 ∧ e.start.val + 8 + 40 ≤ e.upper.val ∧
        e.quoted_header_len.val = (e.upper.val - (e.start.val + 8)) % 65536 ∧
        chainUpperAt (v6NextHeader q) 0 (q.drop 40) =
          some (e.protocol.val, e.upper.val - (e.start.val + 8) - 40)
  | _, _ => False

/-- How an IPv4 `Datagram (Slice U8)` stands for `rfc/ip`'s `Received`. -/
def ipReadDg4 (d : fictionet_interface_datagrams.Datagram (Slice U8)) (r : Received) : Prop :=
  let w := ipWire d.packet.val
  r.source = source4 w ∧
  r.destination = destination4 w ∧
  r.specificDestination = ipSpecOf (destination4 w) d.specific ∧
  r.bytes = slice w d.start.val (d.end.val - d.start.val) ∧
  r.options = passedOptions4 w ∧
  r.tos = UInt8.ofNat (v4Tos w) ∧
  r.replyAllowed = d.reply_allowed ∧
  r.directedBroadcast = d.directed_broadcast ∧
  r.link = ipCastOf d.link ∧
  r.sourceDirectedBroadcast = d.source_directed_broadcast ∧
  r.fromOutside = d.from_outside ∧
  r.sourceAnycast = d.source_anycast ∧
  (∃ source destination, d.endpoints = .V4 source destination) ∧
  (d.specific ≠ .Acquiring → d.endpoints.delivery d.link d.directed_broadcast = Aeneas.Std.Result.ok d.delivery) ∧
  ipDatagramWire d

/-- The quoted endpoints a typed ICMP error records sit at the header offsets
of the original header it quotes: octets 12 to 20 of an IPv4 header (RFC 791
3.1), 8 to 40 of an IPv6 header (RFC 8200 3). -/
def ipQuoteAt (v4 : Bool) (header : Slice U8) :
    fictionet_interface_datagrams.DatagramEndpoints → Prop
  | .V4 source destination => v4 = true ∧ 20 ≤ header.length ∧
      (core.num.U32.to_be_bytes source).val = (header.val.drop 12).take 4 ∧
      (core.num.U32.to_be_bytes destination).val = (header.val.drop 16).take 4
  | .V6 source destination => v4 = false ∧ 40 ≤ header.length ∧
      (core.num.U128.to_be_bytes source).val = (header.val.drop 8).take 16 ∧
      (core.num.U128.to_be_bytes destination).val = (header.val.drop 24).take 16

/-- A typed ICMP error's quoted endpoints and message kind are those of its
octets: the endpoints those of the original header it quotes, the kind the
message's first octet. -/
def ipCoherentError (e : fictionet_interface_datagrams.Errored (Slice U8)) : Prop :=
  (∀ original, fictionet_interface_datagrams.ErroredSharedASliceU8.original_header e = Result.ok original →
    ipQuoteAt (match e.control_endpoints with | .V4 _ _ => true | .V6 _ _ => false)
      original e.quoted_endpoints) ∧
  ∀ bytes, fictionet_interface_datagrams.ErroredSharedASliceU8.bytes e = Result.ok bytes →
    e.icmp.kind = bytes.val.headD 0#u8

/-- How an IPv4 `Errored (Slice U8)` stands for `rfc/ip`'s `Error`. -/
def ipReadErr4 (e : fictionet_interface_datagrams.Errored (Slice U8))
    (r : FictionetSpec.Ip.Host.Error) : Prop :=
  let w := ipWire e.packet.val
  let bytes := slice w e.start.val (e.end.val - e.start.val)
  20 ≤ e.start.val ∧
  e.start.val + 8 ≤ e.upper.val ∧
  e.upper.val ≤ e.end.val ∧
  e.end.val = e.packet.length ∧
  byteAt w 0 / 16 = 4 ∧
  r.control.ipv6 = false ∧
  r.control.source = source4 w ∧
  r.control.destination = destination4 w ∧
  r.control.hopLimit = e.hop_limit.val ∧
  r.control.fragmentHeader = e.fragment_header ∧
  r.control.header = slice w 0 e.start.val ∧
  r.control.specDest = ipSpecOf (destination4 w) e.specific ∧
  r.control.bytes = bytes ∧
  r.protocol = e.protocol.val ∧
  r.originalHeader = slice w (e.start.val + 8) (e.upper.val - (e.start.val + 8)) ∧
  r.quoted = slice w e.upper.val (e.end.val - e.upper.val) ∧
  r.message = FictionetSpec.Ip.Host.IcmpMessage.v4 (icmp4Message bytes) ∧
  ipCoherentError e ∧
  ipErroredWire e

/-- How an IPv6 `Datagram (Slice U8)` stands for `rfc/ip`'s `Received`. -/
def ipReadDg6 (d : fictionet_interface_datagrams.Datagram (Slice U8)) (r : Received) : Prop :=
  let w := ipWire d.packet.val
  r.source = source6 w ∧
  r.destination = destination6 w ∧
  r.specificDestination = ipSpecOf (destination6 w) d.specific ∧
  r.bytes = slice w d.start.val (d.end.val - d.start.val) ∧
  r.options = extensionHeaders6 w d.start.val ∧
  r.tos = UInt8.ofNat (trafficClass6 w) ∧
  r.replyAllowed = d.reply_allowed ∧
  r.directedBroadcast = d.directed_broadcast ∧
  r.link = (match d.link with | .Unicast => StackBoundary.LinkCast.unicast | _ => StackBoundary.LinkCast.multicast) ∧
  r.sourceDirectedBroadcast = d.source_directed_broadcast ∧
  r.fromOutside = d.from_outside ∧
  r.sourceAnycast = d.source_anycast ∧
  (∃ source destination, d.endpoints = .V6 source destination) ∧
  d.directed_broadcast = false ∧
  d.endpoints.delivery d.link d.directed_broadcast = Aeneas.Std.Result.ok d.delivery ∧
  ipDatagramWire d

/-- How an IPv6 `Errored (Slice U8)` stands for `rfc/ip`'s `Error`. -/
def ipReadErr6 (e : fictionet_interface_datagrams.Errored (Slice U8))
    (r : FictionetSpec.Ip.Host.Error) : Prop :=
  let w := ipWire e.packet.val
  let bytes := slice w e.start.val (e.end.val - e.start.val)
  40 ≤ e.start.val ∧
  e.start.val + 8 ≤ e.upper.val ∧
  e.upper.val ≤ e.end.val ∧
  e.end.val = e.packet.length ∧
  byteAt w 0 / 16 = 6 ∧
  r.control.ipv6 = true ∧
  r.control.source = source6 w ∧
  r.control.destination = destination6 w ∧
  r.control.hopLimit = e.hop_limit.val ∧
  r.control.fragmentHeader = e.fragment_header ∧
  r.control.header = slice w 0 e.start.val ∧
  r.control.specDest = ipSpecOf (destination6 w) e.specific ∧
  r.control.bytes = bytes ∧
  r.protocol = e.protocol.val ∧
  r.originalHeader = slice w (e.start.val + 8) (e.upper.val - (e.start.val + 8)) ∧
  r.quoted = slice w e.upper.val (e.end.val - e.upper.val) ∧
  r.message = FictionetSpec.Ip.Host.IcmpMessage.v6 (icmp6Message bytes) ∧
  ipCoherentError e ∧
  ipErroredWire e

/-- A translated `Errored (Slice U8)` read as `rfc/ip`'s `Error`, field by
field as `ipReadErr4` (control endpoints IPv4) or `ipReadErr6` (IPv6) relate
them. -/
def ipErrorOf (e : fictionet_interface_datagrams.Errored (Slice U8)) :
    FictionetSpec.Ip.Host.Error :=
  let w := ipWire e.packet.val
  let bytes := slice w e.start.val (e.end.val - e.start.val)
  let v6 := match e.control_endpoints with | .V4 _ _ => false | .V6 _ _ => true
  { control :=
      { ipv6 := v6
        source := if v6 then source6 w else source4 w
        destination := if v6 then destination6 w else destination4 w
        hopLimit := e.hop_limit.val
        fragmentHeader := e.fragment_header
        header := slice w 0 e.start.val
        specDest := ipSpecOf (if v6 then destination6 w else destination4 w) e.specific
        bytes := bytes }
    protocol := e.protocol.val
    originalHeader := slice w (e.start.val + 8) (e.upper.val - (e.start.val + 8))
    quoted := slice w e.upper.val (e.end.val - e.upper.val)
    message := if v6 then FictionetSpec.Ip.Host.IcmpMessage.v6 (icmp6Message bytes)
      else FictionetSpec.Ip.Host.IcmpMessage.v4 (icmp4Message bytes) }

/-- The error a transport hands back is the one IP passed up: every `Error`
that `ipReadErr4` or `ipReadErr6` relates to `e` is `ipErrorOf e`. -/
theorem ipErrorOf_of_read (e : fictionet_interface_datagrams.Errored (Slice U8))
    (r : FictionetSpec.Ip.Host.Error) (read : ipReadErr4 e r ∨ ipReadErr6 e r) :
    r = ipErrorOf e := by
  obtain ⟨⟨ipv6, source, destination, hopLimit, fragmentHeader, header, specDest, bytes⟩,
    protocol, originalHeader, quoted, message⟩ := r
  rcases read with
    ⟨_, _, _, _, version, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, _, wire⟩ |
    ⟨_, _, _, _, version, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, _, wire⟩
  · obtain ⟨_, _, _, _, wire⟩ := wire
    rcases controlEq : e.control_endpoints with ⟨s, d⟩ | ⟨s, d⟩ <;>
      rcases quotedEq : e.quoted_endpoints with ⟨qs, qd⟩ | ⟨qs, qd⟩ <;>
      simp only [controlEq, quotedEq] at wire
    · simp only [ipErrorOf, controlEq] at *
      subst_vars
      simp
    · exact absurd (version.symm.trans wire.1) (by decide)
  · obtain ⟨_, _, _, _, wire⟩ := wire
    rcases controlEq : e.control_endpoints with ⟨s, d⟩ | ⟨s, d⟩ <;>
      rcases quotedEq : e.quoted_endpoints with ⟨qs, qd⟩ | ⟨qs, qd⟩ <;>
      simp only [controlEq, quotedEq] at wire
    · exact absurd (version.symm.trans wire.1) (by decide)
    · simp only [ipErrorOf, controlEq] at *
      subst_vars
      simp


/-- Shared `Machines.Reading` relating `crates/layers/ip`'s translated boundary items
(including RFC 1122 3.4 `GET_MAXSIZES` calls) to `Whole.whole`. -/
noncomputable def ipReading :
    Machines.Reading
      Whole.Below Whole.Up Whole.FromTransport Whole.Down
      (Machines.Calls.Took (fictionet_interface_packets.ToIp (Slice U8))
        fictionet_interface_datagrams.SendRefusal)
      (Machines.Calls.Told
        (fictionet_interface_datagrams.Up
          (fictionet_interface_datagrams.Datagram (Slice U8))
          (fictionet_interface_datagrams.Errored (Slice U8)))
        IpAnswer fictionet_interface_datagrams.SendRefusal)
      (Machines.Calls.Asked
        (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading)
        (fictionet_core.layer.PairRefusal
          (fictionet_interface_datagrams.Up
            (fictionet_interface_datagrams.Datagram (Slice U8))
            (fictionet_interface_datagrams.Errored (Slice U8)))
          (fictionet_interface_datagrams.PortUnreachable
            (fictionet_interface_datagrams.Datagram (Slice U8))))
        IpCall)
      (Machines.Calls.Item (fictionet_interface_packets.Frame U32)
        fictionet_interface_packets.Taken) where
  below := fun _ x =>
    match x with
    | .record (.Packet (.Ipv4 b link)) => .input (.ipv4 (ipWire b.val) (ipCastOf link))
    | .record (.Packet (.Ipv6 b mc)) => .input (.ipv6 (ipWire b.val) mc)
    | .record (.Packet (.Failure f)) => .input (.failure
        { ipv6 := match f.destination with | .V6 _ => true | .V4 _ => false
          source := ipAddrOf f.source
          destination := ipAddrOf f.destination
          tos := f.tos.val
          nextHop := ipAddrOf f.next_hop })
    | .record (.Unreachable u) =>
        .unreachable (ipAddrOf u.next_hop) (match u.reason with | .NoAnswer => true | _ => false)
    | .record (.Parameters l) => .linkParameters (ipLinkParametersOf l)
    | .record (.Address r) => .linkAddress (ipAddressReportOf r)
    | .never f => .unsent (ipSendRefusalOf f)
  above := fun _ w =>
    match w with
    | .unit rq octets => .send (ipSendOf rq (ipWire octets))
    | .request rq => .request (ipRequestOf rq)
    | .refusal why =>
        match why with
        | .Neither (.Upward (.Transport _ d)) =>
            .handBack (ipWire d.packet.val) (ipCastOf d.link) .noTransport
        | .Neither (.Upward (.Error pr e)) => .errorBack pr.val (ipErrorOf e)
        | .Neither (.ProbeDue pr n) =>
            .probeBack pr.val (ipAddrOf n.source) (ipAddrOf n.destination) n.tos.val n.mtu.val
        | .Refused pu =>
            .handBack (ipWire pu.datagram.packet.val) (ipCastOf pu.datagram.link) .noPort
    | .call (.maxSizes q) => .maxSizes ⟨false, natBytes 4 q.1.val, natBytes 4 q.2.1.val, q.2.2.val⟩
    | .call (.pathTooBig t) => .pathTooBig (ipReportOf t)
    | .call (.acquiring enabled) => .setAcquiring4 enabled
    | .call (.loopback on) => .setLoopback on
    | .call (.reassemblyTimeout ms) => .setReassemblyTimeout ms.val
    | .call (.anyIp on) => .setAnyIp on
    | .call (.gateway4 g learned) => .setGateway4 (ipGateway4 g) (learned.map ipTakenRedirect)
  up := fun t u =>
    match t, u with
    | .record (.Upward (.Transport pr d)), .upward (.transport pr' r) =>
        pr.val = pr' ∧ (ipReadDg4 d r ∨ ipReadDg6 d r)
    | .record (.Upward (.Error pr e)), .upward (.error pr' r) =>
        pr.val = pr' ∧ (ipReadErr4 e r ∨ ipReadErr6 e r)
    | .never f, .refused f' => f' = ipSendRefusalOf f
    | .answer (.sizes ans), .maxSizes mmsR mmsS => ans.1.val = mmsR ∧ ans.2.val = mmsS
    | .answer .taken, .pathTaken => True
    | .answer .refused, .timeoutRefused => True
    | _, _ => False
  down := fun d o =>
    match d, o with
    | .unit rd octets, .frame f => f = ⟨ipAddrOf rd.next_hop, ipWire octets, rd.tos.val⟩
    | .request rd, .request nh bytes tos =>
        nh = ipAddrOf rd.next_hop ∧ bytes = rd.bytes.val ∧ tos = rd.tos.val
    | _, _ => False
  released := some .releaseHeld

/-- Lower refusal relation: `Ip::arrive` never returns `Arrival::Refused`. -/
def ipBack (_ : fictionet_interface_packets.Taken)
    (_ : fictionet_interface_packets.ToIp (Slice U8)) : Prop :=
  True

/-- A transport datagram offered through the IP reading is classified for the
same endpoints and link. IPv6 never carries an IPv4 directed broadcast. -/
theorem ipReading_transport_delivery
    (dg : fictionet_interface_datagrams.Datagram (Slice U8)) (protocol : U8)
    (observed : Whole.Up)
    (read : ipReading.up (.record (.Upward (.Transport protocol dg))) observed)
    (ordinary : dg.specific ≠ .Acquiring) :
    dg.endpoints.delivery dg.link dg.directed_broadcast = Aeneas.Std.Result.ok dg.delivery ∧
      (∀ source destination, dg.endpoints = .V6 source destination → dg.directed_broadcast = false) := by
  cases observed with
  | upward observed =>
    cases observed with
    | transport protocol' received =>
      change protocol.val = protocol' ∧ (ipReadDg4 dg received ∨ ipReadDg6 dg received) at read
      rcases read.2 with v4 | v6
      · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, ⟨s, d, endpoints⟩, classified, _⟩ := v4
        refine ⟨classified ordinary, fun _ _ ipv6 => ?_⟩
        rw [endpoints] at ipv6
        cases ipv6
      · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, directed, classified, _⟩ := v6
        exact ⟨classified, fun _ _ _ => directed⟩
    | _ => exact False.elim read
  | _ => exact False.elim read

/-- Every transport datagram IP hands up through the reading, IPv4 or IPv6,
whole or completed by reassembly, has typed endpoints, traffic class,
delivery and source class equal to the facts of its own octets
(`ipDatagramWire`; RFC 1122 3.4, RFC 8200 3). -/
theorem ipReading_transport_wire
    (dg : fictionet_interface_datagrams.Datagram (Slice U8)) (protocol : U8)
    (observed : Whole.Up)
    (read : ipReading.up (.record (.Upward (.Transport protocol dg))) observed) :
    ipDatagramWire dg := by
  cases observed with
  | upward observed =>
    cases observed with
    | transport protocol' received =>
      change protocol.val = protocol' ∧ (ipReadDg4 dg received ∨ ipReadDg6 dg received) at read
      rcases read.2 with v4 | v6
      · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, wire⟩ := v4
        exact wire
      · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, wire⟩ := v6
        exact wire
    | _ => exact False.elim read
  | _ => exact False.elim read

/-- A datagram IP hands up for an address being acquired (`Specific::Acquiring`,
RFC 2131 4.1; RFC 1122 3.2.2), the case stated apart: it came in a link-layer
unicast, it is a unicast delivery to no directed broadcast, and no ICMP error
may answer it. Its endpoints, traffic class, delivery and source class are its
octets' like every other's (`ipReading_transport_wire`). -/
theorem ipReading_transport_acquiring
    (dg : fictionet_interface_datagrams.Datagram (Slice U8)) (protocol : U8)
    (observed : Whole.Up)
    (read : ipReading.up (.record (.Upward (.Transport protocol dg))) observed)
    (acquiring : dg.specific = .Acquiring) :
    dg.link = .Unicast ∧ dg.delivery = .Unicast ∧ dg.directed_broadcast = false ∧
      dg.reply_allowed = false :=
  (ipReading_transport_wire dg protocol observed read).2.2.2 acquiring

/-- Every ICMP error IP hands a transport through the reading, IPv4 or IPv6,
has typed endpoints, quoted endpoints, quoted lengths, ICMP type, code and
type-specific octets, and quote and quoted-transport bounds equal to the facts
of its own octets (`ipErroredWire`; RFC 1122 3.2.2, RFC 4443 2.4). -/
theorem ipReading_error_wire
    (e : fictionet_interface_datagrams.Errored (Slice U8)) (protocol : U8)
    (observed : Whole.Up)
    (read : ipReading.up (.record (.Upward (.Error protocol e))) observed) :
    ipErroredWire e := by
  cases observed with
  | upward observed =>
    cases observed with
    | error protocol' received =>
      change protocol.val = protocol' ∧ (ipReadErr4 e received ∨ ipReadErr6 e received) at read
      rcases read.2 with v4 | v6
      · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, wire⟩ := v4
        exact wire
      · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, wire⟩ := v6
        exact wire
    | _ => exact False.elim read
  | _ => exact False.elim read

/-- Upper refusal `why` holds the upward record `x` IP handed up. -/
def ipBackUp
    (why : fictionet_core.layer.PairRefusal
      (fictionet_interface_datagrams.Up
        (fictionet_interface_datagrams.Datagram (Slice U8))
        (fictionet_interface_datagrams.Errored (Slice U8)))
      (fictionet_interface_datagrams.PortUnreachable
        (fictionet_interface_datagrams.Datagram (Slice U8))))
    (x : fictionet_interface_datagrams.Up
      (fictionet_interface_datagrams.Datagram (Slice U8))
      (fictionet_interface_datagrams.Errored (Slice U8))) : Prop :=
  why = .Neither x ∨
  ∃ pr d, x = .Upward (.Transport pr d) ∧ why = .Refused ⟨d⟩

end RfcFormIpReading
