import DatagramsInterface.Effect.ErroredCoherence
import RfcFormIpHost
import LayerRfc
import FictionetInterfacePackets
import FictionetInterfaceDatagrams

/-! # Shared `Machines.Reading` and configuration view for `layers/ip` against `Whole.whole`

Lives in `core/verification/rfc-form` so every top theorem over `layers/ip`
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

/-- A translated `LinkParameters` read as `StackBoundary.LinkParameters`
(RFC 4861 6.3.2 `LinkMTU` and `CurHopLimit`). -/
def ipLinkParametersOf (p : fictionet_interface_packets.LinkParameters) :
    StackBoundary.LinkParameters :=
  ⟨p.link_mtu.val, p.cur_hop_limit.val⟩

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

/-- The local representation of an IPv6 path `layers/ip` keeps its PMTU under
(RFC 8201 5.2): the Path MTU entry its destination picks, `destination % 61`
(`fictionet_layer_ip.pmtu6_slot`). -/
def ipPmtuPath6 (k : PathKey) : PathKey :=
  ⟨true, [], [UInt8.ofNat (beNat k.destination 0 16 % 61)], 0⟩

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
  mask4 := fun a =>
    match e4.find? (fun e => a == natBytes 4 e.1.val) with
    | some e => ipMask4 e.2.val
    | none => BitVec.allOnes 32
  onLink6 := fun a => e6.any (fun e =>
    (BitVec.ofNat 128 (beNat a 0 16) &&& ipMask6 e.2.val) == (e.1.bv &&& ipMask6 e.2.val))
  gateways4 := if gateway4 = 0#u32 then [] else [natBytes 4 gateway4.val]
  gateways6 := if gateway6 = 0#u128 then [] else [natBytes 16 gateway6.val]
  mtu4 := mtu.val
  mtu6 := mtu.val
  emtu4 := max ipv4MinReassembly mtu.val
  emtu6 := max ipv6MinReassembly mtu.val
  timeout4 := max 1 reasmMs.val
  mdl := max 120000 (max 1 reasmMs.val)
  defaultTtl := hopLimit.val
  defaultHopLimit := hopLimit.val
  unreachable6 := true
  discover4 := false
  discover6 := true
  pmtuPath6 := ipPmtuPath6
  rejectOwnSource4 := !loopback

/-- The host choices fixed by `layers/ip`. -/
def ipHostChoices : Whole.Choices where
  rejectSourceRoute4 := true
  timestamps := false
  timestampOption := true
  recognizes6 := fun _ => false
  burst := 9
  perSecond := 1
  fragments6 := false
  dropDuplicates6 := true
  dropPartialOverlap4 := true
  jumbograms6 := false
  tickMs := 100
  transportValidatedPmtu := true
  pmtuLowerOnly6 := true

/-- A call of `layers/ip`'s own API: a `GET_MAXSIZES` query (RFC 1122 3.4,
`Ip::max_sizes4`), or a transport's report of a path it validated
(`Ip::path_too_big`). -/
inductive IpCall where
  | maxSizes (q : U32 × U32 × U8)
  | pathTooBig (t : fictionet_interface_datagrams.TooBig)

/-- The answer to an `IpCall`: the sizes, or that the report was taken. -/
inductive IpAnswer where
  | sizes (a : U32 × U32)
  | taken

/-- A translated `TooBig` read as `rfc/ip`'s `PathReport`. IPv4's Next-Hop
MTU is a 16-bit field (RFC 1191 4), read as the low 16 bits the layer reads. -/
def ipReportOf (t : fictionet_interface_datagrams.TooBig) : Whole.PathReport where
  ipv6 := match t.destination with | .V6 _ => true | .V4 _ => false
  destination := ipAddrOf t.destination
  mtu := match t.destination with | .V6 _ => t.mtu.val | .V4 _ => t.mtu.val % 65536
  total := t.quoted.1.val
  header := t.quoted.2.val

/-- A translated `IpSend` with payload octets, read as `rfc/ip`'s `Send`. -/
def ipSendOf (rq : fictionet_interface_datagrams.IpSend U32 Unit) (pay : List UInt8) : Send where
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
  options := []
  payload := pay
  initializing := rq.initializing
  receiverLimit := none

/-- Specific destination read off a translated `Specific`. -/
def ipSpecOf (dst : List UInt8) : fictionet_interface_datagrams.Specific → Option (List UInt8)
  | .Destination => some dst
  | .Own4 a => some (ipWire a.val)
  | .Unknown => none
  | .Acquiring => none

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
  (d.specific ≠ .Acquiring → d.endpoints.delivery d.link d.directed_broadcast = Aeneas.Std.Result.ok d.delivery)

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
  DatagramsEffect.CoherentError e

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
  d.directed_broadcast = false ∧
  d.endpoints.delivery d.link d.directed_broadcast = Aeneas.Std.Result.ok d.delivery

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
  DatagramsEffect.CoherentError e


/-- Shared `Machines.Reading` relating `layers/ip`'s translated boundary items
(including RFC 1122 3.4 `GET_MAXSIZES` calls) to `Whole.whole`. -/
def ipReading :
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
        (fictionet_interface_datagrams.IpSend U32 Unit)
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
    | .record (.Unreachable u) => .unreachable (ipAddrOf u.next_hop)
    | .record (.Parameters l) => .linkParameters (ipLinkParametersOf l)
    | .record (.Address _) => .input (.failure
        { ipv6 := false, source := [], destination := [], tos := 0, nextHop := [] })
    | .never f => .unsent (ipSendRefusalOf f)
  above := fun _ w =>
    match w with
    | .unit rq octets => .send (ipSendOf rq (ipWire octets))
    | .request rq => .send (ipSendOf rq (List.replicate rq.payload.val (0 : UInt8)))
    | .refusal why =>
        match why with
        | .Neither (.Upward (.Transport _ d)) =>
            .handBack (ipWire d.packet.val) (ipCastOf d.link) .noTransport
        | .Refused pu =>
            .handBack (ipWire pu.datagram.packet.val) (ipCastOf pu.datagram.link) .noPort
        | _ => .handBack [] .unicast .noTransport
    | .call (.maxSizes q) => .maxSizes ⟨false, natBytes 4 q.1.val, natBytes 4 q.2.1.val, q.2.2.val⟩
    | .call (.pathTooBig t) => .pathTooBig (ipReportOf t)
  up := fun t u =>
    match t, u with
    | .record (.Upward (.Transport pr d)), .upward (.transport pr' r) =>
        pr.val = pr' ∧ (ipReadDg4 d r ∨ ipReadDg6 d r)
    | .record (.Upward (.Error pr e)), .upward (.error pr' r) =>
        pr.val = pr' ∧ (ipReadErr4 e r ∨ ipReadErr6 e r)
    | .never f, .refused f' => f' = ipSendRefusalOf f
    | .answer (.sizes ans), .maxSizes mmsR mmsS => ans.1.val = mmsR ∧ ans.2.val = mmsS
    | .answer .taken, .pathTaken => True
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
      · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, ⟨s, d, endpoints⟩, classified⟩ := v4
        refine ⟨classified ordinary, fun _ _ ipv6 => ?_⟩
        rw [endpoints] at ipv6
        cases ipv6
      · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, directed, classified⟩ := v6
        exact ⟨classified, fun _ _ _ => directed⟩
    | _ => exact False.elim read
  | _ => exact False.elim read

/-- Every transport error IP offers has the typed quote and ICMP kind its wire
slices establish. -/
theorem ipReading_transport_error
    (e : fictionet_interface_datagrams.Errored (Slice U8)) (protocol : U8)
    (observed : Whole.Up)
    (read : ipReading.up (.record (.Upward (.Error protocol e))) observed) :
    DatagramsEffect.CoherentError e := by
  cases observed with
  | upward observed =>
    cases observed with
    | error protocol' received =>
      change protocol.val = protocol' ∧ (ipReadErr4 e received ∨ ipReadErr6 e received) at read
      rcases read.2 with v4 | v6
      · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, coherent⟩ := v4
        exact coherent
      · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, coherent⟩ := v6
        exact coherent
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
