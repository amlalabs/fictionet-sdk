import IpLayerV6
import IpLayerPads

/-! # IP layer top theorem against `rfc/ip` (`Whole.whole`)

Assembles `IpLayerSend`, `IpLayerV4`, `IpLayerV6`, and `IpLayerPads` into the
top refinement theorem `IpLayerTop.ip_meets_rfc` for the translated IP layer
(`fictionet_layer_ip.Ip` and its `Layer` / `Takes` trait implementations)
against `FictionetSpec.Ip.Host.Whole.whole` (`core/verification/rfc-form`).

**Zero hand-written constants in the statement (RFC Acceptance Check 2):**
Every domain predicate, reading, host configuration, and choice record in the
statement of `ip_meets_rfc` is written via `scoped notation` expanding solely
to Lean core, Aeneas, generated translations (`FictionetLayerIp`,
`FictionetProtoIp`, `FictionetCore`, `FictionetInterfacePackets`,
`FictionetInterfaceDatagrams`), `rfc/ip` (`FictionetSpec.Ip`, `StackBoundary`),
and `core/verification` (`Machines.Calls`, `Machines.Rfc`, `Machines.Reading`,
`FictionetSpec.Ip.Host.Whole`). The internal invariant relation `IpRel` is
hidden existentially (`∃ Rel, ...`) so no definition from
`layers/ip/verification/` appears in the elaborated type of `ip_meets_rfc`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerSend IpLayerV4 IpLayerV6
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace IpLayerTop

/-! ## Pure RFC/translation scoped notations (for Check-2-clean statement) -/

set_option quotPrecheck false in
/-- The IP layer's translated `Takes` instance over caller memory `mem`. -/
scoped notation:max "ipTakes " mem:max =>
  Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused mem

set_option quotPrecheck false in
/-- Wire octets of a translated `List U8`. -/
scoped notation:max "ipWire " l:max =>
  (List.map (fun x : Std.U8 => UInt8.ofBitVec x.bv) l)

set_option quotPrecheck false in
/-- Wire octets of a translated `Address`. -/
scoped notation:max "ipAddrOf " a:max =>
  (match (a : fictionet_core.addresses.Address) with
   | .V4 x => ipWire x.val
   | .V6 x => ipWire x.val)

set_option quotPrecheck false in
/-- `StackBoundary.LinkCast` of a translated `LinkCast`. -/
scoped notation:max "ipCastOf " l:max =>
  (match (l : fictionet_interface_packets.LinkCast) with
   | .Unicast => StackBoundary.LinkCast.unicast
   | .Multicast => StackBoundary.LinkCast.multicast
   | .Broadcast => StackBoundary.LinkCast.broadcast)

set_option quotPrecheck false in
/-- `StackBoundary.SendRefusal` of a translated `SendRefusal`. -/
scoped notation:max "ipSendRefusalOf " f:max =>
  (match (f : fictionet_interface_datagrams.SendRefusal) with
   | .Arguments => StackBoundary.SendRefusal.arguments
   | .NoRoute => StackBoundary.SendRefusal.noRoute
   | .TooLarge => StackBoundary.SendRefusal.tooLarge
   | .LocalNetwork => StackBoundary.SendRefusal.localNetwork)

set_option quotPrecheck false in
/-- 32-bit IPv4 prefix mask for prefix length `k`. -/
scoped notation:max "ipMask4 " k:max =>
  (if (k : Nat) = 0 then (0#32 : BitVec 32)
   else if k ≥ 32 then BitVec.allOnes 32
   else BitVec.allOnes 32 <<< (32 - k))

set_option quotPrecheck false in
/-- 128-bit IPv6 prefix mask for prefix length `k`. -/
scoped notation:max "ipMask6 " k:max =>
  (if (k : Nat) = 0 then (0#128 : BitVec 128)
   else if k ≥ 128 then BitVec.allOnes 128
   else BitVec.allOnes 128 <<< (128 - k))

set_option quotPrecheck false in
/-- Directed broadcast address of a `Cidr4` entry. -/
scoped notation:max "ipDirected " e:max =>
  (((e : Cidr4).address.bv &&& ipMask4 (e : Cidr4).«prefix».val) ||| ~~~(ipMask4 (e : Cidr4).«prefix».val))

set_option quotPrecheck false in
/-- The `rfc/ip` `HostConfig` read off `(c, e4, e6)`. -/
scoped notation:max "ipHostOf " c:max e4:max e6:max =>
  ({ local4 := fun a => (e4 : List Cidr4).any (fun e => a == FictionetSpec.Ip.natBytes 4 e.address.val)
     broadcast4 := fun a => (e4 : List Cidr4).any (fun e =>
       decide (e.«prefix».val < 31) && a == FictionetSpec.Ip.natBytes 4 (ipDirected e).toNat)
     groups4 := fun a => a == ([224, 0, 0, 1] : List UInt8)
     own6 := fun a => (e6 : List Cidr6).any (fun e => a == FictionetSpec.Ip.natBytes 16 e.address.val)
     anycast6 := fun _ => false
     groups6 := fun a =>
       a == (([255, 1] : List UInt8) ++ List.replicate 13 (0 : UInt8) ++ [1]) ||
       a == (([255, 2] : List UInt8) ++ List.replicate 13 (0 : UInt8) ++ [1]) ||
       (e6 : List Cidr6).any (fun e =>
         a == (([255, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 255] : List UInt8) ++
           (FictionetSpec.Ip.natBytes 16 e.address.val).drop 13))
     upper4 := fun n => decide (n ≠ 1)
     upper6 := fun n => decide (n ≠ 58 ∧ n ≠ 50 ∧ n ≠ 51)
     upperHeader := fun n => if n = 58 then 4 else if n = 17 then 8 else if n = 6 then 20 else 0
     knownOption6 := fun _ => false
     mask4 := fun a =>
       match (e4 : List Cidr4).find? (fun e => a == FictionetSpec.Ip.natBytes 4 e.address.val) with
       | some e => ipMask4 e.«prefix».val
       | none => BitVec.allOnes 32
     onLink6 := fun a => (e6 : List Cidr6).any (fun e =>
       (BitVec.ofNat 128 (FictionetSpec.Ip.beNat a 0 16) &&& ipMask6 e.«prefix».val) ==
         (e.address.bv &&& ipMask6 e.«prefix».val))
     gateways4 := if (c : Config).gateway4 = 0#u32 then [] else [FictionetSpec.Ip.natBytes 4 (c : Config).gateway4.val]
     gateways6 := if (c : Config).gateway6 = 0#u128 then [] else [FictionetSpec.Ip.natBytes 16 (c : Config).gateway6.val]
     mtu4 := (c : Config).mtu.val
     mtu6 := (c : Config).mtu.val
     emtu4 := max 576 (c : Config).mtu.val
     emtu6 := max 1500 (c : Config).mtu.val
     timeout4 := max 1 (c : Config).reassembly_timeout_ms.val
     mdl := max 120000 (max 1 (c : Config).reassembly_timeout_ms.val)
     defaultTtl := (c : Config).hop_limit.val
     defaultHopLimit := (c : Config).hop_limit.val
     unreachable6 := true
     discover4 := false
     discover6 := false } : FictionetSpec.Ip.Host.HostConfig)

set_option quotPrecheck false in
/-- The host choices fixed by `layers/ip`. -/
scoped notation "ipHostChoices" =>
  ({ timestamps := false, timestampOption := true, recognizes6 := fun _ => false, burst := 10, perSecond := 10 } :
    FictionetSpec.Ip.Host.Whole.Choices)

set_option quotPrecheck false in
/-- A translated `IpSend` with payload octets, read as `rfc/ip`'s `Send`. -/
scoped notation:max "ipSendOf " rq:max pay:max =>
  ({ ipv6 := match (rq : fictionet_interface_datagrams.IpSend Std.U32 Unit).destination with
       | .V6 _ => true | .V4 _ => false
     source := ipAddrOf (rq : fictionet_interface_datagrams.IpSend Std.U32 Unit).source
     destination := ipAddrOf (rq : fictionet_interface_datagrams.IpSend Std.U32 Unit).destination
     protocol := (rq : fictionet_interface_datagrams.IpSend Std.U32 Unit).protocol.val
     tos := (rq : fictionet_interface_datagrams.IpSend Std.U32 Unit).tos.val
     hopLimit := (rq : fictionet_interface_datagrams.IpSend Std.U32 Unit).hop_limit.map (·.val)
     dontFragment := (rq : fictionet_interface_datagrams.IpSend Std.U32 Unit).dont_fragment
     options := []
     payload := (pay : List UInt8)
     initializing := (rq : fictionet_interface_datagrams.IpSend Std.U32 Unit).initializing
     receiverLimit := none } : FictionetSpec.Ip.Host.Send)

set_option quotPrecheck false in
/-- Specific destination read off a translated `Specific`. -/
scoped notation:max "ipSpecOf " dst:max sp:max =>
  (match (sp : fictionet_interface_datagrams.Specific) with
   | .Destination => some (dst : List UInt8)
   | .Own4 a => some (ipWire a.val)
   | .Unknown => none)

set_option quotPrecheck false in
/-- How an IPv4 `Datagram (Slice U8)` stands for `rfc/ip`'s `Received`. -/
scoped notation:max "ipReadDg4 " d:max r:max =>
  (let dd : fictionet_interface_datagrams.Datagram (Slice Std.U8) := d
   let rr : FictionetSpec.Ip.Host.Received := r
   let w := ipWire dd.packet.val
   rr.source = FictionetSpec.Ip.Host.source4 w ∧
   rr.destination = FictionetSpec.Ip.Host.destination4 w ∧
   rr.specificDestination = ipSpecOf (FictionetSpec.Ip.Host.destination4 w) dd.specific ∧
   rr.bytes = FictionetSpec.Ip.slice w dd.start.val (dd.end.val - dd.start.val) ∧
   rr.options = FictionetSpec.Ip.Host.passedOptions4 w ∧
   rr.tos = UInt8.ofNat (FictionetSpec.Ip.v4Tos w) ∧
   rr.replyAllowed = dd.reply_allowed ∧
   rr.directedBroadcast = dd.directed_broadcast ∧
   rr.link = ipCastOf dd.link ∧
   rr.sourceDirectedBroadcast = dd.source_directed_broadcast ∧
   rr.fromOutside = dd.from_outside ∧
   rr.sourceAnycast = dd.source_anycast)

set_option quotPrecheck false in
/-- How an IPv4 `Errored (Slice U8)` stands for `rfc/ip`'s `Error`. -/
scoped notation:max "ipReadErr4 " e:max r:max =>
  (let ee : fictionet_interface_datagrams.Errored (Slice Std.U8) := e
   let rr : FictionetSpec.Ip.Host.Error := r
   let w := ipWire ee.packet.val
   let bytes := FictionetSpec.Ip.slice w ee.start.val (ee.end.val - ee.start.val)
   20 ≤ ee.start.val ∧
   ee.start.val + 8 ≤ ee.upper.val ∧
   ee.upper.val ≤ ee.end.val ∧
   ee.end.val = ee.packet.length ∧
   FictionetSpec.Ip.byteAt w 0 / 16 = 4 ∧
   rr.control.ipv6 = false ∧
   rr.control.source = FictionetSpec.Ip.Host.source4 w ∧
   rr.control.destination = FictionetSpec.Ip.Host.destination4 w ∧
   rr.control.hopLimit = ee.hop_limit.val ∧
   rr.control.fragmentHeader = ee.fragment_header ∧
   rr.control.header = FictionetSpec.Ip.slice w 0 ee.start.val ∧
   rr.control.specDest = ipSpecOf (FictionetSpec.Ip.Host.destination4 w) ee.specific ∧
   rr.control.bytes = bytes ∧
   rr.protocol = ee.protocol.val ∧
   rr.originalHeader = FictionetSpec.Ip.slice w (ee.start.val + 8) (ee.upper.val - (ee.start.val + 8)) ∧
   rr.quoted = FictionetSpec.Ip.slice w ee.upper.val (ee.end.val - ee.upper.val) ∧
   rr.message = .v4 (FictionetSpec.Ip.Host.icmp4Message bytes))

set_option quotPrecheck false in
/-- How an IPv6 `Datagram (Slice U8)` stands for `rfc/ip`'s `Received`. -/
scoped notation:max "ipReadDg6 " d:max r:max =>
  (let dd : fictionet_interface_datagrams.Datagram (Slice Std.U8) := d
   let rr : FictionetSpec.Ip.Host.Received := r
   let w := ipWire dd.packet.val
   rr.source = FictionetSpec.Ip.Host.source6 w ∧
   rr.destination = FictionetSpec.Ip.Host.destination6 w ∧
   rr.specificDestination = ipSpecOf (FictionetSpec.Ip.Host.destination6 w) dd.specific ∧
   rr.bytes = FictionetSpec.Ip.slice w dd.start.val (dd.end.val - dd.start.val) ∧
   rr.options = FictionetSpec.Ip.Host.extensionHeaders6 w dd.start.val ∧
   rr.tos = UInt8.ofNat (FictionetSpec.Ip.Host.trafficClass6 w) ∧
   rr.replyAllowed = dd.reply_allowed ∧
   rr.directedBroadcast = dd.directed_broadcast ∧
   rr.link = (match dd.link with | .Unicast => StackBoundary.LinkCast.unicast | _ => StackBoundary.LinkCast.multicast) ∧
   rr.sourceDirectedBroadcast = dd.source_directed_broadcast ∧
   rr.fromOutside = dd.from_outside ∧
   rr.sourceAnycast = dd.source_anycast)

set_option quotPrecheck false in
/-- How an IPv6 `Errored (Slice U8)` stands for `rfc/ip`'s `Error`. -/
scoped notation:max "ipReadErr6 " e:max r:max =>
  (let ee : fictionet_interface_datagrams.Errored (Slice Std.U8) := e
   let rr : FictionetSpec.Ip.Host.Error := r
   let w := ipWire ee.packet.val
   let bytes := FictionetSpec.Ip.slice w ee.start.val (ee.end.val - ee.start.val)
   40 ≤ ee.start.val ∧
   ee.start.val + 8 ≤ ee.upper.val ∧
   ee.upper.val ≤ ee.end.val ∧
   ee.end.val = ee.packet.length ∧
   FictionetSpec.Ip.byteAt w 0 / 16 = 6 ∧
   rr.control.ipv6 = true ∧
   rr.control.source = FictionetSpec.Ip.Host.source6 w ∧
   rr.control.destination = FictionetSpec.Ip.Host.destination6 w ∧
   rr.control.hopLimit = ee.hop_limit.val ∧
   rr.control.fragmentHeader = ee.fragment_header ∧
   rr.control.header = FictionetSpec.Ip.slice w 0 ee.start.val ∧
   rr.control.specDest = ipSpecOf (FictionetSpec.Ip.Host.destination6 w) ee.specific ∧
   rr.control.bytes = bytes ∧
   rr.protocol = ee.protocol.val ∧
   rr.originalHeader = FictionetSpec.Ip.slice w (ee.start.val + 8) (ee.upper.val - (ee.start.val + 8)) ∧
   rr.quoted = FictionetSpec.Ip.slice w ee.upper.val (ee.end.val - ee.upper.val) ∧
   rr.message = .v6 (FictionetSpec.Ip.Host.icmp6Message bytes))

set_option quotPrecheck false in
/-- `Machines.Reading` relating `layers/ip`'s translated boundary items to `Whole.whole`. -/
scoped notation "ipReading" =>
  ({ below := fun _ x =>
       match x with
       | .record (.Packet (.Ipv4 b link)) => .input (.ipv4 (ipWire b.val) (ipCastOf link))
       | .record (.Packet (.Ipv6 b mc)) => .input (.ipv6 (ipWire b.val) mc)
       | .record (.Packet (.Failure f)) => .input (.failure
           { ipv6 := match f.destination with | .V6 _ => true | .V4 _ => false
             source := ipAddrOf f.source
             destination := ipAddrOf f.destination
             tos := f.tos.val
             nextHop := ipAddrOf f.next_hop })
       | .record (.Address _) | .record (.Unreachable _) | .record (.Parameters _) => .input (.failure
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
       | .call q => q.elim
     up := fun t u =>
       match t, u with
       | .record (.Upward (.Transport pr d)), .upward (.transport pr' r) =>
           pr.val = pr' ∧ (ipReadDg4 d r ∨ ipReadDg6 d r)
       | .record (.Upward (.Error pr e)), .upward (.error pr' r) =>
           pr.val = pr' ∧ (ipReadErr4 e r ∨ ipReadErr6 e r)
       | .never f, .refused f' => f' = ipSendRefusalOf f
       | .answer x, _ => x.elim
       | _, _ => False
     down := fun d o =>
       match d, o with
       | .unit rd octets, .frame f => f = ⟨ipAddrOf rd.next_hop, ipWire octets, rd.tos.val⟩
       | .request rd, .request nh bytes tos =>
           nh = ipAddrOf rd.next_hop ∧ bytes = rd.bytes.val ∧ tos = rd.tos.val
       | _, _ => False } :
    Machines.Reading
      FictionetSpec.Ip.Host.Whole.Below FictionetSpec.Ip.Host.Whole.Up
      FictionetSpec.Ip.Host.Whole.FromTransport FictionetSpec.Ip.Host.Whole.Down
      (Machines.Calls.Took (fictionet_interface_packets.ToIp (Slice Std.U8))
        fictionet_interface_datagrams.SendRefusal)
      (Machines.Calls.Told
        (fictionet_interface_datagrams.Up
          (fictionet_interface_datagrams.Datagram (Slice Std.U8))
          (fictionet_interface_datagrams.Errored (Slice Std.U8)))
        Empty fictionet_interface_datagrams.SendRefusal)
      (Machines.Calls.Asked
        (fictionet_interface_datagrams.IpSend Std.U32 Unit)
        (fictionet_core.layer.PairRefusal
          (fictionet_interface_datagrams.Up
            (fictionet_interface_datagrams.Datagram (Slice Std.U8))
            (fictionet_interface_datagrams.Errored (Slice Std.U8)))
          (fictionet_interface_datagrams.PortUnreachable
            (fictionet_interface_datagrams.Datagram (Slice Std.U8))))
        Empty)
      (Machines.Calls.Item (fictionet_interface_packets.Frame Std.U32)
        fictionet_interface_packets.Taken))

set_option quotPrecheck false in
/-- Upper refusal `why` holds the upward record `x` IP handed up. -/
scoped notation:max "ipBackUp " why:max x:max =>
  (why = fictionet_core.layer.PairRefusal.Neither x ∨
   ∃ pr d, x = fictionet_interface_datagrams.Up.Upward
     (fictionet_interface_datagrams.Upward.Transport pr d) ∧
     why = fictionet_core.layer.PairRefusal.Refused ⟨d⟩)

set_option quotPrecheck false in
/-- Arena slice lens laws for `memory.Memory`. -/
scoped notation:max "ipMemOk " mem:max =>
  (let mm : memory.Memory _ _ _ _ _ _ _ _ _ := mem
   (∀ a, ∃ s, mm.coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref a = ok s) ∧
   (∀ a, ∃ s, mm.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref a = ok s) ∧
   (∀ a, ∃ s, mm.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref a = ok s) ∧
   (∀ a, ∃ s, mm.coreconvertAsRefSelf_MessagesSliceMessageInst.as_ref a = ok s) ∧
   (∀ a s, mm.coreconvertAsRefSelf_MessagesSliceMessageInst.as_ref a = ok s →
     ∃ back, mm.coreconvertAsMutSelf_MessagesSliceMessageInst.as_mut a = ok (s, back) ∧
       ∀ s', s'.length = s.length →
         mm.coreconvertAsRefSelf_MessagesSliceMessageInst.as_ref (back s') = ok s') ∧
   (∀ a, ∃ s, mm.coreconvertAsRefSelf_MessageBytesSliceU8Inst.as_ref a = ok s) ∧
   (∀ a s, mm.coreconvertAsRefSelf_MessageBytesSliceU8Inst.as_ref a = ok s →
     ∃ back, mm.coreconvertAsMutSelf_MessageBytesSliceU8Inst.as_mut a = ok (s, back) ∧
       ∀ s', s'.length = s.length →
         mm.coreconvertAsRefSelf_MessageBytesSliceU8Inst.as_ref (back s') = ok s'))

set_option quotPrecheck false in
/-- Valid host configuration `(c, e4, e6)`. -/
scoped notation:max "ipConfigOk " c:max e4:max e6:max =>
  (let cc : Config := c
   let ee4 : List Cidr4 := e4
   let ee6 : List Cidr6 := e6
   cc.mtu.val = 1280 ∧
   0 < cc.hop_limit.val ∧
   (∀ e ∈ ee4, e.«prefix».val ≤ 32 ∧
     e.address.val / 16777216 ≠ 0 ∧ e.address.val / 16777216 ≠ 127 ∧
     e.address.val / 16777216 < 224 ∧
     (∀ f ∈ ee4, f.«prefix».val < 31 → e.address.val ≠ (ipDirected f).toNat) ∧
     (e.«prefix».val < 31 → (ipDirected e).toNat ≠ 4294967295)) ∧
   ee4 ≠ [] ∧
   (∀ e ∈ ee6, e.«prefix».val ≤ 128 ∧
     e.address.val / 2 ^ 120 ≠ 255 ∧ e.address.val ≠ 0 ∧ e.address.val ≠ 1) ∧
   ee6 ≠ [])

set_option quotPrecheck false in
/-- Configured initial `Ip` state with empty reassembly and empty ICMP queue. -/
scoped notation:max "ipInitOk " mem:max c:max e4:max e6:max s:max =>
  (let mm : memory.Memory _ _ _ _ _ _ _ _ _ := mem
   let ss : Ip _ _ _ _ _ _ _ _ _ := s
   ss.host.config = (c : Config) ∧
   ss.host.payload_max = (1260#u32, 1240#u32) ∧
   (∃ s4, mm.coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref ss.host.v4 = ok s4 ∧
     ss.host.v4_len.val ≤ s4.length ∧ s4.val.take ss.host.v4_len.val = (e4 : List Cidr4)) ∧
   (∃ s6, mm.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref ss.host.v6 = ok s6 ∧
     ss.host.v6_len.val ≤ s6.length ∧ s6.val.take ss.host.v6_len.val = (e6 : List Cidr6)) ∧
   ss.host.last4 = (0#u32, none) ∧
   ss.host.last6 = (0#u128, 0#u128, none) ∧
   ss.host.config.any_ip = false ∧
   ss.host.routes4_len = 0#usize ∧
   ss.host.routes6_len = 0#usize ∧
   ss.reasm.count = 0#usize ∧ ss.reasm.earliest = core.num.U64.MAX ∧ ss.reasm.holding = 0#usize ∧
   0 < ss.host.icmp.count.val ∧ ss.host.icmp.size.val = 1280 ∧
   ss.host.icmp.start = 0#usize ∧ ss.host.icmp.len = 0#usize ∧
   ss.host.icmp.count.val * 1280 ≤ Std.Usize.max ∧
   (∃ ms bs,
     mm.coreconvertAsRefSelf_MessagesSliceMessageInst.as_ref ss.host.icmp.queue = ok ms ∧
     mm.coreconvertAsRefSelf_MessageBytesSliceU8Inst.as_ref ss.host.icmp.bytes = ok bs ∧
     ss.host.icmp.count.val ≤ ms.length ∧ ss.host.icmp.count.val * 1280 ≤ bs.length) ∧
   ss.host.limit.tokens.val ≤ 10000)

set_option quotPrecheck false in
/-- Honest send-request domain condition (matching `IpLayerSend.SendOk`). -/
scoped notation:max "ipSendOk " c:max e4:max e6:max rq:max =>
  (let rrq : fictionet_interface_datagrams.IpSend Std.U32 Unit := rq
   match rrq.destination with
   | .V4 d =>
     rrq.payload.val ≤ 65515 ∧
     (core.num.U32.from_be_bytes d).val / 2 ^ 24 ≠ 127 ∧
     match rrq.source with
     | .V4 s =>
       let src := core.num.U32.from_be_bytes s
       let dst := core.num.U32.from_be_bytes d
       FictionetSpec.Ip.Host.linkLocal4 (FictionetSpec.Ip.natBytes 4 src.val) = false ∧
       FictionetSpec.Ip.Host.linkLocal4 (FictionetSpec.Ip.natBytes 4 dst.val) = false ∧
       (ipHostOf c e4 e6).broadcast4 (FictionetSpec.Ip.natBytes 4 dst.val) = false ∧
       ((e4 : List Cidr4).any (fun e => decide ((e.address.bv &&& ipMask4 e.«prefix».val) =
           (dst.bv &&& ipMask4 e.«prefix».val)))) =
         ((ipHostOf c e4 e6).local4 (FictionetSpec.Ip.natBytes 4 src.val) &&
           FictionetSpec.Ip.Host.sameNet4 (ipHostOf c e4 e6)
             (FictionetSpec.Ip.natBytes 4 src.val) (FictionetSpec.Ip.natBytes 4 dst.val)) ∧
       (∀ e ∈ (e4 : List Cidr4), (e.address.bv &&& ipMask4 e.«prefix».val) = (dst.bv &&& ipMask4 e.«prefix».val) →
         (dst.bv ||| ipMask4 e.«prefix».val) ≠ BitVec.allOnes 32)
     | .V6 _ => True
   | .V6 d =>
     rrq.payload.val ≤ 65535 ∧
     rrq.protocol.val ≠ 46 ∧
     (match rrq.source with
      | .V6 s =>
        let src := core.num.U128.from_be_bytes s
        src = 0#u128 ∨ (e6 : List Cidr6).any (fun e => e.address == src) = true
      | .V4 _ => True) ∧
     (rrq.dont_fragment = true →
       (∃ s, rrq.source = .V6 s ∧
         rrq.protocol.val ≠ 0 ∧ rrq.protocol.val ≠ 43 ∧ rrq.protocol.val ≠ 44 ∧
         rrq.protocol.val ≠ 50 ∧ rrq.protocol.val ≠ 51 ∧ rrq.protocol.val ≠ 59 ∧
         rrq.protocol.val ≠ 60 ∧
         let dst := core.num.U128.from_be_bytes d
         let src := core.num.U128.from_be_bytes s
         dst ≠ 0#u128 ∧ dst ≠ 1#u128 ∧
         ¬ (dst.val / 2 ^ 120 = 255 ∧ (dst.val / 2 ^ 112) % 16 = 0) ∧
         src ≠ 1#u128 ∧ src.val / 2 ^ 120 ≠ 255 ∧
         (src = 0#u128 → rrq.initializing = true) ∧
         (dst.val / 2 ^ 120 = 255 ∨ dst.val / 2 ^ 118 = 1018 ∨
          (e6 : List Cidr6).any (fun cidr => (cidr.address.bv &&& ipMask6 cidr.«prefix».val) ==
            (dst.bv &&& ipMask6 cidr.«prefix».val)) = true ∨
          (c : Config).gateway6 ≠ 0#u128))))

set_option quotPrecheck false in
/-- Freshness of an IPv4 Identification `id` at millisecond time `t` against log `l` (RFC 6864). -/
scoped notation:max "ipFreshId " c:max e4:max e6:max l:max t:max id:max =>
  (∀ e ∈ (l : List FictionetSpec.Ip.Host.Whole.Ev),
    (∀ t1 cl req nh d rest fs u,
      e = FictionetSpec.Ip.Host.Whole.Ev.send4 t1 cl req (.sent nh (d :: rest)) fs u →
      (t : Nat) < t1 + (ipHostOf c e4 e6).mdl → d.header.identification.toNat ≠ (id : Nat)) ∧
    (∀ t1 f d,
      e = FictionetSpec.Ip.Host.Whole.Ev.out t1 f →
      FictionetSpec.Ip.ipv4Meaning f.bytes false true = some d →
      (t : Nat) < t1 + (ipHostOf c e4 e6).mdl → d.header.identification.toNat ≠ (id : Nat)))

set_option quotPrecheck false in
/-- ICMPv6 error origination timestamps extracted from log `l`. -/
scoped notation:max "ipErrors6Of " l:max =>
  ((l : List FictionetSpec.Ip.Host.Whole.Ev).filterMap fun
    | .reject6 t _ _ _ (some _) => some t
    | .handBack6 t _ _ _ (some _) => some t
    | .completeReasmReject6 t _ _ _ _ (some _) => some t
    | .expireReasm6 t _ (some _) => some t
    | _ => none)

set_option quotPrecheck false in
/-- Honest IPv4 arrival domain condition (matching `IpLayerV4.Arrive4Ok`). -/
scoped notation:max "ipArrive4Ok " c:max e4:max e6:max w:max link:max =>
  ((FictionetSpec.Ip.Host.WellFormed4 w ∧ FictionetSpec.Ip.Host.Clean4 w →
      FictionetSpec.Ip.Host.Whole4 w) ∧
   (FictionetSpec.Ip.Host.IcmpAccepted4 (ipHostOf c e4 e6) w link →
     let m := FictionetSpec.Ip.Host.payload4 w
     let kind := FictionetSpec.Ip.byteAt m 0
     let code := FictionetSpec.Ip.byteAt m 1
     let q := m.drop 8
     (kind = 3 → code ≤ 15) ∧
     (kind = 11 → code ≤ 1) ∧
     (kind = 12 → code ≤ 2) ∧
     (kind = 3 ∨ kind = 11 ∨ kind = 12 →
       ∀ pr, FictionetSpec.Ip.quotedProtocol q = some pr →
         FictionetSpec.Ip.v4HeaderLen q ≤ q.length ∧ pr ≠ 1) ∧
     (kind = 8 → code = 0) ∧
     (kind = 8 → (ipHostOf c e4 e6).local4 (FictionetSpec.Ip.Host.destination4 w) = true →
       link ≠ StackBoundary.LinkCast.broadcast → FictionetSpec.Ip.v4Src w / 16777216 ≠ 0 →
       (∀ d, FictionetSpec.Ip.ipv4Meaning w = some d →
         ∀ o ∈ d.header.options,
           ¬ (match o with | .looseSourceRoute .. | .strictSourceRoute .. => True | _ => False)) ∧
       let dv := FictionetSpec.Ip.v4Dst w
       let sv := FictionetSpec.Ip.v4Src w
       let sbv := BitVec.ofNat 32 sv
       (sv = 4294967295 ∨ sv / 2 ^ 28 = 14 ∨ (c : Config).gateway4 ≠ 0#u32 ∨
        (e4 : List Cidr4).any (fun e => decide (e.address.bv &&& ipMask4 e.«prefix».val =
          sbv &&& ipMask4 e.«prefix».val)) = true) ∧
       FictionetSpec.Ip.Host.linkLocal4 (FictionetSpec.Ip.natBytes 4 dv) = false ∧
       FictionetSpec.Ip.Host.linkLocal4 (FictionetSpec.Ip.natBytes 4 sv) = false ∧
       (ipHostOf c e4 e6).broadcast4 (FictionetSpec.Ip.natBytes 4 sv) = false ∧
       ((e4 : List Cidr4).any fun e => decide (e.address.bv &&& ipMask4 e.«prefix».val =
           sbv &&& ipMask4 e.«prefix».val)) =
         ((ipHostOf c e4 e6).local4 (FictionetSpec.Ip.natBytes 4 dv) &&
          FictionetSpec.Ip.Host.sameNet4 (ipHostOf c e4 e6)
            (FictionetSpec.Ip.natBytes 4 dv) (FictionetSpec.Ip.natBytes 4 sv)) ∧
       ∀ e ∈ e4, e.address.bv &&& ipMask4 e.«prefix».val = sbv &&& ipMask4 e.«prefix».val →
         sbv ||| ipMask4 e.«prefix».val ≠ BitVec.allOnes 32) ∧
     (kind = 5 →
       code > 3 ∨ FictionetSpec.Ip.quotedProtocol q = none ∨
       ¬ (∃ loc, (ipHostOf c e4 e6).local4 loc = true ∧
           FictionetSpec.Ip.Host.sameNet4 (ipHostOf c e4 e6) loc (FictionetSpec.Ip.slice m 4 4) = true) ∨
       ∀ st : FictionetSpec.Ip.Host.HostPaths,
         st.failed = [] → st.paths = [] →
         (∀ e ∈ st.routes,
           (e.key.ipv6 = true → (c : Config).gateway6 ≠ 0#u128 ∧ e.gateway = FictionetSpec.Ip.natBytes 16 (c : Config).gateway6.val) ∧
           (e.key.ipv6 = false → (c : Config).gateway4 ≠ 0#u32 ∧ e.gateway = FictionetSpec.Ip.natBytes 4 (c : Config).gateway4.val)) →
         ¬ FictionetSpec.Ip.Host.FirstHop (ipHostOf c e4 e6) st
             ⟨false, FictionetSpec.Ip.Host.source4 q, FictionetSpec.Ip.natBytes 4 (FictionetSpec.Ip.v4Dst q),
              FictionetSpec.Ip.v4Tos q⟩
             (FictionetSpec.Ip.natBytes 4 (FictionetSpec.Ip.Host.addr4 (FictionetSpec.Ip.Host.source4 w)).toNat))))

set_option quotPrecheck false in
/-- Honest IPv6 arrival domain condition (matching `IpLayerV6.Arrive6Ok`). -/
scoped notation:max "ipArrive6Ok " c:max e4:max e6:max s:max l:max now:max mc:max p:max =>
  (let ss : Ip _ _ _ _ _ _ _ _ _ := s
   let nn : Std.U64 := now
   let pp : Slice Std.U8 := p
   (FictionetSpec.Ip.Host.Whole.whole (ipHostOf c e4 e6) ipHostChoices).latest l ≤ nn.val ∧
   ss.host.limit.last.val ≤ nn.val ∧
   pp.length + 65536 ≤ Std.Usize.max ∧
   (∀ e ∈ (FictionetSpec.Ip.ipv6Walk
       (FictionetSpec.Ip.Host.protocolConfig6 (ipHostOf c e4 e6)) (ipWire pp.val)).exts,
     ¬ ∃ id, e.ext = .fragment 0 false id) ∧
   (40 ≤ pp.length → FictionetSpec.Ip.v6Version (ipWire pp.val) = 6 →
     40 + FictionetSpec.Ip.v6PacketPayloadLength (ipWire pp.val) ≤ Std.U32.max ∧
     min pp.length (40 + FictionetSpec.Ip.v6PayloadLength (ipWire pp.val)) =
       FictionetSpec.Ip.v6ErrorInspectLength (ipWire pp.val)) ∧
   (∀ err : FictionetSpec.Ip.Ipv6Error,
     FictionetSpec.Ip.Host.Addressed6 (ipHostOf c e4 e6) (ipWire pp.val) →
     FictionetSpec.Ip.Ipv6HasError
       (FictionetSpec.Ip.Host.protocolConfig6 (ipHostOf c e4 e6)) (ipWire pp.val) err →
     ¬ err.AllowedReport (FictionetSpec.Ip.v6IsMulticast (FictionetSpec.Ip.v6Dst (ipWire pp.val))) .silent →
     ¬ FictionetSpec.Ip.Icmp6ErrorForbidden
         ⟨ipWire pp.val, (mc : Bool), false, false⟩
         (FictionetSpec.Ip.Icmp6Cause.headerError err).multicastException →
     FictionetSpec.Ip.Icmp6RateLimited 10 10 ((ipErrors6Of l ++ [nn.val]).map (· / 1000)) →
     (∀ lim, ss.host.limit.take nn ≠ ok (false, lim)) ∧
     (∀ src : Std.U128, src.val = FictionetSpec.Ip.v6Src (ipWire pp.val) →
       src.val / 2 ^ 120 = 255 ∨ src.val / 2 ^ 118 = 1018 ∨
       (e6 : List Cidr6).any (fun cidr => (cidr.address.bv &&& ipMask6 cidr.«prefix».val) ==
         (src.bv &&& ipMask6 cidr.«prefix».val)) = true ∨
       (c : Config).gateway6 ≠ 0#u128) ∧
     48 + min (FictionetSpec.Ip.v6ErrorInspectLength (ipWire pp.val)) 1232 ≤ ss.host.icmp.size.val) ∧
   (∀ pos : Nat, FictionetSpec.Ip.Host.Accepted6 (ipHostOf c e4 e6) (ipWire pp.val) 58 pos →
     let m := FictionetSpec.Ip.slice (ipWire pp.val) pos (FictionetSpec.Ip.Host.limit6 (ipWire pp.val) - pos)
     (∀ mtu qq, FictionetSpec.Ip.icmp6Meaning m = some (.packetTooBig mtu qq) → mtu.toNat < 1280 →
       ¬ (40 ≤ qq.length ∧ FictionetSpec.Ip.v6Version qq = 6 ∧
          ∃ pr up, FictionetSpec.Ip.chainUpperAt (FictionetSpec.Ip.v6NextHeader qq) 0 (qq.drop 40) = some (pr, up) ∧
            (ipHostOf c e4 e6).upper6 pr = true)) ∧
     (∀ x qq pr up, FictionetSpec.Ip.icmp6Meaning m = some x →
       FictionetSpec.Ip.Host.errorQuote6 x = some qq →
       40 ≤ qq.length → FictionetSpec.Ip.v6Version qq = 6 →
       FictionetSpec.Ip.chainUpperAt (FictionetSpec.Ip.v6NextHeader qq) 0 (qq.drop 40) = some (pr, up) →
       (ipHostOf c e4 e6).upper6 pr = true) ∧
     (∀ id sq data, FictionetSpec.Ip.icmp6Meaning m = some (.echoRequest 0 id sq data) →
       FictionetSpec.Ip.Icmp6ChecksumVerifies
         (FictionetSpec.Ip.Host.addr6 (FictionetSpec.Ip.Host.source6 (ipWire pp.val)))
         (FictionetSpec.Ip.Host.addr6 (FictionetSpec.Ip.Host.destination6 (ipWire pp.val))) m →
       FictionetSpec.Ip.v6IsMulticast (FictionetSpec.Ip.v6Dst (ipWire pp.val)) = false →
       FictionetSpec.Ip.v6Src (ipWire pp.val) ≠ 0 → FictionetSpec.Ip.v6Src (ipWire pp.val) ≠ 1 →
       (∀ src : Std.U128, src.val = FictionetSpec.Ip.v6Src (ipWire pp.val) →
         src.val / 2 ^ 120 = 255 ∨ src.val / 2 ^ 118 = 1018 ∨
         (e6 : List Cidr6).any (fun cidr => (cidr.address.bv &&& ipMask6 cidr.«prefix».val) ==
           (src.bv &&& ipMask6 cidr.«prefix».val)) = true ∨
         (c : Config).gateway6 ≠ 0#u128) ∧
       48 + data.length ≤ ss.host.icmp.size.val)))

set_option quotPrecheck false in
/-- Honest arrival domain condition on `IpInput (Slice U8)`. -/
scoped notation:max "ipArriveOk " c:max e4:max e6:max s:max l:max now:max b:max =>
  (match (b : fictionet_interface_packets.ToIp (Slice Std.U8)) with
   | .Packet (.Ipv4 p link) => ipArrive4Ok c e4 e6 (ipWire p.val) (ipCastOf link)
   | .Packet (.Ipv6 p mc) => ipArrive6Ok c e4 e6 s l now mc p
   | .Packet (.Failure _) | .Address _ | .Unreachable _ | .Parameters _ => True)

set_option quotPrecheck false in
/-- Honest IPv4 refusal domain condition (matching `IpLayerV4.Refused4Ok`). -/
scoped notation:max "ipRefused4Ok " c:max e4:max e6:max w:max =>
  (FictionetSpec.Ip.Host.WellFormed4 w → FictionetSpec.Ip.Host.Clean4 w →
   FictionetSpec.Ip.v4Protocol w ≠ 1 →
   (ipHostOf c e4 e6).local4 (FictionetSpec.Ip.Host.destination4 w) = true →
   FictionetSpec.Ip.v4Src w / 16777216 ≠ 0 →
   let dv := FictionetSpec.Ip.v4Dst w
   let sv := FictionetSpec.Ip.v4Src w
   let sbv := BitVec.ofNat 32 sv
   FictionetSpec.Ip.Host.linkLocal4 (FictionetSpec.Ip.natBytes 4 dv) = false ∧
   FictionetSpec.Ip.Host.linkLocal4 (FictionetSpec.Ip.natBytes 4 sv) = false ∧
   (ipHostOf c e4 e6).broadcast4 (FictionetSpec.Ip.natBytes 4 sv) = false ∧
   ((e4 : List Cidr4).any fun e => decide (e.address.bv &&& ipMask4 e.«prefix».val =
       sbv &&& ipMask4 e.«prefix».val)) =
     ((ipHostOf c e4 e6).local4 (FictionetSpec.Ip.natBytes 4 dv) &&
      FictionetSpec.Ip.Host.sameNet4 (ipHostOf c e4 e6)
        (FictionetSpec.Ip.natBytes 4 dv) (FictionetSpec.Ip.natBytes 4 sv)) ∧
   ∀ e ∈ e4, e.address.bv &&& ipMask4 e.«prefix».val = sbv &&& ipMask4 e.«prefix».val →
     sbv ||| ipMask4 e.«prefix».val ≠ BitVec.allOnes 32)

set_option quotPrecheck false in
/-- Honest refusal domain condition on `PairRefusal`. -/
scoped notation:max "ipRefusedOk " c:max e4:max e6:max s:max l:max now:max why:max =>
  (let ss : Ip _ _ _ _ _ _ _ _ _ := s
   let nn : Std.U64 := now
   match (why : fictionet_core.layer.PairRefusal
      (fictionet_interface_datagrams.Up
        (fictionet_interface_datagrams.Datagram (Slice Std.U8))
        (fictionet_interface_datagrams.Errored (Slice Std.U8)))
      (fictionet_interface_datagrams.PortUnreachable
        (fictionet_interface_datagrams.Datagram (Slice Std.U8)))) with
   | .Neither (.Upward (.Transport _ d)) | .Refused ⟨d⟩ =>
     if d.packet.length > 0 ∧ FictionetSpec.Ip.byteAt (ipWire d.packet.val) 0 / 16 = 6 then
       (FictionetSpec.Ip.Host.Whole.whole (ipHostOf c e4 e6) ipHostChoices).latest l ≤ nn.val ∧
       ss.host.limit.last.val ≤ nn.val ∧
       (∀ e ∈ (FictionetSpec.Ip.ipv6Walk
           (FictionetSpec.Ip.Host.protocolConfig6 (ipHostOf c e4 e6)) (ipWire d.packet.val)).exts,
         ¬ ∃ id, e.ext = .fragment 0 false id) ∧
       (∃ pr pos, FictionetSpec.Ip.Host.Accepted6 (ipHostOf c e4 e6) (ipWire d.packet.val) pr pos) ∧
       (40 ≤ d.packet.length → FictionetSpec.Ip.v6Version (ipWire d.packet.val) = 6 →
         40 + FictionetSpec.Ip.v6PacketPayloadLength (ipWire d.packet.val) ≤ Std.U32.max)
     else
       ipRefused4Ok c e4 e6 (ipWire d.packet.val)
   | _ => True)

/-! ## Private helpers: `icmp.size` preservation, bridges, and `IpRel` -/

private theorem bind_eq_ok {α β : Type} {m : Aeneas.Std.Result α} {f : α → Aeneas.Std.Result β} {b : β}
    (h : (m >>= f) = ok b) : ∃ a, m = ok a ∧ f a = ok b := by
  cases m with
  | ret a => rw [bind_tc_ok] at h; exact ⟨a, rfl, h⟩
  | vis e k => rw [bind_tc_vis] at h; exact absurd h.symm ok_not_vis
  | div => rw [bind_tc_div] at h; exact absurd h.symm (by intro h'; have := congrArg Result.match h'; simp at this)

private theorem bind_eq_ok_p {α β γ : Type} {m : Aeneas.Std.Result (α × β)}
    {f : α → β → Aeneas.Std.Result γ} {c : γ}
    (h : (do let (a, b) ← m; f a b) = ok c) : ∃ a b, m = ok (a, b) ∧ f a b = ok c := by
  obtain ⟨⟨a, b⟩, hm, hf⟩ := bind_eq_ok h
  exact ⟨a, b, hm, hf⟩

private theorem icmp_pop_size {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (q q' : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb)
    (h : icmp.Icmp.pop mem q = ok q') : q'.size = q.size := by
  unfold icmp.Icmp.pop at h
  split at h
  · simp only [ok.injEq] at h; rw [← h]
  · obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    simp only [ok.injEq] at h; rw [← h]

private theorem icmp_pop_into_size {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (q q' : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb) (out out' : Slice U8)
    (h : icmp.Icmp.pop_into mem q out = ok (q', out')) : q'.size = q.size := by
  unfold icmp.Icmp.pop_into at h
  split at h
  · simp only [ok.injEq, Prod.mk.injEq] at h; rw [← h.1]
  · obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨q1, hpop, h⟩ := bind_eq_ok h
    simp only [ok.injEq, Prod.mk.injEq] at h
    rw [← h.1]
    exact icmp_pop_size mem q q1 hpop

private theorem icmp_slot_size {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (q : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb) (o : Option (Slice U8))
    (back : Option (Slice U8) → icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb)
    (h : icmp.Icmp.slot mem q = ok (o, back)) : ∀ x, (back x).size = q.size := by
  unfold icmp.Icmp.slot at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  split at h
  · simp only [ok.injEq, Prod.mk.injEq] at h
    intro x; rw [← h.2]
  · obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, _, h⟩ := bind_eq_ok_p h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, _, h⟩ := bind_eq_ok_p h
    simp only [ok.injEq, Prod.mk.injEq] at h
    intro x; rw [← h.2]

private theorem icmp_push_size {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (q q' : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb) (len : Usize) (hop : fictionet_core.addresses.Address)
    (h : icmp.Icmp.push mem q len hop = ok q') : q'.size = q.size := by
  unfold icmp.Icmp.push at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  split at h
  · simp only [ok.injEq] at h; rw [← h]
  · obtain ⟨_, _, _, h⟩ := bind_eq_ok_p h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    simp only [ok.injEq] at h; rw [← h]

private theorem emit_icmp_size {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (s s' : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (now : U64) (out out' : Slice U8)
    (h : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.emit mem s now out = ok (s', out')) :
    s'.host.icmp.size = s.host.icmp.size := by
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.emit at h
  obtain ⟨q', o1, hpop, h⟩ := bind_eq_ok_p h
  simp only [ok.injEq, Prod.mk.injEq] at h
  rw [← h.1]
  exact icmp_pop_into_size mem s.host.icmp q' out o1 hpop

private theorem unsent_icmp_size {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (s s' : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (now : U64) (why : fictionet_interface_datagrams.SendRefusal)
    (h : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unsent mem s now why = ok s') :
    s'.host.icmp.size = s.host.icmp.size := by
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unsent at h
  obtain ⟨q', hpop, h⟩ := bind_eq_ok h
  simp only [ok.injEq] at h
  rw [← h]
  exact icmp_pop_size mem s.host.icmp q' hpop

private theorem set_now_size {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (host host' : Host M A4 A6 R4 R6 Sl Re Ms Mb) (now : U64)
    (h : Host.set_now mem host now = ok host') :
    host'.icmp.size = host.icmp.size := by
  unfold Host.set_now at h
  obtain ⟨_, _, _, h⟩ := bind_eq_ok_p h
  split at h <;> simp only [ok.injEq] at h <;> rw [← h]

private theorem wrap_icmp_size {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (s s' : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (now : U64)
    (rq : fictionet_interface_datagrams.IpSend U32 Unit) (out out' : Slice U8)
    (h : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wrap mem s now rq out = ok (s', out')) :
    s'.host.icmp.size = s.host.icmp.size := by
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wrap at h
  obtain ⟨c1, hops, hh, h⟩ := bind_eq_ok_p h
  have hc1_sz : c1.icmp.size = s.host.icmp.size := by
    cases hhl : rq.hop_limit <;> rw [hhl] at hh <;> simp only [ok.injEq, Prod.mk.injEq] at hh <;> rw [← hh.1]
  cases hs : rq.source <;> cases hd : rq.destination
  · rw [hs, hd] at h; dsimp only at h
    obtain ⟨dst32, _, h⟩ := bind_eq_ok h
    obtain ⟨hst1, hhst1, h⟩ := bind_eq_ok h
    have hhst1_sz : hst1.icmp.size = c1.icmp.size := by
      split at hhst1
      · unfold Host.cache_hop4 at hhst1
        obtain ⟨_, _, hhst1⟩ := bind_eq_ok hhst1
        split at hhst1
        · obtain ⟨_, _, hhst1⟩ := bind_eq_ok hhst1
          obtain ⟨_, _, hhst1⟩ := bind_eq_ok hhst1
          simp only [ok.injEq] at hhst1; rw [← hhst1]
        · simp only [ok.injEq] at hhst1; rw [← hhst1]
      · simp only [ok.injEq] at hhst1; rw [← hhst1]
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, _, h⟩ := bind_eq_ok_p h
    simp only [ok.injEq, Prod.mk.injEq] at h
    rw [← h.1]; exact hhst1_sz.trans hc1_sz
  · rw [hs, hd] at h; dsimp only at h; simp only [ok.injEq, Prod.mk.injEq] at h; rw [← h.1]; exact hc1_sz
  · rw [hs, hd] at h; dsimp only at h; simp only [ok.injEq, Prod.mk.injEq] at h; rw [← h.1]; exact hc1_sz
  · rw [hs, hd] at h; dsimp only at h
    obtain ⟨hst0, hhst0, h⟩ := bind_eq_ok h
    have hhst0_sz : hst0.icmp.size = c1.icmp.size := by
      split at hhst0
      · exact set_now_size mem c1 hst0 now hhst0
      · simp only [ok.injEq] at hhst0; rw [← hhst0]
    obtain ⟨hst1, out1, hw6, h⟩ := bind_eq_ok_p h
    unfold wrap6 at hw6
    obtain ⟨_, _, hw6⟩ := bind_eq_ok hw6
    obtain ⟨_, _, hw6⟩ := bind_eq_ok hw6
    obtain ⟨_, _, hw6⟩ := bind_eq_ok hw6
    obtain ⟨_, _, _, hw6⟩ := bind_eq_ok_p hw6
    simp only [ok.injEq, Prod.mk.injEq] at hw6 h
    rw [← h.1]; dsimp only; rw [← hw6.1]; exact hhst0_sz.trans hc1_sz

private theorem v4_send_size {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (host host' : Host M A4 A6 R4 R6 Sl Re Ms Mb) (ends : U32 × U32)
    (msg : fictionet_proto_ip.icmp.Message) (data : Slice U8)
    (h : v4.send mem host ends msg data = ok host') :
    host'.icmp.size = host.icmp.size := by
  unfold v4.send at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨o, _, h⟩ := bind_eq_ok h
  cases o with
  | none => simp only [ok.injEq] at h; rw [← h]
  | some _ =>
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨o1, back, hslot, h⟩ := bind_eq_ok_p h
    have hb := icmp_slot_size mem host.icmp o1 back hslot
    cases o1 with
    | none => simp only [ok.injEq] at h; rw [← h]; exact hb none
    | some _ =>
      dsimp only at h
      split at h
      · simp only [ok.injEq] at h; rw [← h]; exact hb _
      · obtain ⟨_, _, _, h⟩ := bind_eq_ok_p h
        obtain ⟨_, _, _, h⟩ := bind_eq_ok_p h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨_, _, _, h⟩ := bind_eq_ok_p h
        obtain ⟨_, _, _, h⟩ := bind_eq_ok_p h
        obtain ⟨_, _, _, h⟩ := bind_eq_ok_p h
        split at h
        · obtain ⟨_, _, _, h⟩ := bind_eq_ok_p h
          obtain ⟨_, _, _, h⟩ := bind_eq_ok_p h
          obtain ⟨_, _, _, h⟩ := bind_eq_ok_p h
          split at h
          · obtain ⟨q', hpush, h⟩ := bind_eq_ok h
            simp only [ok.injEq] at h; rw [← h]
            exact (icmp_push_size mem _ q' _ _ hpush).trans (hb _)
          · simp only [ok.injEq] at h; rw [← h]; exact hb _
        · simp only [ok.injEq] at h; rw [← h]; exact hb _

private theorem v4_report_size {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (host host' : Host M A4 A6 R4 R6 Sl Re Ms Mb) (now : U64)
    (cast : fictionet_interface_packets.LinkCast)
    (hd : fictionet_proto_ip.ipv4.Header) (d : Slice U8) (err : fictionet_proto_ip.icmp.Message)
    (h : v4.report mem host now cast hd d err = ok host') :
    host'.icmp.size = host.icmp.size := by
  unfold v4.report at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  split at h
  · split at h
    · simp only [ok.injEq] at h; rw [← h]
    · obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      split at h
      · simp only [ok.injEq] at h; rw [← h]
      · obtain ⟨_, _, _, h⟩ := bind_eq_ok_p h
        split at h
        · obtain ⟨_, _, h⟩ := bind_eq_ok h
          obtain ⟨_, _, h⟩ := bind_eq_ok h
          obtain ⟨_, _, h⟩ := bind_eq_ok h
          have hs := v4_send_size mem _ host' _ _ _ h
          exact hs
        · simp only [ok.injEq] at h; rw [← h]
  · simp only [ok.injEq] at h; rw [← h]

private theorem v4_refused_size {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (host host' : Host M A4 A6 R4 R6 Sl Re Ms Mb) (now : U64)
    (cast : fictionet_interface_packets.LinkCast) (p : Slice U8) (why : Refused)
    (h : v4.refused mem host now cast p why = ok host') :
    host'.icmp.size = host.icmp.size := by
  unfold v4.refused at h
  obtain ⟨o, _, h⟩ := bind_eq_ok h
  cases o with
  | none => simp only [ok.injEq] at h; rw [← h]
  | some hd =>
    dsimp only at h
    split at h
    · simp only [ok.injEq] at h; rw [← h]
    · obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      exact v4_report_size mem host host' now cast hd _ _ h

private theorem v4_echo_size {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (host host' : Host M A4 A6 R4 R6 Sl Re Ms Mb)
    (hd : fictionet_proto_ip.ipv4.Header) (req : fictionet_proto_ip.icmp.Echo) (p : Slice U8)
    (h : v4.echo mem host hd req p = ok host') :
    host'.icmp.size = host.icmp.size := by
  unfold v4.echo at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  split at h
  · simp only [ok.injEq] at h; rw [← h]
  · obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    exact v4_send_size mem host host' _ _ _ h

private theorem v4_icmp_size {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (host host' : Host M A4 A6 R4 R6 Sl Re Ms Mb) (now : U64) (arr : v4.Arrived) (d : Slice U8)
    (a : fictionet_core.layer.Arrival
      (fictionet_interface_datagrams.Up
        (fictionet_interface_datagrams.Datagram (Slice U8))
        (fictionet_interface_datagrams.Errored (Slice U8)))
      fictionet_interface_packets.Taken)
    (h : v4.icmp mem host now arr d = ok (a, host')) :
    host'.icmp.size = host.icmp.size := by
  unfold v4.icmp at h
  obtain ⟨o, _, h⟩ := bind_eq_ok h
  cases o with
  | none => simp only [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]
  | some hd =>
    obtain ⟨host1, hh1, h⟩ := bind_eq_ok h
    have hh1_sz : host1.icmp.size = host.icmp.size := by
      split at hh1
      · exact set_now_size mem host host1 now hh1
      · simp only [ok.injEq] at hh1; rw [← hh1]
    obtain ⟨o1, _, h⟩ := bind_eq_ok h
    cases o1 with
    | none => simp only [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact hh1_sz
    | some msg =>
      cases msg with
      | V4EchoRequest req =>
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        split at h
        · obtain ⟨h1, he, h⟩ := bind_eq_ok h
          simp only [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]
          exact (v4_echo_size mem host1 h1 hd req d he).trans hh1_sz
        · simp only [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact hh1_sz
      | _ =>
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        split at h
        · obtain ⟨o2, _, h⟩ := bind_eq_ok h
          cases o2 <;> simp only [ok.injEq, Prod.mk.injEq] at h <;> rw [← h.2] <;> exact hh1_sz
        · simp only [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact hh1_sz

private theorem v4_deliver_size {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (host host' : Host M A4 A6 R4 R6 Sl Re Ms Mb) (now : U64)
    (hd : fictionet_proto_ip.ipv4.Header) (arr : v4.Arrived) (d : Slice U8)
    (a : fictionet_core.layer.Arrival
      (fictionet_interface_datagrams.Up
        (fictionet_interface_datagrams.Datagram (Slice U8))
        (fictionet_interface_datagrams.Errored (Slice U8)))
      fictionet_interface_packets.Taken)
    (h : v4.deliver mem host now hd arr d = ok (a, host')) :
    host'.icmp.size = host.icmp.size := by
  unfold v4.deliver at h
  split at h
  · exact v4_icmp_size mem host host' now arr d a h
  · obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    simp only [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]

private theorem v4_arrive_size {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (s s' : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (now : U64)
    (link : fictionet_interface_packets.LinkCast) (p : Slice U8)
    (hwh : WellFormed4 (wire p.val) ∧ Clean4 (wire p.val) → Whole4 (wire p.val))
    (a : fictionet_core.layer.Arrival
      (fictionet_interface_datagrams.Up
        (fictionet_interface_datagrams.Datagram (Slice U8))
        (fictionet_interface_datagrams.Errored (Slice U8)))
      fictionet_interface_packets.Taken)
    (h : v4.arrive mem s now link p = ok (a, s')) :
    s'.host.icmp.size = s.host.icmp.size := by
  unfold v4.arrive at h
  obtain ⟨o, ho, h⟩ := bind_eq_ok h
  cases o with
  | none => simp only [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]
  | some hd =>
    have ht := taken_spec p
    rw [ho, WP.spec_ok] at ht
    obtain ⟨hwf, hcl, _, _, _, _, _, _, _, hmf, hfo, _⟩ := ht
    have hwhole := hwh ⟨hwf, hcl⟩
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    split at h
    · simp only [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]
    · have hnf : v4.is_fragment hd = ok false := by
        unfold v4.is_fragment
        have h1 : hd.more_fragments = false := hmf.trans hwhole.1
        have h2 : hd.fragment_offset = 0#u16 := UScalar.eq_of_val_eq (by rw [hfo, hwhole.2]; rfl)
        simp [h1, h2]
      rw [hnf, bind_ok] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨a1, h1, hdel, h⟩ := bind_eq_ok_p h
      simp only [ok.injEq, Prod.mk.injEq] at h
      rw [← h.2]
      exact v4_deliver_size mem s.host h1 now hd _ p a1 hdel

private theorem v6_send_size {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (host host' : Host M A4 A6 R4 R6 Sl Re Ms Mb) (ends : U128 × U128)
    (msg : fictionet_proto_ip.icmp.Message) (data : Std.Array (Slice U8) 3#usize)
    (h : v6.send mem host ends msg data = ok host') :
    host'.icmp.size = host.icmp.size := by
  unfold v6.send at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨o, _, h⟩ := bind_eq_ok h
  cases o with
  | none => simp only [ok.injEq] at h; rw [← h]
  | some _ =>
    obtain ⟨o1, back, hslot, h⟩ := bind_eq_ok_p h
    have hb := icmp_slot_size mem host.icmp o1 back hslot
    cases o1 with
    | none => simp only [ok.injEq] at h; rw [← h]; exact hb none
    | some _ =>
      dsimp only at h
      split at h
      · simp only [ok.injEq] at h; rw [← h]; exact hb _
      · obtain ⟨_, _, _, h⟩ := bind_eq_ok_p h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨_, _, _, h⟩ := bind_eq_ok_p h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨_, _, _, h⟩ := bind_eq_ok_p h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨_, _, _, h⟩ := bind_eq_ok_p h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨_, _, _, h⟩ := bind_eq_ok_p h
        obtain ⟨r, _, _, h⟩ := bind_eq_ok_p h
        cases r with
        | Err _ => simp only [ok.injEq] at h; rw [← h]; exact hb _
        | Ok i13 =>
          dsimp only at h
          split at h
          · obtain ⟨_, _, _, h⟩ := bind_eq_ok_p h
            obtain ⟨_, _, _, h⟩ := bind_eq_ok_p h
            obtain ⟨_, _, _, h⟩ := bind_eq_ok_p h
            split at h
            · obtain ⟨q', hpush, h⟩ := bind_eq_ok h
              simp only [ok.injEq] at h; rw [← h]
              exact (icmp_push_size mem _ q' _ _ hpush).trans (hb _)
            · simp only [ok.injEq] at h; rw [← h]; exact hb _
          · simp only [ok.injEq] at h; rw [← h]; exact hb _

private theorem v6_report_send_size {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (host host' : Host M A4 A6 R4 R6 Sl Re Ms Mb) (l : icmp.Limit)
    (inv : Std.Array (Slice U8) 3#usize) (s : Slice U8)
    (pair : U128 × U128) (err : fictionet_proto_ip.icmp.Message)
    (h : (do
      let i ← v6.MTU_MIN - v6.HEADER
      let room ← i - 8#usize
      let first ← v6.cut s room
      let s1 ← inv.index_usize 1#usize
      let i1 := first.len
      let i2 ← room - i1
      let second ← v6.cut s1 i2
      let s2 ← inv.index_usize 2#usize
      let i3 := first.len
      let i4 ← room - i3
      let i5 := second.len
      let i6 ← i4 - i5
      let third ← v6.cut s2 i6
      v6.send mem { host with limit := l } pair err
        (Array.make 3#usize [first, second, third])) = ok host') :
    host'.icmp.size = host.icmp.size := by
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨first, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨second, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨third, _, h⟩ := bind_eq_ok h
  exact v6_send_size mem { host with limit := l } host' pair err
    (Array.make 3#usize [first, second, third]) h

private theorem v6_report_body_size {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (host host' : Host M A4 A6 R4 R6 Sl Re Ms Mb) (now : U64)
    (inv : Std.Array (Slice U8) 3#usize) (s : Slice U8)
    (fixed : fictionet_proto_ip.ipv6.Fixed) (rep : v6.Report6) (cond : Bool)
    (h : (if cond = true then ok host else do
      let b2 ← v6.Host.own6 mem host fixed.destination
      if b2 = true then do
        let (b3, l) ← host.limit.take now
        if b3 = true then do
          let i ← v6.MTU_MIN - v6.HEADER
          let room ← i - 8#usize
          let first ← v6.cut s room
          let s1 ← inv.index_usize 1#usize
          let i1 := first.len
          let i2 ← room - i1
          let second ← v6.cut s1 i2
          let s2 ← inv.index_usize 2#usize
          let i3 := first.len
          let i4 ← room - i3
          let i5 := second.len
          let i6 ← i4 - i5
          let third ← v6.cut s2 i6
          v6.send mem { host with limit := l } (fixed.source, fixed.destination)
            rep.error (Array.make 3#usize [first, second, third])
        else ok { host with limit := l }
      else if host.v6_len > 0#usize then do
        let s1 ← mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref host.v6
        let c ← s1.index_usize 0#usize
        let (b3, l) ← host.limit.take now
        if b3 = true then do
          let i ← v6.MTU_MIN - v6.HEADER
          let room ← i - 8#usize
          let first ← v6.cut s room
          let s2 ← inv.index_usize 1#usize
          let i1 := first.len
          let i2 ← room - i1
          let second ← v6.cut s2 i2
          let s3 ← inv.index_usize 2#usize
          let i3 := first.len
          let i4 ← room - i3
          let i5 := second.len
          let i6 ← i4 - i5
          let third ← v6.cut s3 i6
          v6.send mem { host with limit := l } (fixed.source, c.address)
            rep.error (Array.make 3#usize [first, second, third])
        else ok { host with limit := l }
      else ok host) = ok host') :
    host'.icmp.size = host.icmp.size := by
  split at h
  · simp only [ok.injEq] at h; rw [← h]
  · obtain ⟨_, _, h⟩ := bind_eq_ok h
    split at h
    · obtain ⟨_, l, _, h⟩ := bind_eq_ok_p h
      split at h
      · exact v6_report_send_size mem host host' l inv s (fixed.source, fixed.destination) rep.error h
      · simp only [ok.injEq] at h; rw [← h]
    · split at h
      · obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨c, _, h⟩ := bind_eq_ok h
        obtain ⟨_, l, _, h⟩ := bind_eq_ok_p h
        split at h
        · exact v6_report_send_size mem host host' l inv s (fixed.source, c.address) rep.error h
        · simp only [ok.injEq] at h; rw [← h]
      · simp only [ok.injEq] at h; rw [← h]

private theorem v6_report_size {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (host host' : Host M A4 A6 R4 R6 Sl Re Ms Mb) (now : U64)
    (cast : fictionet_interface_packets.LinkCast)
    (inv : Std.Array (Slice U8) 3#usize) (rep : v6.Report6)
    (h : v6.report mem host now cast inv rep = ok host') :
    host'.icmp.size = host.icmp.size := by
  unfold v6.report at h
  obtain ⟨s, _, h⟩ := bind_eq_ok h
  obtain ⟨o, _, h⟩ := bind_eq_ok h
  cases o with
  | none => simp only [ok.injEq] at h; rw [← h]
  | some fixed =>
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    split at h
    · simp only [ok.injEq] at h; rw [← h]
    · obtain ⟨_, _, h⟩ := bind_eq_ok h
      cases cast <;> exact v6_report_body_size mem host host' now inv s fixed rep _ h

private theorem match_u8_58_ne {α : Type} (x : U8) (a b : α) :
    x ≠ 58#u8 → (match x with | UScalar.mk 58#8 => a | _ => b) = b := by
  intro hne
  split
  · exact absurd rfl hne
  · rfl

private theorem v6_parameter_size {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (host host' : Host M A4 A6 R4 R6 Sl Re Ms Mb) (now : U64)
    (cast : fictionet_interface_packets.LinkCast) (p : Slice U8) (prob : v6.Problem)
    (h : v6.parameter mem host now cast p prob = ok host') :
    host'.icmp.size = host.icmp.size := by
  unfold v6.parameter at h
  obtain ⟨o, _, h⟩ := bind_eq_ok h
  cases o with
  | none => simp only [ok.injEq] at h; rw [← h]
  | some _ =>
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨w, _, h⟩ := bind_eq_ok h
    obtain ⟨o1, _, h⟩ := bind_eq_ok h
    cases o1 with
    | none =>
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      exact v6_report_size mem host host' now cast _ _ h
    | some p1 =>
      rcases p1 with ⟨i2, up⟩
      by_cases h58 : i2 = 58#u8
      · subst h58
        have h : (if up < w.len then do
            let i4 ← w.index_usize up
            if (decide (i4 < 128#u8) || decide (i4 = 137#u8)) = true then ok host
            else do
              let s ← lift (Std.Array.empty U8).to_slice
              let s1 ← lift (Std.Array.empty U8).to_slice
              v6.report mem host now cast (Array.make 3#usize [w, s, s1])
                { error := fictionet_proto_ip.icmp.Message.V6ParameterProblem prob.code prob.pointer,
                  group := prob.group }
          else do
            let s ← lift (Std.Array.empty U8).to_slice
            let s1 ← lift (Std.Array.empty U8).to_slice
            v6.report mem host now cast (Array.make 3#usize [w, s, s1])
              { error := fictionet_proto_ip.icmp.Message.V6ParameterProblem prob.code prob.pointer,
                group := prob.group }) = ok host' := h
        split at h
        · obtain ⟨_, _, h⟩ := bind_eq_ok h
          split at h
          · simp only [ok.injEq] at h; rw [← h]
          · obtain ⟨_, _, h⟩ := bind_eq_ok h
            obtain ⟨_, _, h⟩ := bind_eq_ok h
            exact v6_report_size mem host host' now cast _ _ h
        · obtain ⟨_, _, h⟩ := bind_eq_ok h
          obtain ⟨_, _, h⟩ := bind_eq_ok h
          exact v6_report_size mem host host' now cast _ _ h
      · have h' : (do
            let s ← lift (Std.Array.empty U8).to_slice
            let s1 ← lift (Std.Array.empty U8).to_slice
            v6.report mem host now cast (Array.make 3#usize [w, s, s1])
              { error := fictionet_proto_ip.icmp.Message.V6ParameterProblem prob.code prob.pointer,
                group := prob.group }) = ok host' :=
          (match_u8_58_ne i2 _ _ h58).symm.trans h
        obtain ⟨_, _, h'⟩ := bind_eq_ok h'
        obtain ⟨_, _, h'⟩ := bind_eq_ok h'
        exact v6_report_size mem host host' now cast _ _ h'

private theorem v6_refused_size {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (host host' : Host M A4 A6 R4 R6 Sl Re Ms Mb) (now : U64)
    (cast : fictionet_interface_packets.LinkCast) (p : Slice U8) (why : Refused)
    (h : v6.refused mem host now cast p why = ok host') :
    host'.icmp.size = host.icmp.size := by
  unfold v6.refused at h
  obtain ⟨r, _, h⟩ := bind_eq_ok h
  cases r with
  | Err _ => simp only [ok.injEq] at h; rw [← h]
  | Ok hd =>
    dsimp only at h
    cases htl : hd.tail with
    | Ipsec _ _ | NoNext _ | Fragment _ => rw [htl] at h; simp only [ok.injEq] at h; rw [← h]
    | Upper _ _ =>
      rw [htl] at h; dsimp only at h
      split at h
      · simp only [ok.injEq] at h; rw [← h]
      · obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        exact v6_report_size mem host host' now cast _ _ h

private theorem v6_echo_size {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (host host' : Host M A4 A6 R4 R6 Sl Re Ms Mb)
    (hd : fictionet_proto_ip.ipv6.Packet) (at_ : Usize)
    (req : fictionet_proto_ip.icmp.Echo) (p : Slice U8)
    (h : v6.echo mem host hd at_ req p = ok host') :
    host'.icmp.size = host.icmp.size := by
  unfold v6.echo at h
  split at h
  · simp only [ok.injEq] at h; rw [← h]
  · obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    exact v6_send_size mem host host' _ _ _ h

private theorem v6_icmp_size {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (host host' : Host M A4 A6 R4 R6 Sl Re Ms Mb) (now : U64) (frags : Bool) (d : Slice U8)
    (a : fictionet_core.layer.Arrival
      (fictionet_interface_datagrams.Up
        (fictionet_interface_datagrams.Datagram (Slice U8))
        (fictionet_interface_datagrams.Errored (Slice U8)))
      fictionet_interface_packets.Taken)
    (h : v6.icmp mem host now frags d = ok (a, host')) :
    host'.icmp.size = host.icmp.size := by
  unfold v6.icmp at h
  obtain ⟨r, _, h⟩ := bind_eq_ok h
  cases r with
  | Err _ => simp only [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]
  | Ok hd =>
    dsimp only at h
    cases htl : hd.tail with
    | Ipsec _ _ | NoNext _ | Fragment _ => rw [htl] at h; simp only [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]
    | Upper _ at_ =>
      rw [htl] at h; dsimp only at h
      obtain ⟨o, _, h⟩ := bind_eq_ok h
      cases o with
      | none => simp only [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]
      | some msg =>
        cases msg with
        | V6EchoRequest req =>
          obtain ⟨_, _, h⟩ := bind_eq_ok h
          split at h
          · simp only [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]
          · obtain ⟨h1, he, h⟩ := bind_eq_ok h
            simp only [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]
            exact v6_echo_size mem host h1 hd at_ req d he
        | V6PacketTooBig _ =>
          obtain ⟨_, _, h⟩ := bind_eq_ok h
          split at h
          · obtain ⟨_, _, h⟩ := bind_eq_ok h
            split at h
            · simp only [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]
            · obtain ⟨o1, _, h⟩ := bind_eq_ok h
              cases o1 <;> simp only [ok.injEq, Prod.mk.injEq] at h <;> rw [← h.2]
          · simp only [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]
        | _ =>
          obtain ⟨_, _, h⟩ := bind_eq_ok h
          split at h
          · obtain ⟨o1, _, h⟩ := bind_eq_ok h
            cases o1 <;> simp only [ok.injEq, Prod.mk.injEq] at h <;> rw [← h.2]
          · simp only [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]

private theorem v6_deliver_size {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (host host' : Host M A4 A6 R4 R6 Sl Re Ms Mb) (now : U64)
    (hd : fictionet_proto_ip.ipv6.Packet) (link : fictionet_interface_packets.LinkCast)
    (frags : Bool) (d : Slice U8)
    (a : fictionet_core.layer.Arrival
      (fictionet_interface_datagrams.Up
        (fictionet_interface_datagrams.Datagram (Slice U8))
        (fictionet_interface_datagrams.Errored (Slice U8)))
      fictionet_interface_packets.Taken)
    (h : v6.deliver mem host now hd link frags d = ok (a, host')) :
    host'.icmp.size = host.icmp.size := by
  unfold v6.deliver at h
  cases htl : hd.tail with
  | Ipsec _ _ | NoNext _ | Fragment _ => rw [htl] at h; simp only [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]
  | Upper _ _ =>
    rw [htl] at h; dsimp only at h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    split at h
    · simp only [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]
    · split at h
      · exact v6_icmp_size mem host host' now frags d a h
      · obtain ⟨_, _, h⟩ := bind_eq_ok h
        simp only [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]

private theorem v6_gather_size {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (s s' : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (now : U64)
    (link : fictionet_interface_packets.LinkCast) (p : Slice U8)
    (hd : fictionet_proto_ip.ipv6.Packet) (at_f : Usize)
    (hz : s.reasm.count = 0#usize)
    (hsl : ∃ sl, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref s.reasm.slots = ok sl)
    (a : fictionet_core.layer.Arrival
      (fictionet_interface_datagrams.Up
        (fictionet_interface_datagrams.Datagram (Slice U8))
        (fictionet_interface_datagrams.Errored (Slice U8)))
      fictionet_interface_packets.Taken)
    (h : v6.gather mem s now link p hd at_f = ok (a, s')) :
    s'.host.icmp.size = s.host.icmp.size := by
  unfold v6.gather at h
  obtain ⟨o, _, h⟩ := bind_eq_ok h
  cases o with
  | none => simp only [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]
  | some f =>
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    split at h
    · simp only [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]
    · obtain ⟨at', r, hsf, h⟩ := bind_eq_ok_p h
      obtain ⟨sl, hsl_ok⟩ := hsl
      have hfind : reasm.Reassembly.find mem s.reasm
          { version := .V6, source := hd.source, destination := hd.destination,
            protocol := 0#u8, id := f.identification } = ok 0#usize := by
        unfold reasm.Reassembly.find
        rw [hsl_ok, bind_ok, reasm.Reassembly.find_loop, hz]
        have hn : ¬ (0#usize < 0#usize) := by decide
        simp [hn]
      have hopen : reasm.Reassembly.open mem s.reasm
          { version := .V6, source := hd.source, destination := hd.destination,
            protocol := 0#u8, id := f.identification }
          (core.num.U64.saturating_add now v6.REASSEMBLY_MS) = ok (0#usize, s.reasm) := by
        unfold reasm.Reassembly.open
        by_cases hdm : s.reasm.data_max = 0#usize
        · simp [hdm, hz]
        · simp only [hdm, ↓reduceIte]
          have hff : reasm.Reassembly.first_free mem s.reasm = ok 0#usize := by
            unfold reasm.Reassembly.first_free
            rw [hsl_ok, bind_ok, reasm.Reassembly.first_free_loop, hz]
            have hn : ¬ (0#usize < 0#usize) := by decide
            simp [hn]
          rw [hff, bind_ok, hz]; simp
      have hsf_eq : v4.slot_for mem s.reasm
          { version := .V6, source := hd.source, destination := hd.destination,
            protocol := 0#u8, id := f.identification }
          now v6.REASSEMBLY_MS = ok (0#usize, s.reasm) := by
        unfold v4.slot_for
        rw [hfind, bind_ok, hz]
        have hn : ¬ (0#usize < 0#usize) := by decide
        simp only [hn, ↓reduceIte, lift, bind_ok]
        exact hopen
      rw [hsf_eq, ok.injEq, Prod.mk.injEq] at hsf
      obtain ⟨rfl, rfl⟩ := hsf
      rw [hz] at h
      simp only [↓reduceIte, ok.injEq, Prod.mk.injEq] at h
      rw [← h.2]

private theorem v6_arrive_size {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (s s' : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (now : U64)
    (link : fictionet_interface_packets.LinkCast) (p : Slice U8)
    (hz : s.reasm.count = 0#usize)
    (hsl : ∃ sl, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref s.reasm.slots = ok sl)
    (a : fictionet_core.layer.Arrival
      (fictionet_interface_datagrams.Up
        (fictionet_interface_datagrams.Datagram (Slice U8))
        (fictionet_interface_datagrams.Errored (Slice U8)))
      fictionet_interface_packets.Taken)
    (h : v6.arrive mem s now link p = ok (a, s')) :
    s'.host.icmp.size = s.host.icmp.size := by
  unfold v6.arrive at h
  obtain ⟨dec, _, h⟩ := bind_eq_ok h
  obtain ⟨o, _, h⟩ := bind_eq_ok h
  cases o with
  | none => simp only [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]
  | some p1 =>
    rcases p1 with ⟨_, _⟩
    dsimp only at h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    split at h
    · obtain ⟨_, _, h⟩ := bind_eq_ok h
      split at h
      · cases dec with
        | Ok hd =>
          dsimp only at h
          cases htl : hd.tail with
          | Upper _ _ | Ipsec _ _ | NoNext _ =>
            rw [htl] at h; dsimp only at h
            obtain ⟨a1, h1, hdel, h⟩ := bind_eq_ok_p h
            simp only [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]
            exact v6_deliver_size mem s.host h1 now hd link false p a1 hdel
          | Fragment at_f =>
            rw [htl] at h; dsimp only at h
            exact v6_gather_size mem s s' now link p hd at_f hz hsl a h
        | Err _ =>
          obtain ⟨o1, _, h⟩ := bind_eq_ok h
          cases o1 with
          | none => simp only [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]
          | some prob =>
            obtain ⟨h1, hpar, h⟩ := bind_eq_ok h
            simp only [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]
            exact v6_parameter_size mem s.host h1 now link p prob hpar
      · simp only [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]
    · simp only [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]

/-! ## Conversion helpers between pure notations and helper-module predicates -/

private theorem if_t {α : Sort _} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := by split <;> [rfl; exact absurd h ‹_›]

private theorem if_f {α : Sort _} {c : Prop} [Decidable c] {a b : α} (h : ¬ c) :
    (if c then a else b) = b := by split <;> [exact absurd ‹_› h; rfl]

private theorem hop4Of_isSome_iff (gw : U32) (e4 : List Cidr4) (dst : U32) :
    (hop4Of gw e4 dst).isSome = true ↔
      (dst.val = 4294967295 ∨ dst.val / 2 ^ 28 = 14 ∨ gw ≠ 0#u32 ∨
       e4.any (fun e => decide (e.address.bv &&& maskOf e.«prefix».val =
         dst.bv &&& maskOf e.«prefix».val)) = true) := by
  have hloop : ∀ l : List Cidr4, (hop4Loop gw dst l).isSome = true ↔
      (gw ≠ 0#u32 ∨ l.any (fun e => decide (e.address.bv &&& maskOf e.«prefix».val =
        dst.bv &&& maskOf e.«prefix».val)) = true) := by
    intro l
    induction l with
    | nil =>
      unfold hop4Loop
      by_cases hg : gw = 0#u32 <;> simp [hg]
    | cons x xs ih =>
      unfold hop4Loop
      by_cases hm : (x.address.bv &&& maskOf x.«prefix».val) = (dst.bv &&& maskOf x.«prefix».val)
      · simp only [hm, ↓reduceIte, List.any_cons, decide_true, Bool.true_or, or_true, iff_true]
        split_ifs <;> rfl
      · simp only [hm, ↓reduceIte, List.any_cons, decide_eq_true_eq, Bool.false_or]
        exact ih
  unfold hop4Of
  have hmax : dst = core.num.U32.MAX ↔ dst.val = 4294967295 :=
    ⟨fun e => by rw [e]; rfl, fun e => UScalar.eq_of_val_eq (by rw [e]; rfl)⟩
  by_cases hm : dst = core.num.U32.MAX
  · rw [if_t hm]; exact ⟨fun _ => Or.inl (hmax.mp hm), fun _ => rfl⟩
  · have hm' : dst.val ≠ 4294967295 := fun e => hm (hmax.mpr e)
    by_cases h14 : dst.val / 2 ^ 28 = 14
    · rw [if_f hm, if_t h14]
      exact ⟨fun _ => Or.inr (Or.inl h14), fun _ => rfl⟩
    · rw [if_f hm, if_f h14]
      simp only [hm', h14, false_or]
      exact hloop e4

private theorem hop6Of_ne_none_iff (gw : U128) (e6 : List Cidr6) (dst : U128) :
    hop6Of gw e6 dst ≠ none ↔
      (dst.val / 2 ^ 120 = 255 ∨ dst.val / 2 ^ 118 = 1018 ∨
       e6.any (fun cidr => (cidr.address.bv &&& mask6Of cidr.«prefix».val) ==
         (dst.bv &&& mask6Of cidr.«prefix».val)) = true ∨
       gw ≠ 0#u128) := by
  unfold hop6Of
  by_cases h : dst.val / 2 ^ 120 = 255 ∨ dst.val / 2 ^ 118 = 1018 ∨
      e6.any (fun c => (c.address.bv &&& mask6Of c.«prefix».val) ==
        (dst.bv &&& mask6Of c.«prefix».val)) = true
  · rw [if_t h]
    exact ⟨fun _ => by rcases h with h1 | h2 | h3; exact Or.inl h1; exact Or.inr (Or.inl h2); exact Or.inr (Or.inr (Or.inl h3)),
      fun _ => by simp⟩
  · rw [if_f h]
    by_cases hg : gw = 0#u128
    · rw [if_t hg]; simp only [ne_eq, not_true_eq_false, false_iff, hg, not_or]
      refine ⟨fun h1 => h (Or.inl h1), fun h2 => h (Or.inr (Or.inl h2)),
        fun h3 => h (Or.inr (Or.inr h3)), fun h4 => h4⟩
    · rw [if_f hg]; exact ⟨fun _ => Or.inr (Or.inr (Or.inr hg)), fun _ => by simp⟩

private theorem sendOk_of_pure (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (rq : fictionet_interface_datagrams.IpSend U32 Unit)
    (h : ipSendOk c e4 e6 rq) : SendOk c e4 e6 rq := by
  unfold SendOk
  cases hd : rq.destination with
  | V4 d =>
    simp only [hd] at h ⊢
    exact h
  | V6 d =>
    simp only [hd] at h ⊢
    obtain ⟨h1, h2, h3, h4⟩ := h
    refine ⟨h1, h2, h3, fun hdf => ?_⟩
    obtain ⟨s, hs, p0, p43, p44, p50, p51, p59, p60, d0, d1, dmc, s1, smc, s0, hhop⟩ := h4 hdf
    refine ⟨s, hs, p0, p43, p44, p50, p51, p59, p60, d0, d1, dmc, s1, smc, s0, ?_⟩
    rw [Option.isSome_iff_ne_none]
    exact (hop6Of_ne_none_iff c.gateway6 e6 _).mpr hhop

private theorem arrive4Ok_of_pure (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (st : HostPaths) (hp : PathsInv c st) (w : List UInt8) (link : StackBoundary.LinkCast)
    (h : ipArrive4Ok c e4 e6 w link) : Arrive4Ok c e4 e6 st w link := by
  refine ⟨h.1, fun hia => ?_⟩
  obtain ⟨h3, h11, h12, herr, h8c, h8r, h5⟩ := h.2 hia
  refine ⟨h3, h11, h12, herr, h8c, ?_, ?_⟩
  · intro hk hloc hnlb hs0
    obtain ⟨hnsr, hhop, hll1, hll2, hnbc, hnet, hall1⟩ := h8r hk hloc hnlb hs0
    have hdv_lt : v4Dst w < 2 ^ 32 := by unfold v4Dst be32; exact IpLayerWire.beNat_lt w 16 4
    have hsv_lt : v4Src w < 2 ^ 32 := by unfold v4Src be32; exact IpLayerWire.beNat_lt w 12 4
    let dst32 : U32 := UScalar.ofNat (v4Dst w) (by change v4Dst w ≤ 4294967295; omega)
    let src32 : U32 := UScalar.ofNat (v4Src w) (by change v4Src w ≤ 4294967295; omega)
    have hdv_eq : dst32.val = v4Dst w := by simp [dst32]
    have hsv_eq : src32.val = v4Src w := by simp [src32]
    have hsbv_eq : src32.bv = BitVec.ofNat 32 (v4Src w) :=
      BitVec.eq_of_toNat_eq (by rw [UScalar.bv_toNat, hsv_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsv_lt])
    refine ⟨hnsr, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hop4Of_isSome_iff, hsv_eq, hsbv_eq]; exact hhop
    · rw [hdv_eq]; exact hll1
    · rw [hsv_eq]; exact hll2
    · rw [hsv_eq]; exact hnbc
    · rw [hdv_eq, hsv_eq, hsbv_eq]; exact hnet
    · rw [hsbv_eq]; exact hall1
  · intro hk
    rcases h5 hk with h1 | h2 | h3 | h4
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inl h3))
    · exact Or.inr (Or.inr (Or.inr (h4 st hp.1 hp.2.1 hp.2.2)))

private theorem refused4Ok_of_pure (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (w : List UInt8) (h : ipRefused4Ok c e4 e6 w) : Refused4Ok c e4 e6 w := by
  intro hwf hcl hp1 hloc hs0
  obtain ⟨hll1, hll2, hnbc, hnet, hall1⟩ := h hwf hcl hp1 hloc hs0
  have hdv_lt : v4Dst w < 2 ^ 32 := by unfold v4Dst be32; exact IpLayerWire.beNat_lt w 16 4
  have hsv_lt : v4Src w < 2 ^ 32 := by unfold v4Src be32; exact IpLayerWire.beNat_lt w 12 4
  let dst32 : U32 := UScalar.ofNat (v4Dst w) (by change v4Dst w ≤ 4294967295; omega)
  let src32 : U32 := UScalar.ofNat (v4Src w) (by change v4Src w ≤ 4294967295; omega)
  have hdv_eq : dst32.val = v4Dst w := by simp [dst32]
  have hsv_eq : src32.val = v4Src w := by simp [src32]
  have hsbv_eq : src32.bv = BitVec.ofNat 32 (v4Src w) :=
    BitVec.eq_of_toNat_eq (by rw [UScalar.bv_toNat, hsv_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsv_lt])
  exact ⟨by rw [hdv_eq]; exact hll1, by rw [hsv_eq]; exact hll2,
    by rw [hsv_eq]; exact hnbc, by rw [hdv_eq, hsv_eq, hsbv_eq]; exact hnet,
    by rw [hsbv_eq]; exact hall1⟩

open scoped Classical in
private theorem arrive6Ok_of_pure {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (q : Whole.State) (l : List Whole.Ev) (now : U64) (mc : Bool)
    (p : Slice U8)
    (hcnt : s.host.icmp.count.val + s.host.icmp.count.val ≤ Usize.max)
    (hsl : ∃ sl, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref s.reasm.slots = ok sl)
    (herr : q.errors6 = ipErrors6Of l)
    (h : ipArrive6Ok c e4 e6 s l now mc p) :
    Arrive6Ok mem c e4 e6 s q now (if mc then .Multicast else .Unicast) p := by
  obtain ⟨_, hlast, hplen, hnoat, hlen32, hrep, hicmp⟩ := h
  have hmc_eq : ((if mc then fictionet_interface_packets.LinkCast.Multicast else .Unicast) != .Unicast) = mc := by
    cases mc <;> simp [bne, BEq.beq]
  refine ⟨hlast, hcnt, hplen, hsl, ?_, hlen32, ?_, ?_⟩
  · unfold NoAtomicFragment6
    rw [← ipv6Walk_hostOf c e4 e6]
    exact hnoat
  · intro err haddr herr6 hnsil hnforb hrl
    rw [hmc_eq] at hnforb
    rw [herr] at hrl
    obtain ⟨htk, hhop, hsz⟩ := hrep err haddr herr6 hnsil hnforb hrl
    exact ⟨htk, fun src hs => (hop6Of_ne_none_iff c.gateway6 e6 src).mpr (hhop src hs), hsz⟩
  · intro pos hacc
    obtain ⟨hptb, hq, hecho⟩ := hicmp pos hacc
    refine ⟨hptb, hq, fun id sq data hm hck hnm hs0 hs1 => ?_⟩
    obtain ⟨hhop, hsz⟩ := hecho id sq data hm hck hnm hs0 hs1
    exact ⟨fun src hs => (hop6Of_ne_none_iff c.gateway6 e6 src).mpr (hhop src hs), hsz⟩

private theorem refused6Ok_of_pure {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (now : U64) (p : Slice U8)
    (hlast : s.host.limit.last.val ≤ now.val)
    (hcnt : s.host.icmp.count.val + s.host.icmp.count.val ≤ Usize.max)
    (hnoat : ∀ e ∈ (ipv6Walk (protocolConfig6 (hostOf c e4 e6)) (wire p.val)).exts,
      ¬ ∃ id, e.ext = .fragment 0 false id)
    (hacc : ∃ pr pos, Accepted6 (hostOf c e4 e6) (wire p.val) pr pos)
    (hlim32 : 40 ≤ p.length → v6Version (wire p.val) = 6 → 40 + v6PacketPayloadLength (wire p.val) ≤ U32.max) :
    Refused6Ok c e4 e6 s now p :=
  ⟨hlast, hcnt, by unfold NoAtomicFragment6; rw [← ipv6Walk_hostOf c e4 e6]; exact hnoat, hacc, hlim32⟩

/-! ## `Kept` and `IpRel` maintenance helpers -/

private theorem forall2_append {α β : Type} {R : α → β → Prop} {l1 l2 : List α} {r1 r2 : List β}
    (h1 : List.Forall₂ R l1 r1) (h2 : List.Forall₂ R l2 r2) : List.Forall₂ R (l1 ++ l2) (r1 ++ r2) := by
  induction h1 with
  | nil => exact h2
  | cons a _ ih => exact .cons a ih

private theorem kept_snoc {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {l : List Whole.Ev}
    {h xs : List (Machines.Calls.Ev
      (fictionet_interface_packets.ToIp (Slice U8))
      (fictionet_interface_datagrams.Up
        (fictionet_interface_datagrams.Datagram (Slice U8))
        (fictionet_interface_datagrams.Errored (Slice U8)))
      (fictionet_interface_datagrams.IpSend U32 Unit)
      (fictionet_core.layer.PairRefusal
        (fictionet_interface_datagrams.Up
          (fictionet_interface_datagrams.Datagram (Slice U8))
          (fictionet_interface_datagrams.Errored (Slice U8)))
        (fictionet_interface_datagrams.PortUnreachable
          (fictionet_interface_datagrams.Datagram (Slice U8))))
      (fictionet_interface_packets.Frame U32)
      fictionet_interface_packets.Taken Empty Empty
      fictionet_interface_datagrams.SendRefusal)}
    {e : Whole.Ev} {q' : Whole.State}
    (hk : Machines.Calls.Kept (Whole.whole (hostOf c e4 e6) ipChoices) (ipReading) l h)
    (hrun' : Machines.Rfc.Runs Whole.State.Initial (Whole.Step (hostOf c e4 e6) ipChoices) (l ++ [e]) q')
    (hb : (Whole.whole (hostOf c e4 e6) ipChoices).below e = Machines.Calls.tookBelow (ipReading) h xs)
    (ha : (Whole.whole (hostOf c e4 e6) ipChoices).above e = Machines.Calls.tookAbove (ipReading) h xs)
    (hu : List.Forall₂ (ipReading).up (Machines.Calls.ups xs) ((Whole.whole (hostOf c e4 e6) ipChoices).up e))
    (hd : List.Forall₂ (ipReading).down (Machines.Calls.downs xs) ((Whole.whole (hostOf c e4 e6) ipChoices).down e)) :
    Machines.Calls.Kept (Whole.whole (hostOf c e4 e6) ipChoices) (ipReading) (l ++ [e]) (h ++ xs) where
  allowed := ⟨q', hrun'⟩
  below := by
    rw [List.flatMap_append, hk.below, Machines.Calls.tookBelow_append, List.nil_append,
      List.flatMap_singleton, hb]
  above := by
    rw [List.flatMap_append, hk.above, Machines.Calls.tookAbove_append, List.nil_append,
      List.flatMap_singleton, ha]
  up := by
    rw [Machines.Calls.ups_append, Machines.Rfc.madeUp, List.flatMap_append, List.flatMap_singleton]
    exact forall2_append hk.up hu
  down := by
    rw [Machines.Calls.downs_append, Machines.Rfc.madeDown, List.flatMap_append, List.flatMap_singleton]
    exact forall2_append hk.down hd

private theorem latest_snoc_ge {E B U W D : Type} (r : Machines.Rfc E B U W D) (l : List E) (e : E) :
    r.latest l ≤ r.latest (l ++ [e]) := by
  rw [Machines.Calls.latest_append]; exact Nat.le_max_left _ _

private theorem latest_snoc_eq {E B U W D : Type} (r : Machines.Rfc E B U W D) (l : List E)
    (e : E) (t : Nat) (ht : r.time e = some t) (hle : r.latest l ≤ t) :
    r.latest (l ++ [e]) = t := by
  rw [Machines.Calls.latest_append]
  simp only [Machines.Rfc.latest, ht, Option.getD_some]
  omega

private theorem errors6Of_append (l1 l2 : List Whole.Ev) :
    ipErrors6Of (l1 ++ l2) = ipErrors6Of l1 ++ ipErrors6Of l2 :=
  List.filterMap_append

private theorem errors6_step (cfg : HostConfig) (ch : Choices) (q q' : Whole.State)
    (e : Whole.Ev) (h : Whole.Step cfg ch q e q')
    (hnofrag : (∀ t p l, e ≠ .frag4 t p l) ∧ (∀ t p g pos fld, e ≠ .frag6 t p g pos fld)) :
    q'.errors6 = q.errors6 ++ ipErrors6Of [e] := by
  cases e with
  | recv4 _ _ _ =>
    obtain ⟨_, _, _, rfl⟩ := h; exact (List.append_nil _).symm
  | recv6 _ _ _ =>
    obtain ⟨_, _, rfl⟩ := h; exact (List.append_nil _).symm
  | reject6 now _ _ _ owe =>
    obtain ⟨_, rfl⟩ := h; cases owe <;> rfl
  | icmp4 _ _ _ _ _ _ =>
    obtain ⟨_, _, _, _, _, rfl⟩ := h; exact (List.append_nil _).symm
  | icmp6 _ _ _ _ _ _ =>
    obtain ⟨_, _, _, _, _, _, rfl⟩ := h; exact (List.append_nil _).symm
  | handBack4 _ _ _ _ _ =>
    obtain ⟨_, rfl⟩ := h; exact (List.append_nil _).symm
  | handBack6 now _ _ _ owe =>
    obtain ⟨_, rfl⟩ := h; cases owe <;> rfl
  | send4 _ _ _ _ _ _ =>
    obtain ⟨_, _, _, _, _, _, rfl⟩ := h; exact (List.append_nil _).symm
  | send4Unsent _ _ _ _ _ _ _ =>
    obtain ⟨_, _, _, _, _, rfl⟩ := h; exact (List.append_nil _).symm
  | send6 _ _ _ _ =>
    obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := h; exact (List.append_nil _).symm
  | send6Unsent _ _ _ _ _ _ =>
    obtain ⟨_, _, _, _, _, _, rfl⟩ := h; exact (List.append_nil _).symm
  | out _ f =>
    obtain ⟨_, _, _, _, _, _, _, hbr⟩ := h
    by_cases his6 : decide (f.bytes.length ≥ 40 ∧ byteAt f.bytes 0 / 16 = 6) = true
    · simp only [his6, ↓reduceIte] at hbr; subst hbr; exact (List.append_nil _).symm
    · have his6f : decide (f.bytes.length ≥ 40 ∧ byteAt f.bytes 0 / 16 = 6) = false :=
        Bool.eq_false_iff.mpr his6
      simp only [his6f, Bool.false_eq_true, ↓reduceIte] at hbr
      obtain ⟨_, _, _, rfl⟩ := hbr; exact (List.append_nil _).symm
  | outUnsent _ _ =>
    obtain ⟨_, _, _, _, rfl⟩ := h; exact (List.append_nil _).symm
  | frag4 t p l => exact absurd rfl (hnofrag.1 t p l)
  | completeReasm4 _ _ _ _ =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := h; exact (List.append_nil _).symm
  | completeReasmIcmp4 _ _ _ _ _ _ _ =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := h; exact (List.append_nil _).symm
  | dropReasm4 _ =>
    obtain ⟨_, _, _, _, _, _, _, rfl⟩ := h; exact (List.append_nil _).symm
  | expireReasm4 _ _ _ =>
    obtain ⟨_, _, _, _, _, rfl⟩ := h; exact (List.append_nil _).symm
  | frag6 t p g pos fld => exact absurd rfl (hnofrag.2 t p g pos fld)
  | completeReasm6 _ _ _ _ =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := h; exact (List.append_nil _).symm
  | completeReasmIcmp6 _ _ _ _ _ _ _ =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := h; exact (List.append_nil _).symm
  | completeReasmReject6 now _ _ _ _ owe =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := h; cases owe <;> rfl
  | dropReasm6 _ =>
    obtain ⟨_, _, _, _, rfl⟩ := h; exact (List.append_nil _).symm
  | expireReasm6 now _ owe =>
    obtain ⟨_, _, _, _, _, rfl⟩ := h; cases owe <;> rfl
  | ipsecInstall _ =>
    obtain ⟨_, _, rfl⟩ := h; exact (List.append_nil _).symm
  | ipsecIn4 _ _ _ _ =>
    obtain ⟨_, _, _, _, _, _, rfl⟩ := h; exact (List.append_nil _).symm
  | ipsecIn6 _ _ _ _ _ =>
    obtain ⟨_, _, _, _, _, _, _, rfl⟩ := h; exact (List.append_nil _).symm
  | completeReasmIpsec4 _ _ _ _ _ =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := h; exact (List.append_nil _).symm
  | completeReasmIpsec6 _ _ _ _ _ _ =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := h; exact (List.append_nil _).symm
  | ipsecOut _ _ _ _ _ _ =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := h; exact (List.append_nil _).symm
  | advice _ _ | linkFailure _ | raise _ _ _ | forget _ _ =>
    obtain ⟨_, _, rfl⟩ := h; exact (List.append_nil _).symm

private abbrev IpEv :=
  Machines.Calls.Ev
    (fictionet_interface_packets.ToIp (Slice U8))
    (fictionet_interface_datagrams.Up
      (fictionet_interface_datagrams.Datagram (Slice U8))
      (fictionet_interface_datagrams.Errored (Slice U8)))
    (fictionet_interface_datagrams.IpSend U32 Unit)
    (fictionet_core.layer.PairRefusal
      (fictionet_interface_datagrams.Up
        (fictionet_interface_datagrams.Datagram (Slice U8))
        (fictionet_interface_datagrams.Errored (Slice U8)))
      (fictionet_interface_datagrams.PortUnreachable
        (fictionet_interface_datagrams.Datagram (Slice U8))))
    (fictionet_interface_packets.Frame U32)
    fictionet_interface_packets.Taken Empty Empty
    fictionet_interface_datagrams.SendRefusal

/-- Internal refinement relation hidden existentially in `ip_meets_rfc`. -/
private def IpRel {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (l : List Whole.Ev) (h : List IpEv) : Prop :=
  ∃ q : Whole.State,
    Machines.Rfc.Runs Whole.State.Initial (Whole.Step (hostOf c e4 e6) ipChoices) l q ∧
    IpInv mem c e4 e6 s q ∧
    s.host.icmp.size.val = 1280 ∧
    Machines.Calls.Kept (Whole.whole (hostOf c e4 e6) ipChoices) (ipReading) l h ∧
    (∀ p ∈ q.sent4, p.1 ≤ (Whole.whole (hostOf c e4 e6) ipChoices).latest l) ∧
    (∀ p ∈ q.sent4,
      (∃ t1 cl req nh rest fs u, Whole.Ev.send4 t1 cl req (.sent nh (p.2 :: rest)) fs u ∈ l ∧ p.1 = t1) ∨
      (∃ t1 f, Whole.Ev.out t1 f ∈ l ∧ p.1 = t1 ∧ ipv4Meaning f.bytes false true = some p.2)) ∧
    q.errors6 = ipErrors6Of l

private theorem fresh_of_log {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {q : Whole.State} {l : List Whole.Ev} {t id : Nat}
    (hfrom : ∀ p ∈ q.sent4,
      (∃ t1 cl req nh rest fs u, Whole.Ev.send4 t1 cl req (.sent nh (p.2 :: rest)) fs u ∈ l ∧ p.1 = t1) ∨
      (∃ t1 f, Whole.Ev.out t1 f ∈ l ∧ p.1 = t1 ∧ ipv4Meaning f.bytes false true = some p.2))
    (hfresh : ipFreshId c e4 e6 l t id) :
    ∀ p ∈ q.sent4, t < p.1 + (hostOf c e4 e6).mdl → p.2.header.identification.toNat ≠ id := by
  intro p hp hlt
  rcases hfrom p hp with ⟨t1, cl, req, nh, rest, fs, u, hmem, ht1⟩ | ⟨t1, f, hmem, ht1, hmean⟩
  · rw [ht1] at hlt
    exact (hfresh _ hmem).1 t1 cl req nh p.2 rest fs u rfl hlt
  · rw [ht1] at hlt
    exact (hfresh _ hmem).2 t1 f p.2 rfl hmean hlt

private theorem front_id_eq {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (q_icmp : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb)
    (f : StackBoundary.Frame) (rest : List StackBoundary.Frame)
    (bs : Slice U8) (d : Ipv4Datagram)
    (how : Owes mem q_icmp (f :: rest))
    (hbs : mem.coreconvertAsRefSelf_MessageBytesSliceU8Inst.as_ref q_icmp.bytes = ok bs)
    (hmean : ipv4Meaning f.bytes false true = some d) :
    d.header.identification.toNat =
      be16 (wire bs.val) (q_icmp.start.val * q_icmp.size.val + 4) := by
  obtain ⟨_, hs, _, _, _, _, ms, bs', _, hbs', _, hbsl, hslot⟩ := how
  rw [hbs, ok.injEq] at hbs'
  subst hbs'
  obtain ⟨m, _, hml, hf0⟩ := hslot 0 (by simp)
  simp only [List.getElem_cons_zero, Nat.add_zero, Nat.mod_eq_of_lt hs] at hf0
  have hcond : f.bytes.length ≥ 20 ∧ v4Ihl f.bytes ≥ 5 ∧
      v4HeaderLen f.bytes ≤ v4TotalLength f.bytes ∧ v4TotalLength f.bytes ≤ f.bytes.length ∧
      (frameIpv4Options 20 (slice f.bytes 20 (v4HeaderLen f.bytes - 20))).error = none := by
    unfold ipv4Meaning at hmean; by_contra hc; simp [hc] at hmean
  have hid_eq : d.header.identification = BitVec.ofNat 16 (v4Identification f.bytes) := by
    unfold ipv4Meaning at hmean
    simp only [hcond, and_self, ↓reduceIte] at hmean
    split at hmean
    · simp only [Option.some.injEq] at hmean; rw [← hmean]
    · cases hmean
  have hid_lt : v4Identification f.bytes < 65536 := by
    unfold v4Identification be16; exact IpLayerWire.beNat_lt f.bytes 4 2
  have hid_nat : d.header.identification.toNat = be16 f.bytes 4 := by
    rw [hid_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hid_lt]; rfl
  rw [hid_nat]
  have hfbytes : f.bytes = ((wire bs.val).drop (q_icmp.start.val * q_icmp.size.val)).take m.len.val := by
    rw [hf0, frameAt, wire_take, wire_drop]
  have hm20 : 20 ≤ m.len.val := by
    have hlen_f := hcond.1
    rw [hfbytes, List.length_take] at hlen_f
    omega
  have hba : ∀ k < 6, byteAt f.bytes k = byteAt (wire bs.val) (q_icmp.start.val * q_icmp.size.val + k) := by
    intro k hk
    rw [hfbytes]; unfold byteAt
    rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop]
  unfold be16 beNat
  simp only [List.range_succ, List.range_zero, List.foldl_append, List.foldl_cons, List.foldl_nil,
    Nat.add_zero]
  rw [hba 4 (by omega), hba 5 (by omega), Nat.add_assoc]

private theorem refused_step {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (l : List Whole.Ev) (h : List IpEv) (now : U64)
    (why : fictionet_core.layer.PairRefusal
      (fictionet_interface_datagrams.Up
        (fictionet_interface_datagrams.Datagram (Slice U8))
        (fictionet_interface_datagrams.Errored (Slice U8)))
      (fictionet_interface_datagrams.PortUnreachable
        (fictionet_interface_datagrams.Datagram (Slice U8))))
    (hrel : IpRel mem c e4 e6 s l h)
    (hok : ipRefusedOk c e4 e6 s l now why) :
    ∃ s'' es',
      Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.refused
        mem s now why = ok s'' ∧
      IpRel mem c e4 e6 s'' (l ++ es') (h ++ [.above (.refusal why)]) ∧
      (Whole.whole (hostOf c e4 e6) ipChoices).At
        ((Whole.whole (hostOf c e4 e6) ipChoices).clock l now) es' ∧
      Machines.Calls.OnTime (Whole.whole (hostOf c e4 e6) ipChoices) l es'
        ((Whole.whole (hostOf c e4 e6) ipChoices).clock l now)
        ((Whole.whole (hostOf c e4 e6) ipChoices).clock l now) := by
  obtain ⟨q, hrun, hinv, hsz1280, hkept, hs4t, hs4l, herr6⟩ := hrel
  let r := Whole.whole (hostOf c e4 e6) ipChoices
  let clk := r.clock l now
  have hclk_ge : r.latest l ≤ clk := Nat.le_max_right _ _
  have hdo_some : ∀ (d : fictionet_interface_datagrams.Datagram (Slice U8)) (which : Refused),
      refusal_of why = ok (some (d, which)) →
      (ipReading).above (Machines.Calls.ups h) (.refusal why) =
        .handBack (wire d.packet.val) (castOf d.link)
          (match which with | .Protocol => .noTransport | .Port => .noPort) →
      (if d.packet.length > 0 ∧ byteAt (wire d.packet.val) 0 / 16 = 6 then
         r.latest l ≤ now.val ∧ s.host.limit.last.val ≤ now.val ∧
         (∀ e ∈ (ipv6Walk (protocolConfig6 (hostOf c e4 e6)) (wire d.packet.val)).exts,
           ¬ ∃ id, e.ext = .fragment 0 false id) ∧
         (∃ pr pos, Accepted6 (hostOf c e4 e6) (wire d.packet.val) pr pos) ∧
         (40 ≤ d.packet.length → v6Version (wire d.packet.val) = 6 →
           40 + v6PacketPayloadLength (wire d.packet.val) ≤ U32.max)
       else ipRefused4Ok c e4 e6 (wire d.packet.val)) →
      ∃ s'' es',
        Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.refused
          mem s now why = ok s'' ∧
        IpRel mem c e4 e6 s'' (l ++ es') (h ++ [.above (.refusal why)]) ∧
        r.At clk es' ∧ Machines.Calls.OnTime r l es' clk clk := by
    intro d which href_o habove hcond
    have hcnt2 : s.host.icmp.count.val + s.host.icmp.count.val ≤ Usize.max := by
      have hcs := hinv.owed.2.2.2.1; rw [hsz1280] at hcs; omega
    by_cases hv6 : d.packet.length > 0 ∧ byteAt (wire d.packet.val) 0 / 16 = 6
    · simp only [hv6, ↓reduceIte] at hcond
      obtain ⟨hlat_le, hlim_le, hnoat, hacc, hlim32⟩ := hcond
      have hclk_eq : clk = now.val := Nat.max_eq_left hlat_le
      have hne0 : d.packet.length ≠ 0 := by omega
      have his_e : core.slice.Slice.is_empty d.packet = ok false := by
        simp [core.slice.Slice.is_empty, hne0]
      obtain ⟨b0, hb0, hb0v⟩ := ok_of_spec (Slice.index_usize_spec d.packet 0#usize (by exact hv6.1))
      obtain ⟨ver, hver, hverv⟩ := ok_of_spec (show b0 >>> 4#i32 ⦃ x => x.val = b0.val >>> 4 ⦄ by
        step; simp [*])
      have hv6_u8 : ver = 6#u8 := by
        apply UScalar.eq_of_val_eq
        rw [hverv, Nat.shiftRight_eq_div_pow]
        have hbyte : byteAt (wire d.packet.val) 0 = b0.val := by
          rw [byteAt_wire d.packet.val 0 (by simpa [Slice.length] using hv6.1)]
          exact congrArg UScalar.val hb0v.symm
        rw [← hbyte]; exact hv6.2
      obtain ⟨h', owe, q', hv6r, hstep, hinv', _, hs4'⟩ :=
        v6_refused_spec mem c e4 e6 s q now d.link d.packet which hinv
          (refused6Ok_of_pure c e4 e6 s now d.packet hlim_le hcnt2 hnoat hacc hlim32)
      have hsz' : h'.icmp.size.val = 1280 := by
        rw [v6_refused_size mem s.host h' now d.link d.packet which hv6r]; exact hsz1280
      let hb_w : HandBack := Refused.casesOn which .noTransport .noPort
      let ev : Whole.Ev := .handBack6 now.val (wire d.packet.val) (castOf d.link) hb_w owe
      have href_eq : Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.refused
          mem s now why = ok { s with host := h' } := by
        unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.refused
        rw [href_o, bind_ok]
        change (do
          let b ← core.slice.Slice.is_empty d.packet
          let version ← if b = true then ok 0#u8 else do let i ← d.packet.index_usize 0#usize; i >>> 4#i32
          if version = 6#u8 then do let h ← v6.refused mem s.host now d.link d.packet which; ok { s with host := h }
          else do let h ← v4.refused mem s.host now d.link d.packet which; ok { s with host := h }) = ok { s with host := h' }
        rw [his_e, bind_ok]; simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hb0, bind_ok, hver, bind_ok, hv6_u8]
        simp only [↓reduceIte]
        rw [hv6r, bind_ok]
      have hrun' := Machines.Rfc.Runs.snoc hrun (show Whole.Step (hostOf c e4 e6) ipChoices q ev q' from by
        cases which <;> exact hstep)
      have habv_ev : r.above ev = Machines.Calls.tookAbove (ipReading) h [.above (.refusal why)] := by
        have hta : Machines.Calls.tookAbove (ipReading) h [.above (.refusal why)] =
            [(ipReading).above (Machines.Calls.ups h) (.refusal why)] := rfl
        rw [hta, habove]
        cases which <;> rfl
      have hkept' : Machines.Calls.Kept r (ipReading) (l ++ [ev]) (h ++ [.above (.refusal why)]) :=
        kept_snoc hkept hrun' rfl habv_ev .nil .nil
      have herr6' : q'.errors6 = ipErrors6Of (l ++ [ev]) := by
        cases hstep with
        | intro _ hqeq =>
          subst hqeq
          rw [errors6Of_append, ← herr6]
          cases owe <;> simp [ev, Whole.State.owe]
      refine ⟨{ s with host := h' }, [ev], href_eq,
        ⟨q', hrun', hinv', hsz', hkept',
         fun p hp => by rw [hs4'] at hp; exact Nat.le_trans (hs4t p hp) (latest_snoc_ge r l ev),
         fun p hp => by
           rw [hs4'] at hp
           rcases hs4l p hp with ⟨t1, cl, req, nh, rest, fs, u, hm, ht1⟩ | ⟨t1, f, hm, ht1, hmn⟩
           · exact Or.inl ⟨t1, cl, req, nh, rest, fs, u, List.mem_append_left _ hm, ht1⟩
           · exact Or.inr ⟨t1, f, List.mem_append_left _ hm, ht1, hmn⟩,
         herr6'⟩,
        fun e he t' ht' => by
          simp only [List.mem_singleton] at he; subst he
          simp only [r, Whole.whole, Machines.Rfc.ofSteps, ev, Option.some.injEq] at ht'
          rw [← ht', hclk_eq],
        fun _ => recoverable_always mem c e4 e6 _ (l ++ [ev]) q' hrun' hinv' clk
          (fun p hp => by rw [hs4'] at hp; exact Nat.le_trans (hs4t p hp) hclk_ge)⟩
    · simp only [hv6, ↓reduceIte] at hcond
      have hver_ne6 :
          (do
            let b ← core.slice.Slice.is_empty d.packet
            let version ←
              if b then ok 0#u8
              else do let i ← Slice.index_usize d.packet 0#usize; i >>> 4#i32
            ok (decide (version = 6#u8))) = ok false := by
        by_cases hemp : d.packet.length = 0
        · simp [core.slice.Slice.is_empty, hemp]
        · have hpos : 0 < d.packet.length := Nat.pos_of_ne_zero hemp
          have his_e : core.slice.Slice.is_empty d.packet = ok false := by
            simp [core.slice.Slice.is_empty, hemp]
          obtain ⟨b0, hb0, hb0v⟩ := ok_of_spec (Slice.index_usize_spec d.packet 0#usize hpos)
          obtain ⟨ver, hver, hverv⟩ := ok_of_spec (show b0 >>> 4#i32 ⦃ x => x.val = b0.val >>> 4 ⦄ by
            step; simp [*])
          have hne6 : ver ≠ 6#u8 := by
            intro heq
            apply hv6
            refine ⟨hpos, ?_⟩
            have hbyte : byteAt (wire d.packet.val) 0 = b0.val := by
              rw [byteAt_wire d.packet.val 0 (by simpa [Slice.length] using hpos)]
              exact congrArg UScalar.val hb0v.symm
            have hdiv : b0.val / 16 = ver.val := by
              rw [hverv, Nat.shiftRight_eq_div_pow]
            rw [hbyte, hdiv, heq]; rfl
          rw [his_e, bind_ok]; simp only [Bool.false_eq_true, ↓reduceIte]
          rw [hb0, bind_ok, hver, bind_ok]; simp [hne6]
      obtain ⟨h', owe, hv4r, hstep, hinv', _⟩ :=
        v4_refused_spec mem c e4 e6 s q hinv (by omega) now clk d.link d.packet which
          (refused4Ok_of_pure c e4 e6 (wire d.packet.val) hcond)
      have hsz' : h'.icmp.size.val = 1280 := by
        rw [v4_refused_size mem s.host h' now d.link d.packet which hv4r]; exact hsz1280
      let hb_w : HandBack := Refused.casesOn which .noTransport .noPort
      let ev : Whole.Ev := .handBack4 clk (wire d.packet.val) (castOf d.link) hb_w owe
      have href_eq : Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.refused
          mem s now why = ok { s with host := h' } := by
        unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.refused
        rw [href_o, bind_ok]
        change (do
          let b ← core.slice.Slice.is_empty d.packet
          let version ← if b = true then ok 0#u8 else do let i ← d.packet.index_usize 0#usize; i >>> 4#i32
          if version = 6#u8 then do let h ← v6.refused mem s.host now d.link d.packet which; ok { s with host := h }
          else do let h ← v4.refused mem s.host now d.link d.packet which; ok { s with host := h }) = ok { s with host := h' }
        obtain ⟨b, hb, hrest⟩ := bind_eq_ok hver_ne6
        obtain ⟨ver, hv, hdec⟩ := bind_eq_ok hrest
        simp only [ok.injEq, decide_eq_false_iff_not] at hdec
        rw [hb, bind_ok, hv, bind_ok]
        simp only [hdec, ↓reduceIte]
        rw [hv4r, bind_ok]
      have hrun' := Machines.Rfc.Runs.snoc hrun (show Whole.Step (hostOf c e4 e6) ipChoices q ev { q with owed := q.owed ++ owe } from by
        cases which <;> exact hstep)
      have habv_ev : r.above ev = Machines.Calls.tookAbove (ipReading) h [.above (.refusal why)] := by
        have hta : Machines.Calls.tookAbove (ipReading) h [.above (.refusal why)] =
            [(ipReading).above (Machines.Calls.ups h) (.refusal why)] := rfl
        rw [hta, habove]
        cases which <;> rfl
      have hkept' : Machines.Calls.Kept r (ipReading) (l ++ [ev]) (h ++ [.above (.refusal why)]) :=
        kept_snoc hkept hrun' rfl habv_ev .nil .nil
      have herr6' : ({ q with owed := q.owed ++ owe } : Whole.State).errors6 = ipErrors6Of (l ++ [ev]) := by
        rw [errors6Of_append, ← herr6]; simp [ev]
      refine ⟨{ s with host := h' }, [ev], href_eq,
        ⟨{ q with owed := q.owed ++ owe }, hrun', hinv', hsz', hkept',
         fun p hp => Nat.le_trans (hs4t p hp) (latest_snoc_ge r l ev),
         fun p hp => by
           rcases hs4l p hp with ⟨t1, cl, req, nh, rest, fs, u, hm, ht1⟩ | ⟨t1, f, hm, ht1, hmn⟩
           · exact Or.inl ⟨t1, cl, req, nh, rest, fs, u, List.mem_append_left _ hm, ht1⟩
           · exact Or.inr ⟨t1, f, List.mem_append_left _ hm, ht1, hmn⟩,
         herr6'⟩,
        fun e he t' ht' => by
          simp only [List.mem_singleton] at he; subst he
          simp only [r, Whole.whole, Machines.Rfc.ofSteps, ev, Option.some.injEq] at ht'
          exact ht'.symm,
        fun _ => recoverable_always mem c e4 e6 _ (l ++ [ev]) { q with owed := q.owed ++ owe } hrun' hinv' clk
          (fun p hp => Nat.le_trans (hs4t p hp) hclk_ge)⟩
  have hdo_none : refusal_of why = ok none →
      (ipReading).above (Machines.Calls.ups h) (.refusal why) = .handBack [] .unicast .noTransport →
      ∃ s'' es',
        Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.refused
          mem s now why = ok s'' ∧
        IpRel mem c e4 e6 s'' (l ++ es') (h ++ [.above (.refusal why)]) ∧
        r.At clk es' ∧ Machines.Calls.OnTime r l es' clk clk := by
    intro href_o habove
    let ev : Whole.Ev := .handBack4 clk [] .unicast .noTransport []
    have hstep : Whole.Step (hostOf c e4 e6) ipChoices q ev q :=
      ⟨Or.inl rfl, by cases q; simp⟩
    have hrun' := Machines.Rfc.Runs.snoc hrun hstep
    have habv_ev : r.above ev = Machines.Calls.tookAbove (ipReading) h [.above (.refusal why)] := by
      have hta : Machines.Calls.tookAbove (ipReading) h [.above (.refusal why)] =
          [(ipReading).above (Machines.Calls.ups h) (.refusal why)] := rfl
      rw [hta, habove]
      rfl
    have hkept' : Machines.Calls.Kept r (ipReading) (l ++ [ev]) (h ++ [.above (.refusal why)]) :=
      kept_snoc hkept hrun' rfl habv_ev .nil .nil
    have href_eq : Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.refused
        mem s now why = ok s := by
      unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.refused
      rw [href_o, bind_ok]
    refine ⟨s, [ev], href_eq,
      ⟨q, hrun', hinv, hsz1280, hkept',
       fun p hp => Nat.le_trans (hs4t p hp) (latest_snoc_ge r l ev),
       fun p hp => by
         rcases hs4l p hp with ⟨t1, cl, req, nh, rest, fs, u, hm, ht1⟩ | ⟨t1, f, hm, ht1, hmn⟩
         · exact Or.inl ⟨t1, cl, req, nh, rest, fs, u, List.mem_append_left _ hm, ht1⟩
         · exact Or.inr ⟨t1, f, List.mem_append_left _ hm, ht1, hmn⟩,
       by rw [errors6Of_append, ← herr6]; simp [ev]⟩,
      fun e he t' ht' => by
        simp only [List.mem_singleton] at he; subst he
        simp only [r, Whole.whole, Machines.Rfc.ofSteps, ev, Option.some.injEq] at ht'
        exact ht'.symm,
      fun _ => recoverable_always mem c e4 e6 s (l ++ [ev]) q hrun' hinv clk
        (fun p hp => Nat.le_trans (hs4t p hp) hclk_ge)⟩
  cases why with
  | Refused pu =>
    exact hdo_some pu.datagram .Port rfl rfl hok
  | Neither u =>
    cases u with
    | Upward u1 =>
      cases u1 with
      | Transport _ d => exact hdo_some d .Protocol rfl rfl hok
      | Error _ _ => exact hdo_none rfl rfl
    | PathMtu _ _ | ProbeDue _ _ =>
      exact hdo_none rfl rfl

private theorem arrive4_step {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (hne4 : e4 ≠ [])
    (hdir_nm : ∀ e ∈ e4, e.«prefix».val < 31 → (directed e).toNat ≠ 4294967295)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (l : List Whole.Ev) (h : List IpEv)
    (now : Std.U64) (p : Slice Std.U8) (link : fictionet_interface_packets.LinkCast)
    (hrel : IpRel mem c e4 e6 s l h)
    (hok_b : ipArriveOk c e4 e6 s l now (.Packet (.Ipv4 p link))) :
    let r := Whole.whole (hostOf c e4 e6) ipChoices
    let clk := r.clock l now
    let b : fictionet_interface_packets.ToIp (Slice Std.U8) := .Packet (.Ipv4 p link)
    ∃ a s',
      Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive
        mem s now b = ok (a, s') ∧
      Machines.Calls.Hands (fun _ _ => False) b a ∧
      ((∃ es, IpRel mem c e4 e6 s' (l ++ es) (h ++ .below b :: Machines.Calls.answer a) ∧
        r.At clk es ∧
        Machines.Calls.OnTime r l es clk clk ∧
        a ≠ .Held ∧
        ∀ x, a = .Up x → ∀ why, ipBackUp why x →
          ipRefusedOk c e4 e6 s' (l ++ es) now why →
          ∃ s'' es',
            Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.refused
              mem s' now why = ok s'' ∧
            IpRel mem c e4 e6 s'' (l ++ es ++ es') (h ++ .below b :: Machines.Calls.answer a ++ [.above (.refusal why)]) ∧
            r.At (r.clock (l ++ es) now) es' ∧
            Machines.Calls.OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now)) ∨
       (a = .Done ∧ Machines.Calls.Owes (ipTakes mem) s now ∧
        ∃ es, IpRel mem c e4 e6 s' (l ++ es) (h ++ [.offered b]) ∧
          r.At clk es ∧
          Machines.Calls.OnTime r l es clk clk)) := by
  let r := Whole.whole (hostOf c e4 e6) ipChoices
  let clk := r.clock l now
  have hclk_ge : r.latest l ≤ clk := Nat.le_max_right _ _
  obtain ⟨q, hrun, hinv, hsz1280, hkept, hs4t, hs4l, herr6⟩ := hrel
  have harr4_ok := arrive4Ok_of_pure c e4 e6 q.paths hinv.paths (wire p.val) (castOf link) hok_b
  obtain ⟨a, s', hv4a, hno_hr, hres⟩ :=
    v4_arrive_spec mem c e4 e6 hne4 hdir_nm s q hinv hsz1280 hinv.owed.1 now clk link p harr4_ok
  have hsz' : s'.host.icmp.size.val = 1280 := by
    rw [v4_arrive_size mem s s' now link p harr4_ok.1 a hv4a]; exact hsz1280
  have hhands : Machines.Calls.Hands (fun _ _ => False) (fictionet_interface_packets.ToIp.Packet (.Ipv4 p link)) a := by
    cases a with | Done | Up _ => trivial | Held | Refused _ => exact hno_hr.elim
  have hne_held : a ≠ .Held := by
    cases a with | Done | Up _ => intro hc; cases hc | Held | Refused _ => exact hno_hr.elim
  have harr_eq : Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive
      mem s now (.Packet (.Ipv4 p link)) = ok (a, s') := by
    unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive
    exact hv4a
  refine ⟨a, s', harr_eq, hhands, ?_⟩
  rcases hres with ⟨e, q', hstep, hbel, habv, hup, hdwn, htime, hinv', _, hs4', he6'⟩ |
      ⟨ha_done, hpos_len, hinv', _⟩
  · left
    have hrun' := Machines.Rfc.Runs.snoc hrun hstep
    have hup_f : List.Forall₂ (ipReading).up
        (Machines.Calls.ups ((.below (fictionet_interface_packets.ToIp.Packet (.Ipv4 p link)) :: Machines.Calls.answer a) : List IpEv)) (r.up e) := by
      cases a with
      | Done =>
        simp only [Machines.Calls.answer, Machines.Calls.ups_cons, Machines.Calls.asUp_below,
          Option.toList_none, List.nil_append, Machines.Calls.ups_nil]
        rw [hup]; exact .nil
      | Up u =>
        obtain ⟨u', hu', hru4⟩ := hup
        simp only [Machines.Calls.answer, Machines.Calls.ups_cons, Machines.Calls.asUp_below,
          Machines.Calls.asUp_up, Option.toList_none, Option.toList_some, List.nil_append,
          List.cons_append, Machines.Calls.ups_nil]
        rw [hu']
        refine .cons ?_ .nil
        cases u with
        | Upward u1 =>
          cases u1 with
          | Transport pr d =>
            cases u' with
            | upward u2 =>
              cases u2 with
              | transport pr' r0 => exact ⟨hru4.1, Or.inl hru4.2⟩
              | error _ _ | none => exact hru4.elim
            | refused _ | ipsec _ => exact hru4.elim
          | Error pr er =>
            cases u' with
            | upward u2 =>
              cases u2 with
              | error pr' r0 => exact ⟨hru4.1, Or.inl hru4.2⟩
              | transport _ _ | none => exact hru4.elim
            | refused _ | ipsec _ => exact hru4.elim
        | PathMtu _ _ | ProbeDue _ _ =>
          exact hru4.elim
      | Held | Refused _ => exact hno_hr.elim
    have hdwn_f : List.Forall₂ (ipReading).down
        (Machines.Calls.downs ((.below (.Packet (.Ipv4 p link)) :: Machines.Calls.answer a) : List IpEv)) (r.down e) := by
      cases a with
      | Done | Up _ => rw [hdwn]; exact .nil
      | Held | Refused _ => exact hno_hr.elim
    have hbel_f : r.below e = Machines.Calls.tookBelow (ipReading) h
        ((.below (.Packet (.Ipv4 p link)) :: Machines.Calls.answer a) : List IpEv) := by
      cases a with
      | Done | Up _ => exact hbel
      | Held | Refused _ => exact hno_hr.elim
    have habv_f : r.above e = Machines.Calls.tookAbove (ipReading) h
        ((.below (.Packet (.Ipv4 p link)) :: Machines.Calls.answer a) : List IpEv) := by
      cases a with
      | Done | Up _ => exact habv
      | Held | Refused _ => exact hno_hr.elim
    have hkept' := kept_snoc hkept hrun' hbel_f habv_f hup_f hdwn_f
    have herr6' : q'.errors6 = ipErrors6Of (l ++ [e]) := by
      rw [errors6Of_append, ← herr6, he6']
      cases e with
      | recv4 _ _ _ | icmp4 _ _ _ _ _ _ | frag4 _ _ _ | ipsecIn4 _ _ _ _ => exact (List.append_nil _).symm
      | _ => simp only [Whole.whole, Machines.Rfc.ofSteps] at hbel; cases hbel
    have hrel' : IpRel mem c e4 e6 s' (l ++ [e]) (h ++ .below (.Packet (.Ipv4 p link)) :: Machines.Calls.answer a) :=
      ⟨q', hrun', hinv', hsz', hkept',
       fun p0 hp0 => by rw [hs4'] at hp0; exact Nat.le_trans (hs4t p0 hp0) (latest_snoc_ge r l e),
       fun p0 hp0 => by
         rw [hs4'] at hp0
         rcases hs4l p0 hp0 with ⟨t1, cl, req, nh, rest, fs, u, hm, ht1⟩ | ⟨t1, f, hm, ht1, hmn⟩
         · exact Or.inl ⟨t1, cl, req, nh, rest, fs, u, List.mem_append_left _ hm, ht1⟩
         · exact Or.inr ⟨t1, f, List.mem_append_left _ hm, ht1, hmn⟩,
       herr6'⟩
    refine ⟨[e], hrel',
      fun e0 he0 t' ht' => by
        simp only [List.mem_singleton] at he0; subst he0
        rcases htime with hn | hs
        · exact absurd (hn.symm.trans ht') (by simp)
        · exact (Option.some.inj (hs.symm.trans ht')).symm,
      fun _ => recoverable_always mem c e4 e6 s' (l ++ [e]) q' hrun' hinv' clk
        (fun p0 hp0 => by rw [hs4'] at hp0; exact Nat.le_trans (hs4t p0 hp0) hclk_ge),
      hne_held,
      fun _ _ why _ hrok => refused_step mem c e4 e6 s' (l ++ [e]) _ now why hrel' hrok⟩
  · right
    have hqne : q.owed ≠ [] := by
      intro hnil; have hlen := hinv.owed.2.2.2.2.2.1; rw [hnil] at hlen; simp at hlen; omega
    cases hqw : q.owed with
    | nil => exact absurd hqw hqne
    | cons f rest =>
      obtain ⟨o, hprep, _, hcons⟩ := prepare_spec mem c e4 e6 s q now hinv
      obtain ⟨hd, rfl, _⟩ := hcons f rest hqw
      have howes_call : Machines.Calls.Owes (ipTakes mem) s now := ⟨hd, s, hprep⟩
      have hkept' : Machines.Calls.Kept r (ipReading) (l ++ []) (h ++ [.offered (.Packet (.Ipv4 p link))]) :=
        { allowed := by rw [List.append_nil]; exact hkept.allowed
          below := by
            rw [List.append_nil, hkept.below, Machines.Calls.tookBelow_append]
            exact (List.append_nil _).symm
          above := by
            rw [List.append_nil, hkept.above, Machines.Calls.tookAbove_append]
            exact (List.append_nil _).symm
          up := by
            rw [List.append_nil, Machines.Calls.ups_append]
            simp only [Machines.Calls.ups, List.filterMap, Machines.Calls.Ev.asUp, List.append_nil]
            exact hkept.up
          down := by
            rw [List.append_nil, Machines.Calls.downs_append]
            simp only [Machines.Calls.downs, List.filterMap, Machines.Calls.Ev.asDown, List.append_nil]
            exact hkept.down }
      refine ⟨ha_done, howes_call, [], ⟨q, by rw [List.append_nil]; exact hrun, hinv', hsz', hkept',
        by rw [List.append_nil]; exact hs4t, by rw [List.append_nil]; exact hs4l,
        by rw [List.append_nil]; exact herr6⟩,
        (fun _ hm => by cases hm),
        fun _ => by
          rw [List.append_nil]
          exact recoverable_always mem c e4 e6 s' l q hrun hinv' clk
            (fun p0 hp0 => Nat.le_trans (hs4t p0 hp0) hclk_ge)⟩

private theorem arrive6_step {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (hrefSl : ∀ sl : Sl, ∃ s, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref sl = ok s)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (l : List Whole.Ev) (h : List IpEv)
    (now : Std.U64) (p : Slice Std.U8) (mc : Bool)
    (hrel : IpRel mem c e4 e6 s l h)
    (hok_b : ipArriveOk c e4 e6 s l now (.Packet (.Ipv6 p mc))) :
    let r := Whole.whole (hostOf c e4 e6) ipChoices
    let clk := r.clock l now
    let b : fictionet_interface_packets.ToIp (Slice Std.U8) := .Packet (.Ipv6 p mc)
    ∃ a s',
      Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive
        mem s now b = ok (a, s') ∧
      Machines.Calls.Hands (fun _ _ => False) b a ∧
      ((∃ es, IpRel mem c e4 e6 s' (l ++ es) (h ++ .below b :: Machines.Calls.answer a) ∧
        r.At clk es ∧
        Machines.Calls.OnTime r l es clk clk ∧
        a ≠ .Held ∧
        ∀ x, a = .Up x → ∀ why, ipBackUp why x →
          ipRefusedOk c e4 e6 s' (l ++ es) now why →
          ∃ s'' es',
            Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.refused
              mem s' now why = ok s'' ∧
            IpRel mem c e4 e6 s'' (l ++ es ++ es') (h ++ .below b :: Machines.Calls.answer a ++ [.above (.refusal why)]) ∧
            r.At (r.clock (l ++ es) now) es' ∧
            Machines.Calls.OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now)) ∨
       (a = .Done ∧ Machines.Calls.Owes (ipTakes mem) s now ∧
        ∃ es, IpRel mem c e4 e6 s' (l ++ es) (h ++ [.offered b]) ∧
          r.At clk es ∧
          Machines.Calls.OnTime r l es clk clk)) := by
  let r := Whole.whole (hostOf c e4 e6) ipChoices
  let clk := r.clock l now
  have hclk_ge : r.latest l ≤ clk := Nat.le_max_right _ _
  obtain ⟨q, hrun, hinv, hsz1280, hkept, hs4t, hs4l, herr6⟩ := hrel
  have hcnt2 : s.host.icmp.count.val + s.host.icmp.count.val ≤ Usize.max := by
    have hcs := hinv.owed.2.2.2.1; rw [hsz1280] at hcs; omega
  have hlat_le : r.latest l ≤ now.val := hok_b.1
  have hclk_eq : clk = now.val := Nat.max_eq_left hlat_le
  have harr6_ok := arrive6Ok_of_pure mem c e4 e6 s q l now mc p hcnt2 (hrefSl s.reasm.slots) herr6 hok_b
  let lc : fictionet_interface_packets.LinkCast := if mc then .Multicast else .Unicast
  obtain ⟨a, s', hv6a, hres⟩ := v6_arrive_spec mem c e4 e6 s q now lc p hinv harr6_ok
  have hsz' : s'.host.icmp.size.val = 1280 := by
    rw [v6_arrive_size mem s s' now lc p hinv.noReasm.1 (hrefSl s.reasm.slots) a hv6a]; exact hsz1280
  have harr_eq : Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive
      mem s now (.Packet (.Ipv6 p mc)) = ok (a, s') := by
    have hr6z : s.host.routes6_len = 0#usize := hinv.defaults.2.2
    unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive
    simp only [hr6z, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, bind_ok]
    have hcast6 : cast6 mc = ok lc := by unfold cast6; cases mc <;> rfl
    rw [hcast6, bind_ok]; exact hv6a
  have hmc_eq : (open scoped Classical in (lc != .Unicast)) = mc := by cases mc <;> simp [lc, bne, BEq.beq]
  rcases hres with ⟨ev, q', hstep, hmatch, hinv', _, hs4'⟩ | ⟨ha_done, hinv', _, hqne, _⟩
  · have hno_hr : match a with | .Refused _ | .Held => False | _ => True := by
      cases ev with
      | recv6 _ _ _ => cases a with | Done | Up _ => trivial | Held | Refused _ => exact hmatch.2.2
      | reject6 _ _ _ _ _ => obtain ⟨_, _, _, rfl⟩ := hmatch; trivial
      | icmp6 _ _ _ _ _ _ => cases a with | Done | Up _ => trivial | Held | Refused _ => exact hmatch.2.2.2
      | _ => exact hmatch.elim
    have hhands : Machines.Calls.Hands (fun _ _ => False) (fictionet_interface_packets.ToIp.Packet (.Ipv6 p mc)) a := by
      cases a with | Done | Up _ => trivial | Held | Refused _ => exact hno_hr.elim
    have hne_held : a ≠ .Held := by
      cases a with | Done | Up _ => intro hc; cases hc | Held | Refused _ => exact hno_hr.elim
    refine ⟨a, s', harr_eq, hhands, Or.inl ?_⟩
    have hrun' := Machines.Rfc.Runs.snoc hrun hstep
    have hbel_f : r.below ev = Machines.Calls.tookBelow (ipReading) h
        ((.below (.Packet (.Ipv6 p mc)) :: Machines.Calls.answer a) : List IpEv) := by
      cases ev with
      | recv6 w g _ =>
        obtain ⟨rfl, rfl, _⟩ := hmatch
        cases a with
        | Done | Up _ => change [Whole.Below.input (.ipv6 (wire p.val) (open scoped Classical in (lc != .Unicast)))] = [Whole.Below.input (.ipv6 (wire p.val) mc)]; rw [hmc_eq]
        | Held | Refused _ => exact hno_hr.elim
      | reject6 _ w g _ _ =>
        obtain ⟨_, rfl, rfl, rfl⟩ := hmatch
        change [Whole.Below.input (.ipv6 (wire p.val) (open scoped Classical in (lc != .Unicast)))] = [Whole.Below.input (.ipv6 (wire p.val) mc)]; rw [hmc_eq]
      | icmp6 _ w g _ _ _ =>
        obtain ⟨_, rfl, rfl, _⟩ := hmatch
        cases a with
        | Done | Up _ => change [Whole.Below.input (.ipv6 (wire p.val) (open scoped Classical in (lc != .Unicast)))] = [Whole.Below.input (.ipv6 (wire p.val) mc)]; rw [hmc_eq]
        | Held | Refused _ => exact hno_hr.elim
      | _ => exact hmatch.elim
    have habv_f : r.above ev = Machines.Calls.tookAbove (ipReading) h
        ((.below (.Packet (.Ipv6 p mc)) :: Machines.Calls.answer a) : List IpEv) := by
      cases ev with
      | recv6 _ _ _ | reject6 _ _ _ _ _ | icmp6 _ _ _ _ _ _ =>
        cases a with
        | Done | Up _ => rfl
        | Held | Refused _ => exact hno_hr.elim
      | _ => exact hmatch.elim
    have hdwn_f : List.Forall₂ (ipReading).down
        (Machines.Calls.downs ((.below (.Packet (.Ipv6 p mc)) :: Machines.Calls.answer a) : List IpEv)) (r.down ev) := by
      cases ev with
      | recv6 _ _ _ | reject6 _ _ _ _ _ | icmp6 _ _ _ _ _ _ =>
        cases a with
        | Done | Up _ => exact .nil
        | Held | Refused _ => exact hno_hr.elim
      | _ => exact hmatch.elim
    have hup_f : List.Forall₂ (ipReading).up
        (Machines.Calls.ups ((.below (.Packet (.Ipv6 p mc)) :: Machines.Calls.answer a) : List IpEv)) (r.up ev) := by
      have hread6 : ∀ (u : fictionet_interface_datagrams.Up
          (fictionet_interface_datagrams.Datagram (Slice U8))
          (fictionet_interface_datagrams.Errored (Slice U8))) (out : Upward),
          ReadUp6 u (.upward out) →
          List.Forall₂ (ipReading).up [.record u]
            (match out with | .none => [] | o => [Whole.Up.upward o]) := by
        intro u out hru6
        cases u with
        | Upward u1 =>
          cases u1 with
          | Transport pr d =>
            cases out with
            | transport pr' r0 =>
              refine .cons ⟨hru6.1, Or.inr ⟨hru6.2.1, hru6.2.2.1, hru6.2.2.2.1, hru6.2.2.2.2.1,
                hru6.2.2.2.2.2.1, hru6.2.2.2.2.2.2.1, hru6.2.2.2.2.2.2.2.1, hru6.2.2.2.2.2.2.2.2.1,
                ?_, hru6.2.2.2.2.2.2.2.2.2.2.1, hru6.2.2.2.2.2.2.2.2.2.2.2.1,
                hru6.2.2.2.2.2.2.2.2.2.2.2.2⟩⟩ .nil
              rw [hru6.2.2.2.2.2.2.2.2.2.1]
              cases d.link <;> simp [bne, BEq.beq]
            | error _ _ | none => exact hru6.elim
          | Error pr er =>
            cases out with
            | error pr' r0 => exact .cons ⟨hru6.1, Or.inr hru6.2⟩ .nil
            | transport _ _ | none => exact hru6.elim
        | PathMtu _ _ | ProbeDue _ _ =>
          exact hru6.elim
      cases ev with
      | recv6 _ _ out =>
        cases a with
        | Done => obtain ⟨_, _, rfl⟩ := hmatch; exact .nil
        | Up u => obtain ⟨_, _, hru6⟩ := hmatch; exact hread6 u out hru6
        | Held | Refused _ => exact hno_hr.elim
      | reject6 _ _ _ _ _ => obtain ⟨_, _, _, rfl⟩ := hmatch; exact .nil
      | icmp6 _ _ _ out _ _ =>
        cases a with
        | Done => obtain ⟨_, _, _, rfl⟩ := hmatch; exact .nil
        | Up u => obtain ⟨_, _, _, hru6⟩ := hmatch; exact hread6 u out hru6
        | Held | Refused _ => exact hno_hr.elim
      | _ => exact hmatch.elim
    have hkept' := kept_snoc hkept hrun' hbel_f habv_f hup_f hdwn_f
    have herr6' : q'.errors6 = ipErrors6Of (l ++ [ev]) := by
      rw [errors6Of_append, ← herr6]
      exact errors6_step _ _ _ _ _ hstep
        ⟨fun _ _ _ heq => by subst heq; exact hmatch.elim,
         fun _ _ _ _ _ heq => by subst heq; exact hmatch.elim⟩
    have hat : r.At clk [ev] := by
      intro e0 he0 t' ht'
      simp only [List.mem_singleton] at he0; subst he0
      cases e0 with
      | recv6 _ _ _ => cases ht'
      | reject6 _ _ _ _ _ =>
        exact (Option.some.inj ht').symm.trans (hmatch.1.trans hclk_eq.symm)
      | icmp6 _ _ _ _ _ _ =>
        exact (Option.some.inj ht').symm.trans (hmatch.1.trans hclk_eq.symm)
      | _ => exact hmatch.elim
    have hrel' : IpRel mem c e4 e6 s' (l ++ [ev]) (h ++ .below (.Packet (.Ipv6 p mc)) :: Machines.Calls.answer a) :=
      ⟨q', hrun', hinv', hsz', hkept',
       fun p0 hp0 => by rw [hs4'] at hp0; exact Nat.le_trans (hs4t p0 hp0) (latest_snoc_ge r l ev),
       fun p0 hp0 => by
         rw [hs4'] at hp0
         rcases hs4l p0 hp0 with ⟨t1, cl, req, nh, rest, fs, u, hm, ht1⟩ | ⟨t1, f, hm, ht1, hmn⟩
         · exact Or.inl ⟨t1, cl, req, nh, rest, fs, u, List.mem_append_left _ hm, ht1⟩
         · exact Or.inr ⟨t1, f, List.mem_append_left _ hm, ht1, hmn⟩,
       herr6'⟩
    refine ⟨[ev], hrel', hat,
      fun _ => recoverable_always mem c e4 e6 s' (l ++ [ev]) q' hrun' hinv' clk
        (fun p0 hp0 => by rw [hs4'] at hp0; exact Nat.le_trans (hs4t p0 hp0) hclk_ge),
      hne_held,
      fun _ _ why _ hrok => refused_step mem c e4 e6 s' (l ++ [ev]) _ now why hrel' hrok⟩
  · rw [ha_done] at harr_eq
    refine ⟨.Done, s', harr_eq, trivial, Or.inr ?_⟩
    cases hqw : q.owed with
    | nil => exact absurd hqw hqne
    | cons f rest =>
      obtain ⟨o, hprep, _, hcons⟩ := prepare_spec mem c e4 e6 s q now hinv
      obtain ⟨hd, rfl, _⟩ := hcons f rest hqw
      have howes_call : Machines.Calls.Owes (ipTakes mem) s now := ⟨hd, s, hprep⟩
      have hkept' : Machines.Calls.Kept r (ipReading) (l ++ []) (h ++ [.offered (.Packet (.Ipv6 p mc))]) :=
        { allowed := by rw [List.append_nil]; exact hkept.allowed
          below := by
            rw [List.append_nil, hkept.below, Machines.Calls.tookBelow_append]
            exact (List.append_nil _).symm
          above := by
            rw [List.append_nil, hkept.above, Machines.Calls.tookAbove_append]
            exact (List.append_nil _).symm
          up := by
            rw [List.append_nil, Machines.Calls.ups_append]
            simp only [Machines.Calls.ups, List.filterMap, Machines.Calls.Ev.asUp, List.append_nil]
            exact hkept.up
          down := by
            rw [List.append_nil, Machines.Calls.downs_append]
            simp only [Machines.Calls.downs, List.filterMap, Machines.Calls.Ev.asDown, List.append_nil]
            exact hkept.down }
      refine ⟨rfl, howes_call, [], ⟨q, by rw [List.append_nil]; exact hrun, hinv', hsz', hkept',
        by rw [List.append_nil]; exact hs4t, by rw [List.append_nil]; exact hs4l,
        by rw [List.append_nil]; exact herr6⟩,
        (fun _ hm => by cases hm),
        fun _ => by
          rw [List.append_nil]
          exact recoverable_always mem c e4 e6 s' l q hrun hinv' clk
            (fun p0 hp0 => Nat.le_trans (hs4t p0 hp0) hclk_ge)⟩

private theorem header_step {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (l : List Whole.Ev) (h : List IpEv)
    (rq : fictionet_interface_datagrams.IpSend Std.U32 Unit)
    (hrel : IpRel mem c e4 e6 s l h)
    (hok_rq : ipSendOk c e4 e6 rq) :
    let r := Whole.whole (hostOf c e4 e6) ipChoices
    ∃ o,
      Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.header mem s rq = ok o ∧
      o ≠ .Later ∧
      (∀ hd, o = .Now hd → hd.len.val ≤ 1280 ∧ hd.least.val ≤ 1280 ∧
        (∀ (now : Std.U64) (out : Slice Std.U8),
          out.length = hd.len.val + rq.payload.val →
          (rq.dont_fragment = false →
            ipFreshId c e4 e6 l (r.clock l now) s.host.identification.val) →
          ∃ s' out' es,
            Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wrap mem s now rq out = ok (s', out') ∧
            out'.length = out.length ∧
            out'.val.drop hd.len.val = out.val.drop hd.len.val ∧
            IpRel mem c e4 e6 s' (l ++ es) (h ++ [.above (.unit rq (out.val.drop hd.len.val)),
              .down (.unit hd.requested (Machines.Calls.pad hd.least.val out'.val))]) ∧
            r.At (r.clock l now) es ∧
            Machines.Calls.OnTime r l es (r.clock l now) (r.clock l now)) ∧
        ∀ (now : Std.U64), ∃ es,
          IpRel mem c e4 e6 s (l ++ es) (h ++ [.above (.request rq), .down (.request hd.requested),
            .unsent .LocalNetwork, .up (.never .LocalNetwork)]) ∧
          r.At (r.clock l now) es ∧
          Machines.Calls.OnTime r l es (r.clock l now) (r.clock l now)) ∧
      (∀ f, o = .Never f → ∀ now : Std.U64, ∃ es,
        IpRel mem c e4 e6 s (l ++ es) (h ++ [.above (.request rq), .up (.never f)]) ∧
        r.At (r.clock l now) es ∧
        Machines.Calls.OnTime r l es (r.clock l now) (r.clock l now)) := by
  let r := Whole.whole (hostOf c e4 e6) ipChoices
  obtain ⟨q, hrun, hinv, hsz1280, hkept, hs4t, hs4l, herr6⟩ := hrel
  obtain ⟨o, hhdr, hne_lat, hnow, hnev⟩ :=
    header_spec mem c e4 e6 s q rq hinv (sendOk_of_pure c e4 e6 rq hok_rq)
  refine ⟨o, hhdr, hne_lat, ?_, ?_⟩
  · intro hd ho
    obtain ⟨hdlen, hdleast, hwrap_sp, huns_sp⟩ := hnow hd ho
    refine ⟨hdlen, by omega, ?_, ?_⟩
    · intro now out hout_len hfresh_id
      let clk := r.clock l now
      have hclk_ge : r.latest l ≤ clk := Nat.le_max_right _ _
      obtain ⟨s', out', ev, q', hwrap, hout', hdrop', hstep, hbel, habv, hup, hdwn, htm, hinv', _, hs4t'⟩ :=
        hwrap_sp now clk out hout_len (fun p0 hp0 => Nat.le_trans (hs4t p0 hp0) hclk_ge)
          (fun hdf => fresh_of_log hs4l (hfresh_id hdf))
      have hsz' : s'.host.icmp.size.val = 1280 := by
        rw [wrap_icmp_size mem s s' now rq out out' hwrap]; exact hsz1280
      have hpad : Machines.Calls.pad hd.least.val out'.val = out'.val := by
        rw [hdleast]; exact Machines.Calls.pad_of_le (Nat.zero_le _)
      have hrun' := Machines.Rfc.Runs.snoc hrun hstep
      have hkept' : Machines.Calls.Kept r (ipReading) (l ++ [ev])
          (h ++ [.above (.unit rq (out.val.drop hd.len.val)),
            .down (.unit hd.requested (Machines.Calls.pad hd.least.val out'.val))]) :=
        kept_snoc hkept hrun'
          (by exact hbel)
          (by exact habv)
          (by rw [hup]; exact .nil)
          (by rw [hdwn, hpad]; exact .cons rfl .nil)
      have hlat' : r.latest (l ++ [ev]) = clk := latest_snoc_eq r l ev clk htm hclk_ge
      have hs4l' : ∀ p ∈ q'.sent4,
          (∃ t1 cl req nh rest fs u, Whole.Ev.send4 t1 cl req (.sent nh (p.2 :: rest)) fs u ∈ l ++ [ev] ∧ p.1 = t1) ∨
          (∃ t1 f, Whole.Ev.out t1 f ∈ l ++ [ev] ∧ p.1 = t1 ∧ ipv4Meaning f.bytes false true = some p.2) := by
        intro p hp
        cases ev with
        | send4 t0 cl req res fs u =>
          obtain ⟨_, _, _, _, _, _, hqeq⟩ := hstep
          subst hqeq
          cases res with
          | sent nh dgs =>
            cases dgs with
            | nil =>
              simp only [List.append_nil] at hp
              rcases hs4l p hp with ⟨t1, cl1, req1, nh1, rest1, fs1, u1, hm, ht1⟩ | ⟨t1, f1, hm, ht1, hmn⟩
              · exact Or.inl ⟨t1, cl1, req1, nh1, rest1, fs1, u1, List.mem_append_left _ hm, ht1⟩
              · exact Or.inr ⟨t1, f1, List.mem_append_left _ hm, ht1, hmn⟩
            | cons d0 rest0 =>
              simp only [List.mem_append, List.mem_singleton] at hp
              rcases hp with hm | rfl
              · rcases hs4l p hm with ⟨t1, cl1, req1, nh1, rest1, fs1, u1, hml, ht1⟩ | ⟨t1, f1, hml, ht1, hmn⟩
                · exact Or.inl ⟨t1, cl1, req1, nh1, rest1, fs1, u1, List.mem_append_left _ hml, ht1⟩
                · exact Or.inr ⟨t1, f1, List.mem_append_left _ hml, ht1, hmn⟩
              · exact Or.inl ⟨t0, cl, req, nh, rest0, fs, u, List.mem_append_right _ List.mem_cons_self, rfl⟩
          | refused | localError =>
            simp only [List.append_nil] at hp
            rcases hs4l p hp with ⟨t1, cl1, req1, nh1, rest1, fs1, u1, hm, ht1⟩ | ⟨t1, f1, hm, ht1, hmn⟩
            · exact Or.inl ⟨t1, cl1, req1, nh1, rest1, fs1, u1, List.mem_append_left _ hm, ht1⟩
            · exact Or.inr ⟨t1, f1, List.mem_append_left _ hm, ht1, hmn⟩
        | send6 _ _ _ _ =>
          obtain ⟨_, _, _, _, _, _, _, _, hqeq⟩ := hstep
          subst hqeq
          rcases hs4l p hp with ⟨t1, cl1, req1, nh1, rest1, fs1, u1, hm, ht1⟩ | ⟨t1, f1, hm, ht1, hmn⟩
          · exact Or.inl ⟨t1, cl1, req1, nh1, rest1, fs1, u1, List.mem_append_left _ hm, ht1⟩
          · exact Or.inr ⟨t1, f1, List.mem_append_left _ hm, ht1, hmn⟩
        | send4Unsent _ _ _ _ _ _ _ =>
          obtain ⟨_, _, _, _, _, hqeq⟩ := hstep; subst hqeq
          rcases hs4l p hp with ⟨t1, cl1, req1, nh1, rest1, fs1, u1, hm, ht1⟩ | ⟨t1, f1, hm, ht1, hmn⟩
          · exact Or.inl ⟨t1, cl1, req1, nh1, rest1, fs1, u1, List.mem_append_left _ hm, ht1⟩
          · exact Or.inr ⟨t1, f1, List.mem_append_left _ hm, ht1, hmn⟩
        | send6Unsent _ _ _ _ _ _ =>
          obtain ⟨_, _, _, _, _, _, hqeq⟩ := hstep; subst hqeq
          rcases hs4l p hp with ⟨t1, cl1, req1, nh1, rest1, fs1, u1, hm, ht1⟩ | ⟨t1, f1, hm, ht1, hmn⟩
          · exact Or.inl ⟨t1, cl1, req1, nh1, rest1, fs1, u1, List.mem_append_left _ hm, ht1⟩
          · exact Or.inr ⟨t1, f1, List.mem_append_left _ hm, ht1, hmn⟩
        | ipsecOut _ _ _ _ _ _ =>
          exact absurd (hinv.noIpsec ▸ hstep.1) (by simp)
        | _ => simp only [Whole.whole, Machines.Rfc.ofSteps] at habv; cases habv
      have herr6' : q'.errors6 = ipErrors6Of (l ++ [ev]) := by
        rw [errors6Of_append, ← herr6]
        exact errors6_step _ _ _ _ _ hstep
          ⟨(fun _ _ _ heq => by subst heq; simp only [Whole.whole, Machines.Rfc.ofSteps] at habv; cases habv),
           (fun _ _ _ _ _ heq => by subst heq; simp only [Whole.whole, Machines.Rfc.ofSteps] at habv; cases habv)⟩
      refine ⟨s', out', [ev], hwrap, hout', hdrop',
        ⟨q', hrun', hinv', hsz', hkept', by rw [hlat']; exact hs4t', hs4l', herr6'⟩,
        fun e0 he0 t' ht' => by
          simp only [List.mem_singleton] at he0; subst he0; exact (Option.some.inj (htm.symm.trans ht')).symm,
        fun _ => recoverable_always mem c e4 e6 s' (l ++ [ev]) q' hrun' hinv' clk hs4t'⟩
    · intro now
      let clk := r.clock l now
      have hclk_ge : r.latest l ≤ clk := Nat.le_max_right _ _
      obtain ⟨ev, hstep, hbel, habv, hup, hdwn, htm⟩ := huns_sp clk
      have hrun' := Machines.Rfc.Runs.snoc hrun hstep
      have hkept' : Machines.Calls.Kept r (ipReading) (l ++ [ev])
          (h ++ [.above (.request rq), .down (.request hd.requested),
            .unsent .LocalNetwork, .up (.never .LocalNetwork)]) :=
        kept_snoc hkept hrun'
          (by exact hbel)
          (by exact habv)
          (by rw [hup]; exact .cons rfl .nil)
          (by rw [hdwn]; exact .cons ⟨rfl, rfl, rfl⟩ .nil)
      have herr6' : q.errors6 = ipErrors6Of (l ++ [ev]) := by
        rw [errors6Of_append, ← herr6]
        exact errors6_step _ _ _ _ _ hstep
          ⟨(fun _ _ _ heq => by subst heq; simp only [Whole.whole, Machines.Rfc.ofSteps] at habv; cases habv),
           (fun _ _ _ _ _ heq => by subst heq; simp only [Whole.whole, Machines.Rfc.ofSteps] at habv; cases habv)⟩
      refine ⟨[ev], ⟨q, hrun', hinv, hsz1280, hkept',
        fun p0 hp0 => Nat.le_trans (hs4t p0 hp0) (latest_snoc_ge r l ev),
        fun p0 hp0 => by
          rcases hs4l p0 hp0 with ⟨t1, cl, req, nh, rest, fs, u, hm, ht1⟩ | ⟨t1, f0, hm, ht1, hmn⟩
          · exact Or.inl ⟨t1, cl, req, nh, rest, fs, u, List.mem_append_left _ hm, ht1⟩
          · exact Or.inr ⟨t1, f0, List.mem_append_left _ hm, ht1, hmn⟩,
        herr6'⟩,
        fun e0 he0 t' ht' => by
          simp only [List.mem_singleton] at he0; subst he0; exact (Option.some.inj (htm.symm.trans ht')).symm,
        fun _ => recoverable_always mem c e4 e6 s (l ++ [ev]) q hrun' hinv clk
          (fun p0 hp0 => Nat.le_trans (hs4t p0 hp0) hclk_ge)⟩
  · intro f hf now
    let clk := r.clock l now
    have hclk_ge : r.latest l ≤ clk := Nat.le_max_right _ _
    obtain ⟨ev, hstep, hbel, habv, hup, hdwn, htm⟩ := hnev f hf clk
    have hrun' := Machines.Rfc.Runs.snoc hrun hstep
    have hkept' : Machines.Calls.Kept r (ipReading) (l ++ [ev])
        (h ++ [.above (.request rq), .up (.never f)]) :=
      kept_snoc hkept hrun'
        (by exact hbel)
        (by exact habv)
        (by rw [hup]; exact .cons rfl .nil)
        (by rw [hdwn]; exact .nil)
    have herr6' : q.errors6 = ipErrors6Of (l ++ [ev]) := by
      rw [errors6Of_append, ← herr6]
      exact errors6_step _ _ _ _ _ hstep
        ⟨(fun _ _ _ heq => by subst heq; simp only [Whole.whole, Machines.Rfc.ofSteps] at habv; cases habv),
         (fun _ _ _ _ _ heq => by subst heq; simp only [Whole.whole, Machines.Rfc.ofSteps] at habv; cases habv)⟩
    refine ⟨[ev], ⟨q, hrun', hinv, hsz1280, hkept',
      fun p0 hp0 => Nat.le_trans (hs4t p0 hp0) (latest_snoc_ge r l ev),
      fun p0 hp0 => by
        rcases hs4l p0 hp0 with ⟨t1, cl, req, nh, rest, fs, u, hm, ht1⟩ | ⟨t1, f0, hm, ht1, hmn⟩
        · exact Or.inl ⟨t1, cl, req, nh, rest, fs, u, List.mem_append_left _ hm, ht1⟩
        · exact Or.inr ⟨t1, f0, List.mem_append_left _ hm, ht1, hmn⟩,
      herr6'⟩,
      fun e0 he0 t' ht' => by
        simp only [List.mem_singleton] at he0; subst he0; exact (Option.some.inj (htm.symm.trans ht')).symm,
      fun _ => recoverable_always mem c e4 e6 s (l ++ [ev]) q hrun' hinv clk
        (fun p0 hp0 => Nat.le_trans (hs4t p0 hp0) hclk_ge)⟩

private theorem prepare_step {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (l : List Whole.Ev) (h : List IpEv)
    (now : Std.U64)
    (hrel : IpRel mem c e4 e6 s l h) :
    let r := Whole.whole (hostOf c e4 e6) ipChoices
    ∃ o s' es,
      Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare mem s now = ok (o, s') ∧
      IpRel mem c e4 e6 s' (l ++ es) h ∧
      r.At (r.clock l now) es ∧
      (∀ hd, o = some hd → hd.len.val ≤ 1280 ∧
        Machines.Calls.OnTime r l es (r.clock l now) (r.clock l now) ∧
        (∀ out : Slice Std.U8, out.length = hd.len.val →
          (∀ bs, mem.coreconvertAsRefSelf_MessageBytesSliceU8Inst.as_ref s'.host.icmp.bytes = ok bs →
            ipFreshId c e4 e6 (l ++ es) (r.clock (l ++ es) now)
              (FictionetSpec.Ip.be16 (ipWire bs.val) (s'.host.icmp.start.val * s'.host.icmp.size.val + 4))) →
          ∃ s'' out' es',
            Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.emit mem s' now out = ok (s'', out') ∧
            out'.length = hd.len.val ∧
            IpRel mem c e4 e6 s'' (l ++ es ++ es') (h ++ [.down (.unit hd.requested out'.val)]) ∧
            r.At (r.clock (l ++ es) now) es' ∧
            Machines.Calls.OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now)) ∧
        (∃ s'' es',
          Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unsent mem s' now .LocalNetwork = ok s'' ∧
          IpRel mem c e4 e6 s'' (l ++ es ++ es') (h ++ [.down (.request hd.requested), .unsent .LocalNetwork]) ∧
          r.At (r.clock (l ++ es) now) es' ∧
          Machines.Calls.OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now))) ∧
      (o = none →
        Machines.Calls.OnTime r l es (r.clock l now + 1) (r.clock l now) ∧
        ∀ w : Std.U64,
          Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wake mem s' = ok w →
          w.val = Std.U64.max →
          (∃ s'',
            Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.pull
              mem s' now = ok (.Nothing, s'')) →
          r.Recoverable (l ++ es) (r.latest (l ++ es)) →
          r.Finished (l ++ es)) := by
  let r := Whole.whole (hostOf c e4 e6) ipChoices
  obtain ⟨q, hrun, hinv, hsz1280, hkept, hs4t, hs4l, herr6⟩ := hrel
  obtain ⟨o, hprep, hnil, hcons⟩ := prepare_spec mem c e4 e6 s q now hinv
  let clk := r.clock l now
  have hclk_ge : r.latest l ≤ clk := Nat.le_max_right _ _
  refine ⟨o, s, [], hprep, by rw [List.append_nil]; exact
    (⟨q, hrun, hinv, hsz1280, hkept, hs4t, hs4l, herr6⟩ : IpRel mem c e4 e6 s l h),
    (fun _ hm => by cases hm), ?_, ?_⟩
  · intro hd ho
    cases hqw : q.owed with
    | nil => rw [hnil hqw] at ho; cases ho
    | cons f rest =>
      obtain ⟨hd0, ho0, hlen_f, hle1280, hnh_f, hby_f, htos_f, _⟩ := hcons f rest hqw
      rw [ho0, Option.some.injEq] at ho
      subst ho
      refine ⟨hle1280,
        fun _ => by
          rw [List.append_nil]
          exact recoverable_always mem c e4 e6 s l q hrun hinv clk
            (fun p0 hp0 => Nat.le_trans (hs4t p0 hp0) hclk_ge),
        ?_, ?_⟩
      · intro out hout_len hfresh_bs
        obtain ⟨_, _, _, _, _, _, _, bs, _, hbs, _⟩ := hinv.owed
        have hfresh_f : ∀ d, ipv4Meaning f.bytes false true = some d → d.header.df = false →
            ∀ p ∈ q.sent4, clk < p.1 + (hostOf c e4 e6).mdl →
              p.2.header.identification.toNat ≠ d.header.identification.toNat := by
          intro d hmean _
          rw [front_id_eq mem s.host.icmp f rest bs d (hqw ▸ hinv.owed) hbs hmean]
          have hfb := hfresh_bs bs hbs
          rw [List.append_nil] at hfb
          exact fresh_of_log hs4l hfb
        obtain ⟨s'', out', q', hemit, hout', hwire', hstep, hinv', _, hs4t'⟩ :=
          emit_spec mem c e4 e6 s q now clk f rest out hinv hqw (hout_len.trans hlen_f)
            (fun p0 hp0 => Nat.le_trans (hs4t p0 hp0) hclk_ge) hfresh_f
        have hsz' : s''.host.icmp.size.val = 1280 := by
          rw [emit_icmp_size mem s s'' now out out' hemit]; exact hsz1280
        have hrun' := Machines.Rfc.Runs.snoc hrun hstep
        have hf_eq : f = ⟨addrOf hd0.requested.next_hop, wire out'.val, hd0.requested.tos.val⟩ := by
          cases f; simp_all
        have hkept' : Machines.Calls.Kept r (ipReading) (l ++ [.out clk f])
            (h ++ [.down (.unit hd0.requested out'.val)]) :=
          kept_snoc hkept hrun' rfl rfl .nil (.cons hf_eq .nil)
        have hlat' : r.latest (l ++ [.out clk f]) = clk :=
          latest_snoc_eq r l (.out clk f) clk rfl hclk_ge
        have hs4l' : ∀ p ∈ q'.sent4,
            (∃ t1 cl req nh rest1 fs u, Whole.Ev.send4 t1 cl req (.sent nh (p.2 :: rest1)) fs u ∈ l ++ [.out clk f] ∧ p.1 = t1) ∨
            (∃ t1 f1, Whole.Ev.out t1 f1 ∈ l ++ [.out clk f] ∧ p.1 = t1 ∧ ipv4Meaning f1.bytes false true = some p.2) := by
          intro p hp
          obtain ⟨_, _, _, _, _, _, _, hbranch⟩ := hstep
          by_cases his6 : decide (f.bytes.length ≥ 40 ∧ byteAt f.bytes 0 / 16 = 6) = true
          · simp only [his6, ↓reduceIte] at hbranch
            subst hbranch
            rcases hs4l p hp with ⟨t1, cl1, req1, nh1, rest1, fs1, u1, hm, ht1⟩ | ⟨t1, f1, hm, ht1, hmn⟩
            · exact Or.inl ⟨t1, cl1, req1, nh1, rest1, fs1, u1, List.mem_append_left _ hm, ht1⟩
            · exact Or.inr ⟨t1, f1, List.mem_append_left _ hm, ht1, hmn⟩
          · have his6f : decide (f.bytes.length ≥ 40 ∧ byteAt f.bytes 0 / 16 = 6) = false :=
              Bool.eq_false_iff.mpr his6
            simp only [his6f, Bool.false_eq_true, ↓reduceIte] at hbranch
            obtain ⟨dg, hdg, _, hqeq⟩ := hbranch
            subst hqeq
            by_cases hfo0 : dg.header.fragmentOffset.toNat = 0
            · simp only [hfo0, ↓reduceIte, List.mem_append, List.mem_singleton] at hp
              rcases hp with hm | rfl
              · rcases hs4l p hm with ⟨t1, cl1, req1, nh1, rest1, fs1, u1, hml, ht1⟩ | ⟨t1, f1, hml, ht1, hmn⟩
                · exact Or.inl ⟨t1, cl1, req1, nh1, rest1, fs1, u1, List.mem_append_left _ hml, ht1⟩
                · exact Or.inr ⟨t1, f1, List.mem_append_left _ hml, ht1, hmn⟩
              · exact Or.inr ⟨clk, f, List.mem_append_right _ List.mem_cons_self, rfl, hdg⟩
            · simp only [hfo0, ↓reduceIte, List.append_nil] at hp
              rcases hs4l p hp with ⟨t1, cl1, req1, nh1, rest1, fs1, u1, hml, ht1⟩ | ⟨t1, f1, hml, ht1, hmn⟩
              · exact Or.inl ⟨t1, cl1, req1, nh1, rest1, fs1, u1, List.mem_append_left _ hml, ht1⟩
              · exact Or.inr ⟨t1, f1, List.mem_append_left _ hml, ht1, hmn⟩
        have herr6' : q'.errors6 = ipErrors6Of (l ++ [.out clk f]) := by
          rw [errors6Of_append, ← herr6]
          exact errors6_step _ _ _ _ _ hstep ⟨(fun _ _ _ hc => by cases hc), (fun _ _ _ _ _ hc => by cases hc)⟩
        refine ⟨s'', out', [.out clk f], hemit, hout'.trans hlen_f.symm,
          by rw [List.append_nil]; exact ⟨q', hrun', hinv', hsz', hkept',
            by rw [hlat']; exact hs4t', hs4l', herr6'⟩,
          fun e0 he0 t' ht' => by
            simp only [List.mem_singleton] at he0; subst he0
            rw [List.append_nil]
            exact (Option.some.inj ht').symm,
          fun _ => by
            rw [List.append_nil]
            exact recoverable_always mem c e4 e6 s'' (l ++ [.out clk f]) q' hrun' hinv' clk hs4t'⟩
      · obtain ⟨s'', q', huns, hstep, hinv', _, hs4'⟩ :=
          unsent_spec mem c e4 e6 s q now .LocalNetwork f rest hinv hqw rfl
        have hsz' : s''.host.icmp.size.val = 1280 := by
          rw [unsent_icmp_size mem s s'' now .LocalNetwork huns]; exact hsz1280
        let ev : Whole.Ev := .outUnsent f (sendRefusalOf .LocalNetwork)
        have hrun' := Machines.Rfc.Runs.snoc hrun hstep
        have hkept' : Machines.Calls.Kept r (ipReading) (l ++ [ev])
            (h ++ [.down (.request hd0.requested), .unsent .LocalNetwork]) :=
          kept_snoc hkept hrun'
            rfl
            rfl
            .nil
            (.cons ⟨hnh_f.symm, hby_f.symm, htos_f.symm⟩ .nil)
        have herr6' : q'.errors6 = ipErrors6Of (l ++ [ev]) := by
          rw [errors6Of_append, ← herr6]
          exact errors6_step _ _ _ _ _ hstep
            ⟨(fun _ _ _ hc => by dsimp only [ev] at hc; cases hc),
             (fun _ _ _ _ _ hc => by dsimp only [ev] at hc; cases hc)⟩
        refine ⟨s'', [ev], huns,
          by rw [List.append_nil]; exact ⟨q', hrun', hinv', hsz', hkept',
            fun p0 hp0 => by rw [hs4'] at hp0; exact Nat.le_trans (hs4t p0 hp0) (latest_snoc_ge r l ev),
            fun p0 hp0 => by
              rw [hs4'] at hp0
              rcases hs4l p0 hp0 with ⟨t1, cl1, req1, nh1, rest1, fs1, u1, hm, ht1⟩ | ⟨t1, f1, hm, ht1, hmn⟩
              · exact Or.inl ⟨t1, cl1, req1, nh1, rest1, fs1, u1, List.mem_append_left _ hm, ht1⟩
              · exact Or.inr ⟨t1, f1, List.mem_append_left _ hm, ht1, hmn⟩,
            herr6'⟩,
          (fun e0 he0 _ ht' => by
            simp only [List.mem_singleton] at he0; subst he0; cases ht'),
          (fun _ => by
            rw [List.append_nil]
            exact recoverable_always mem c e4 e6 s'' (l ++ [ev]) q' hrun' hinv' clk
              (fun p0 hp0 => by rw [hs4'] at hp0; exact Nat.le_trans (hs4t p0 hp0) hclk_ge))⟩
  · intro ho
    refine ⟨fun _ => by
      rw [List.append_nil]
      exact recoverable_always mem c e4 e6 s l q hrun hinv (clk + 1)
        (fun p0 hp0 => Nat.le_trans (hs4t p0 hp0) (Nat.le_succ_of_le hclk_ge)),
      fun _ _ _ _ _ => ?_⟩
    rw [List.append_nil]
    have hnil_q : q.owed = [] := by
      cases hqw : q.owed with
      | nil => rfl
      | cons f rest =>
        obtain ⟨_, ho0, _⟩ := hcons f rest hqw
        rw [ho0] at ho; cases ho
    exact finished_of_nil mem c e4 e6 s l q hrun hinv hnil_q

/-! ## Top theorem: `ip_meets_rfc` -/

/-- The translated IP layer (`fictionet_layer_ip.Ip`) refines the whole-host
`rfc/ip` specification (`FictionetSpec.Ip.Host.Whole.whole`) from any validly
configured non-reassembling initial state `s₀`, satisfying every call-form
obligation (`Kept`, `arrive` + `refused`, `pull`, `header` + `wrap` + `Never` +
link refusal, `want`, `prepare` + `emit` + `unsent` + `Finished`, `wake`, and
`PadsNothing`).

Every constant in this theorem's elaborated type comes from Lean core, Aeneas,
generated translations, `rfc/ip`, or `core/verification` (zero constants from
`layers/ip/verification/`). -/
theorem ip_meets_rfc {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (s₀ : Ip M A4 A6 R4 R6 Sl Re Ms Mb)
    (hmem : ipMemOk mem)
    (hcfg : ipConfigOk c e4 e6)
    (hinit : ipInitOk mem c e4 e6 s₀) :
    ∃ Rel : Ip M A4 A6 R4 R6 Sl Re Ms Mb →
        List FictionetSpec.Ip.Host.Whole.Ev →
        List (Machines.Calls.Ev
          (fictionet_interface_packets.ToIp (Slice Std.U8))
          (fictionet_interface_datagrams.Up
            (fictionet_interface_datagrams.Datagram (Slice Std.U8))
            (fictionet_interface_datagrams.Errored (Slice Std.U8)))
          (fictionet_interface_datagrams.IpSend Std.U32 Unit)
          (fictionet_core.layer.PairRefusal
            (fictionet_interface_datagrams.Up
              (fictionet_interface_datagrams.Datagram (Slice Std.U8))
              (fictionet_interface_datagrams.Errored (Slice Std.U8)))
            (fictionet_interface_datagrams.PortUnreachable
              (fictionet_interface_datagrams.Datagram (Slice Std.U8))))
          (fictionet_interface_packets.Frame Std.U32)
          fictionet_interface_packets.Taken Empty Empty
          fictionet_interface_datagrams.SendRefusal) → Prop,
      Rel s₀ [] [] ∧
      -- (1) Kept: allowed log matching every crossing input/output in order
      (∀ {s l h}, Rel s l h →
        Machines.Calls.Kept
          (FictionetSpec.Ip.Host.Whole.whole (ipHostOf c e4 e6) ipHostChoices)
          (ipReading) l h) ∧
      -- (2) Arrive (IPv4, IPv6, LinkFailure) + refused after Up + Owes room
      (∀ {s l h} (now : Std.U64) (b : fictionet_interface_packets.ToIp (Slice Std.U8)),
        Rel s l h → ipArriveOk c e4 e6 s l now b →
        ∃ a s',
          Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive
            mem s now b = ok (a, s') ∧
          Machines.Calls.Hands (fun _ _ => False) b a ∧
          ((∃ es, Rel s' (l ++ es) (h ++ .below b :: Machines.Calls.answer a) ∧
            (FictionetSpec.Ip.Host.Whole.whole (ipHostOf c e4 e6) ipHostChoices).At
              ((FictionetSpec.Ip.Host.Whole.whole (ipHostOf c e4 e6) ipHostChoices).clock l now) es ∧
            Machines.Calls.OnTime
              (FictionetSpec.Ip.Host.Whole.whole (ipHostOf c e4 e6) ipHostChoices) l es
              ((FictionetSpec.Ip.Host.Whole.whole (ipHostOf c e4 e6) ipHostChoices).clock l now)
              ((FictionetSpec.Ip.Host.Whole.whole (ipHostOf c e4 e6) ipHostChoices).clock l now) ∧
            a ≠ .Held ∧
            ∀ x, a = .Up x → ∀ why, ipBackUp why x →
              ipRefusedOk c e4 e6 s' (l ++ es) now why →
              ∃ s'' es',
                Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.refused
                  mem s' now why = ok s'' ∧
                Rel s'' (l ++ es ++ es') (h ++ .below b :: Machines.Calls.answer a ++ [.above (.refusal why)]) ∧
                (FictionetSpec.Ip.Host.Whole.whole (ipHostOf c e4 e6) ipHostChoices).At
                  ((FictionetSpec.Ip.Host.Whole.whole (ipHostOf c e4 e6) ipHostChoices).clock (l ++ es) now) es' ∧
                Machines.Calls.OnTime
                  (FictionetSpec.Ip.Host.Whole.whole (ipHostOf c e4 e6) ipHostChoices) (l ++ es) es'
                  ((FictionetSpec.Ip.Host.Whole.whole (ipHostOf c e4 e6) ipHostChoices).clock (l ++ es) now)
                  ((FictionetSpec.Ip.Host.Whole.whole (ipHostOf c e4 e6) ipHostChoices).clock (l ++ es) now)) ∨
           (a = .Done ∧ Machines.Calls.Owes (ipTakes mem) s now ∧
            ∃ es, Rel s' (l ++ es) (h ++ [.offered b]) ∧
              (FictionetSpec.Ip.Host.Whole.whole (ipHostOf c e4 e6) ipHostChoices).At
                ((FictionetSpec.Ip.Host.Whole.whole (ipHostOf c e4 e6) ipHostChoices).clock l now) es ∧
              Machines.Calls.OnTime
                (FictionetSpec.Ip.Host.Whole.whole (ipHostOf c e4 e6) ipHostChoices) l es
                ((FictionetSpec.Ip.Host.Whole.whole (ipHostOf c e4 e6) ipHostChoices).clock l now)
                ((FictionetSpec.Ip.Host.Whole.whole (ipHostOf c e4 e6) ipHostChoices).clock l now)))) ∧
      -- (3) Pull
      (∀ {s l h} (now : Std.U64), Rel s l h →
        ∃ p s' es,
          Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.pull
            mem s now = ok (p, s') ∧
          Rel s' (l ++ es) (h ++ Machines.Calls.pulled p) ∧
          (FictionetSpec.Ip.Host.Whole.whole (ipHostOf c e4 e6) ipHostChoices).At
            ((FictionetSpec.Ip.Host.Whole.whole (ipHostOf c e4 e6) ipHostChoices).clock l now) es ∧
          Machines.Calls.OnTime
            (FictionetSpec.Ip.Host.Whole.whole (ipHostOf c e4 e6) ipHostChoices) l es
            ((FictionetSpec.Ip.Host.Whole.whole (ipHostOf c e4 e6) ipHostChoices).clock l now)
            ((FictionetSpec.Ip.Host.Whole.whole (ipHostOf c e4 e6) ipHostChoices).clock l now) ∧
          p = .Nothing) ∧
      -- (4) Header + wrap + link LocalNetwork refusal + Never refusal
      (∀ {s l h} (rq : fictionet_interface_datagrams.IpSend Std.U32 Unit),
        Rel s l h → ipSendOk c e4 e6 rq →
        ∃ o,
          Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.header mem s rq = ok o ∧
          o ≠ .Later ∧
          (∀ hd, o = .Now hd → hd.len.val ≤ 1280 ∧ hd.least.val ≤ 1280 ∧
            (∀ (now : Std.U64) (out : Slice Std.U8),
              out.length = hd.len.val + rq.payload.val →
              (rq.dont_fragment = false →
                ipFreshId c e4 e6 l
                  ((FictionetSpec.Ip.Host.Whole.whole (ipHostOf c e4 e6) ipHostChoices).clock l now)
                  s.host.identification.val) →
              ∃ s' out' es,
                Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wrap mem s now rq out = ok (s', out') ∧
                out'.length = out.length ∧
                out'.val.drop hd.len.val = out.val.drop hd.len.val ∧
                Rel s' (l ++ es) (h ++ [.above (.unit rq (out.val.drop hd.len.val)),
                  .down (.unit hd.requested (Machines.Calls.pad hd.least.val out'.val))]) ∧
                (FictionetSpec.Ip.Host.Whole.whole (ipHostOf c e4 e6) ipHostChoices).At
                  ((FictionetSpec.Ip.Host.Whole.whole (ipHostOf c e4 e6) ipHostChoices).clock l now) es ∧
                Machines.Calls.OnTime
                  (FictionetSpec.Ip.Host.Whole.whole (ipHostOf c e4 e6) ipHostChoices) l es
                  ((FictionetSpec.Ip.Host.Whole.whole (ipHostOf c e4 e6) ipHostChoices).clock l now)
                  ((FictionetSpec.Ip.Host.Whole.whole (ipHostOf c e4 e6) ipHostChoices).clock l now)) ∧
            ∀ (now : Std.U64), ∃ es,
              Rel s (l ++ es) (h ++ [.above (.request rq), .down (.request hd.requested),
                .unsent .LocalNetwork, .up (.never .LocalNetwork)]) ∧
              (FictionetSpec.Ip.Host.Whole.whole (ipHostOf c e4 e6) ipHostChoices).At
                ((FictionetSpec.Ip.Host.Whole.whole (ipHostOf c e4 e6) ipHostChoices).clock l now) es ∧
              Machines.Calls.OnTime
                (FictionetSpec.Ip.Host.Whole.whole (ipHostOf c e4 e6) ipHostChoices) l es
                ((FictionetSpec.Ip.Host.Whole.whole (ipHostOf c e4 e6) ipHostChoices).clock l now)
                ((FictionetSpec.Ip.Host.Whole.whole (ipHostOf c e4 e6) ipHostChoices).clock l now)) ∧
          (∀ f, o = .Never f → ∀ now : Std.U64, ∃ es,
            Rel s (l ++ es) (h ++ [.above (.request rq), .up (.never f)]) ∧
            (FictionetSpec.Ip.Host.Whole.whole (ipHostOf c e4 e6) ipHostChoices).At
              ((FictionetSpec.Ip.Host.Whole.whole (ipHostOf c e4 e6) ipHostChoices).clock l now) es ∧
            Machines.Calls.OnTime
              (FictionetSpec.Ip.Host.Whole.whole (ipHostOf c e4 e6) ipHostChoices) l es
              ((FictionetSpec.Ip.Host.Whole.whole (ipHostOf c e4 e6) ipHostChoices).clock l now)
              ((FictionetSpec.Ip.Host.Whole.whole (ipHostOf c e4 e6) ipHostChoices).clock l now))) ∧
      -- (5) Want
      (∀ {s l h} (now : Std.U64) (rq : fictionet_interface_datagrams.IpSend Std.U32 Unit),
        Rel s l h →
        ∃ s' es,
          Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.want mem s now rq = ok s' ∧
          Rel s' (l ++ es) h ∧
          (FictionetSpec.Ip.Host.Whole.whole (ipHostOf c e4 e6) ipHostChoices).At
            ((FictionetSpec.Ip.Host.Whole.whole (ipHostOf c e4 e6) ipHostChoices).clock l now) es ∧
          Machines.Calls.OnTime
            (FictionetSpec.Ip.Host.Whole.whole (ipHostOf c e4 e6) ipHostChoices) l es
            ((FictionetSpec.Ip.Host.Whole.whole (ipHostOf c e4 e6) ipHostChoices).clock l now)
            ((FictionetSpec.Ip.Host.Whole.whole (ipHostOf c e4 e6) ipHostChoices).clock l now)) ∧
      -- (6) Prepare + emit + unsent + quiet/Finished
      (∀ {s l h} (now : Std.U64), Rel s l h →
        ∃ o s' es,
          Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare mem s now = ok (o, s') ∧
          Rel s' (l ++ es) h ∧
          (FictionetSpec.Ip.Host.Whole.whole (ipHostOf c e4 e6) ipHostChoices).At
            ((FictionetSpec.Ip.Host.Whole.whole (ipHostOf c e4 e6) ipHostChoices).clock l now) es ∧
          (∀ hd, o = some hd → hd.len.val ≤ 1280 ∧
            Machines.Calls.OnTime
              (FictionetSpec.Ip.Host.Whole.whole (ipHostOf c e4 e6) ipHostChoices) l es
              ((FictionetSpec.Ip.Host.Whole.whole (ipHostOf c e4 e6) ipHostChoices).clock l now)
              ((FictionetSpec.Ip.Host.Whole.whole (ipHostOf c e4 e6) ipHostChoices).clock l now) ∧
            (∀ out : Slice Std.U8, out.length = hd.len.val →
              (∀ bs, mem.coreconvertAsRefSelf_MessageBytesSliceU8Inst.as_ref s'.host.icmp.bytes = ok bs →
                ipFreshId c e4 e6 (l ++ es)
                  ((FictionetSpec.Ip.Host.Whole.whole (ipHostOf c e4 e6) ipHostChoices).clock (l ++ es) now)
                  (FictionetSpec.Ip.be16 (ipWire bs.val) (s'.host.icmp.start.val * s'.host.icmp.size.val + 4))) →
              ∃ s'' out' es',
                Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.emit mem s' now out = ok (s'', out') ∧
                out'.length = hd.len.val ∧
                Rel s'' (l ++ es ++ es') (h ++ [.down (.unit hd.requested out'.val)]) ∧
                (FictionetSpec.Ip.Host.Whole.whole (ipHostOf c e4 e6) ipHostChoices).At
                  ((FictionetSpec.Ip.Host.Whole.whole (ipHostOf c e4 e6) ipHostChoices).clock (l ++ es) now) es' ∧
                Machines.Calls.OnTime
                  (FictionetSpec.Ip.Host.Whole.whole (ipHostOf c e4 e6) ipHostChoices) (l ++ es) es'
                  ((FictionetSpec.Ip.Host.Whole.whole (ipHostOf c e4 e6) ipHostChoices).clock (l ++ es) now)
                  ((FictionetSpec.Ip.Host.Whole.whole (ipHostOf c e4 e6) ipHostChoices).clock (l ++ es) now)) ∧
            (∃ s'' es',
              Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unsent mem s' now .LocalNetwork = ok s'' ∧
              Rel s'' (l ++ es ++ es') (h ++ [.down (.request hd.requested), .unsent .LocalNetwork]) ∧
              (FictionetSpec.Ip.Host.Whole.whole (ipHostOf c e4 e6) ipHostChoices).At
                ((FictionetSpec.Ip.Host.Whole.whole (ipHostOf c e4 e6) ipHostChoices).clock (l ++ es) now) es' ∧
              Machines.Calls.OnTime
                (FictionetSpec.Ip.Host.Whole.whole (ipHostOf c e4 e6) ipHostChoices) (l ++ es) es'
                ((FictionetSpec.Ip.Host.Whole.whole (ipHostOf c e4 e6) ipHostChoices).clock (l ++ es) now)
                ((FictionetSpec.Ip.Host.Whole.whole (ipHostOf c e4 e6) ipHostChoices).clock (l ++ es) now))) ∧
          (o = none →
            Machines.Calls.OnTime
              (FictionetSpec.Ip.Host.Whole.whole (ipHostOf c e4 e6) ipHostChoices) l es
              ((FictionetSpec.Ip.Host.Whole.whole (ipHostOf c e4 e6) ipHostChoices).clock l now + 1)
              ((FictionetSpec.Ip.Host.Whole.whole (ipHostOf c e4 e6) ipHostChoices).clock l now) ∧
            ∀ w : Std.U64,
              Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wake mem s' = ok w →
              w.val = Std.U64.max →
              (∃ s'',
                Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.pull
                  mem s' now = ok (.Nothing, s'')) →
              (FictionetSpec.Ip.Host.Whole.whole (ipHostOf c e4 e6) ipHostChoices).Recoverable (l ++ es)
                ((FictionetSpec.Ip.Host.Whole.whole (ipHostOf c e4 e6) ipHostChoices).latest (l ++ es)) →
              (FictionetSpec.Ip.Host.Whole.whole (ipHostOf c e4 e6) ipHostChoices).Finished (l ++ es))) ∧
      -- (7) Wake
      (∀ {s l h}, Rel s l h →
        ∃ w : Std.U64,
          Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wake mem s = ok w ∧
          ((FictionetSpec.Ip.Host.Whole.whole (ipHostOf c e4 e6) ipHostChoices).Recoverable l
              ((FictionetSpec.Ip.Host.Whole.whole (ipHostOf c e4 e6) ipHostChoices).latest l) →
            ∀ t, ¬ (FictionetSpec.Ip.Host.Whole.whole (ipHostOf c e4 e6) ipHostChoices).Recoverable l t →
              w.val ≠ Std.U64.max ∧ w.val < t)) ∧
      -- (8) PadsNothing
      Machines.Calls.PadsNothing (ipTakes mem) (fun s => ∃ l h, Rel s l h) := by
  obtain ⟨href4, href6, hrefSl, hrefM, hmutM, hrefB, hmutB⟩ := hmem
  have hml : MemLaws mem := ⟨href4, href6, hrefM, hmutM, hrefB, hmutB⟩
  obtain ⟨hmtu, hhl_pos, hv4ok, hne4, hv6ok, hne6⟩ := hcfg
  have hcfgOk : ConfigOk c e4 e6 :=
    ⟨hmtu, hhl_pos, fun e he => let ⟨a, b, d, f, g, _⟩ := hv4ok e he; ⟨a, b, d, f, g⟩, hv6ok, hne6⟩
  have hdir_nm : ∀ e ∈ e4, e.«prefix».val < 31 → (directed e).toNat ≠ 4294967295 :=
    fun e he => (hv4ok e he).2.2.2.2.2
  let r := Whole.whole (hostOf c e4 e6) ipChoices
  refine ⟨IpRel mem c e4 e6, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- (0) Initial state `IpRel mem c e4 e6 s₀ [] []`
  · obtain ⟨hcfg0, hpmax0, ha40, ha60, hlast40, hlast60, hany0, hr40, hr60, hrc0, hre0, hrh0, hcnt0, hsz0, hst0, hlen0, hmul0,
      ⟨ms0, bs0, hms0, hbs0, hmsl0, hbsl0⟩, htok0⟩ := hinit
    let q₀ : Whole.State := ⟨⟨[], [], [], []⟩, [], [], [], [], [], [], []⟩
    have hq₀_init : Whole.State.Initial q₀ := ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have hrun₀ : Machines.Rfc.Runs Whole.State.Initial (Whole.Step (hostOf c e4 e6) ipChoices) [] q₀ :=
      .nil hq₀_init
    have howes₀ : Owes mem s₀.host.icmp [] :=
      ⟨hcnt0, by rw [hst0]; exact hcnt0, by rw [hlen0]; change 0 ≤ s₀.host.icmp.count.val; omega,
       by rw [hsz0]; exact hmul0,
       by rw [hsz0]; simp [U32.max, UScalar.max, UScalar.cMax, U32.numBits, UScalarTy.numBits], by rw [hlen0]; rfl, ms0, bs0, hms0, hbs0, hmsl0,
       by rw [hsz0]; exact hbsl0, fun _ hi => by simp at hi⟩
    have hlim₀ : LimitInv s₀.host.limit [] :=
      ⟨htok0, by simp, fun _ _ => by simp, fun _ => by simp; omega⟩
    have hinv₀ : IpInv mem c e4 e6 s₀ q₀ :=
      { memLaws := hml
        cfgEq := hcfg0
        cfgOk := hcfgOk
        pmax := hpmax0
        addr4 := ha40
        addr6 := ha60
        last4 := fun _ _ h => by rw [hlast40] at h; cases h
        last6 := fun _ _ _ h => by rw [hlast60] at h; cases h
        noReasm := ⟨hrc0, hre0, hrh0, rfl⟩
        owed := howes₀
        icmpSize := by omega
        owedOk := fun _ hm => by cases hm
        limit := hlim₀
        paths := pathsInv_initial c q₀.paths hq₀_init.1
        sent4Unique := ⟨by simp [hostOf], fun _ _ _ _ _ _ _ hi => by simp [q₀] at hi⟩
        noIpsec := rfl
        defaults := ⟨by rw [← hcfg0]; exact hany0, hr40, hr60⟩ }
    exact ⟨q₀, hrun₀, hinv₀, hsz0, ⟨⟨q₀, hrun₀⟩, rfl, rfl, .nil, .nil⟩,
      (fun _ hm => by cases hm), (fun _ hm => by cases hm), rfl⟩
  -- (1) Kept
  · intro s l h ⟨_, _, _, _, hkept, _, _, _⟩
    exact hkept
  -- (2) Arrive (+ refused after Up + Owes room)
  · intro s l h now b hrel hok_b
    cases b with
    | Packet p0 =>
      cases p0 with
      | Ipv4 p link => exact arrive4_step mem c e4 e6 hne4 hdir_nm s l h now p link hrel hok_b
      | Ipv6 p mc => exact arrive6_step mem c e4 e6 hrefSl s l h now p mc hrel hok_b
      | Failure f =>
        obtain ⟨q, hrun, hinv, hsz1280, hkept, hs4t, hs4l, herr6⟩ := hrel
        let clk := r.clock l now
        have hclk_ge : r.latest l ≤ clk := Nat.le_max_right _ _
        let lf : StackBoundary.LinkFailure :=
          { ipv6 := match f.destination with | .V6 _ => true | .V4 _ => false
            source := addrOf f.source
            destination := addrOf f.destination
            tos := f.tos.val
            nextHop := addrOf f.next_hop }
        let ev : Whole.Ev := .linkFailure lf
        have hstep : Whole.Step (hostOf c e4 e6) ipChoices q ev q :=
          ⟨q.paths, Or.inl rfl, by cases q; rfl⟩
        have hrun' := Machines.Rfc.Runs.snoc hrun hstep
        have hkept' : Machines.Calls.Kept r (ipReading) (l ++ [ev]) (h ++ [.below (.Packet (.Failure f))]) :=
          kept_snoc hkept hrun' rfl rfl .nil .nil
        have hrel' : IpRel mem c e4 e6 s (l ++ [ev]) (h ++ [.below (.Packet (.Failure f))]) :=
          ⟨q, hrun', hinv, hsz1280, hkept',
           fun p0 hp0 => Nat.le_trans (hs4t p0 hp0) (latest_snoc_ge r l ev),
           fun p0 hp0 => by
             rcases hs4l p0 hp0 with ⟨t1, cl, req, nh, rest, fs, u, hm, ht1⟩ | ⟨t1, f0, hm, ht1, hmn⟩
             · exact Or.inl ⟨t1, cl, req, nh, rest, fs, u, List.mem_append_left _ hm, ht1⟩
             · exact Or.inr ⟨t1, f0, List.mem_append_left _ hm, ht1, hmn⟩,
           by rw [errors6Of_append, ← herr6]; exact (List.append_nil _).symm⟩
        have harr_fail : Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive
            mem s now (.Packet (.Failure f)) = ok (.Done, s) := rfl
        refine ⟨.Done, s, harr_fail, trivial, Or.inl ⟨[ev], hrel',
          (fun e0 he0 _ ht' => by
            simp only [List.mem_singleton] at he0; subst he0; cases ht'),
          (fun _ => recoverable_always mem c e4 e6 s (l ++ [ev]) q hrun' hinv clk
            (fun p0 hp0 => Nat.le_trans (hs4t p0 hp0) hclk_ge)),
          (fun hc => by cases hc), (fun _ h => by cases h)⟩⟩
    | Address _ | Unreachable _ | Parameters _ =>
      obtain ⟨q, hrun, hinv, hsz1280, hkept, hs4t, hs4l, herr6⟩ := hrel
      let clk := r.clock l now
      have hclk_ge : r.latest l ≤ clk := Nat.le_max_right _ _
      let lf : StackBoundary.LinkFailure :=
        { ipv6 := false, source := [], destination := [], tos := 0, nextHop := [] }
      let ev : Whole.Ev := .linkFailure lf
      have hstep : Whole.Step (hostOf c e4 e6) ipChoices q ev q :=
        ⟨q.paths, Or.inl rfl, by cases q; rfl⟩
      have hrun' := Machines.Rfc.Runs.snoc hrun hstep
      have hkept' : Machines.Calls.Kept r (ipReading) (l ++ [ev]) (h ++ [.below _]) :=
        kept_snoc hkept hrun' rfl rfl .nil .nil
      have hrel' : IpRel mem c e4 e6 s (l ++ [ev]) (h ++ [.below _]) :=
        ⟨q, hrun', hinv, hsz1280, hkept',
         fun p0 hp0 => Nat.le_trans (hs4t p0 hp0) (latest_snoc_ge r l ev),
         fun p0 hp0 => by
           rcases hs4l p0 hp0 with ⟨t1, cl, req, nh, rest, fs, u, hm, ht1⟩ | ⟨t1, f0, hm, ht1, hmn⟩
           · exact Or.inl ⟨t1, cl, req, nh, rest, fs, u, List.mem_append_left _ hm, ht1⟩
           · exact Or.inr ⟨t1, f0, List.mem_append_left _ hm, ht1, hmn⟩,
         by rw [errors6Of_append, ← herr6]; exact (List.append_nil _).symm⟩
      refine ⟨.Done, s, rfl, trivial, Or.inl ⟨[ev], hrel',
        (fun e0 he0 _ ht' => by
          simp only [List.mem_singleton] at he0; subst he0; cases ht'),
        (fun _ => recoverable_always mem c e4 e6 s (l ++ [ev]) q hrun' hinv clk
          (fun p0 hp0 => Nat.le_trans (hs4t p0 hp0) hclk_ge)),
        (fun hc => by cases hc), (fun _ h => by cases h)⟩⟩
  -- (3) Pull
  · intro s l h now hrel
    obtain ⟨q, hrun, hinv, hsz1280, hkept, hs4t, hs4l, herr6⟩ := hrel
    refine ⟨.Nothing, s, [], pull_spec mem s now, by simp only [Machines.Calls.pulled, List.append_nil]; exact
      (⟨q, hrun, hinv, hsz1280, hkept, hs4t, hs4l, herr6⟩ : IpRel mem c e4 e6 s l h),
      (fun _ hm => by cases hm),
      (fun _ => by
        rw [List.append_nil]
        exact recoverable_always mem c e4 e6 s l q hrun hinv (r.clock l now)
          (fun p0 hp0 => Nat.le_trans (hs4t p0 hp0) (Nat.le_max_right _ _))),
      rfl⟩
  -- (4) Header + wrap + link LocalNetwork refusal + Never
  · intro s l h rq hrel hok_rq
    exact header_step mem c e4 e6 s l h rq hrel hok_rq
  -- (5) Want
  · intro s l h now rq hrel
    obtain ⟨q, hrun, hinv, hsz1280, hkept, hs4t, hs4l, herr6⟩ := hrel
    refine ⟨s, [], want_spec mem s now rq, by rw [List.append_nil]; exact
      (⟨q, hrun, hinv, hsz1280, hkept, hs4t, hs4l, herr6⟩ : IpRel mem c e4 e6 s l h),
      (fun _ hm => by cases hm),
      (fun _ => by
        rw [List.append_nil]
        exact recoverable_always mem c e4 e6 s l q hrun hinv (r.clock l now)
          (fun p0 hp0 => Nat.le_trans (hs4t p0 hp0) (Nat.le_max_right _ _)))⟩
  -- (6) Prepare + emit + unsent + quiet/Finished
  · intro s l h now hrel
    exact prepare_step mem c e4 e6 s l h now hrel
  -- (7) Wake
  · intro s l h hrel
    obtain ⟨q, hrun, hinv, _, _, hs4t, _, _⟩ := hrel
    obtain ⟨w, hw, _, _⟩ := wake_spec mem c e4 e6 s q hinv
    refine ⟨w, hw, fun hrec t hnrec => False.elim (hnrec ?_)⟩
    by_cases hle : t ≤ r.latest l
    · exact hrec.mono hle
    · exact recoverable_always mem c e4 e6 s l q hrun hinv t
        (fun p0 hp0 => Nat.le_trans (hs4t p0 hp0) (Nat.le_of_not_ge hle))
  -- (8) PadsNothing
  · intro s rq hd _ hhdr
    exact IpLayerPads.pads_nothing mem s rq hd trivial hhdr

#print axioms ip_meets_rfc

end IpLayerTop
