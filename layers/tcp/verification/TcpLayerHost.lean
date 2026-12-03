import FictionetLayerTcp
import TcpLayerStepClock
import FictionetInterfaceDatagrams.Groups.DatagramSharedASliceU8_addresses
import TcpProtoSpec.Lookup
import TcpProtoSpec.Endpoint
import LayerRfc
import AddressOctets
import RfcFormTcpHost
import TcpLayerQueue
import TcpSegmentRfc

/-! # The host's arrival rules, against rfc/tcp and the call form

Three facts of the whole TCP layer (`Tcp`), each a piece of its top theorem
in the call form (`Calls.MeetsRfc`, `core/verification/LayerRfc.lean`):

* `syn_ignored_rfc`: the SYN a host drops before any row sees it is exactly
  the one `rfc/tcp`'s `discardsSyn` names (RFC 9293 section 3.9.2.3, MUST-57
  and MUST-63; `Lookup.Dispatch`'s `.ignored`), for the arrival IP's record
  is read as (`arrivalOf`).
* `untaken_while_owed`: while the host holds as many resets as it can, it
  takes no segment and leaves its state as it was, and it owes an output
  (`prepare` answers one): the call form's room rule (`MeetsRfc.arrive`'s
  second case, `Owes`).
* `pads_nothing`: TCP asks the layer below for no padding (`PadsNothing`),
  the fact the whole-stack joins take of each layer above the link. -/

open Aeneas Aeneas.Std Result
open TcpLayerArrive (bind_ok_inv)
open fictionet_layer_tcp

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option quotPrecheck false

namespace TcpLayerHost

theorem ok_of_spec {α : Type} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ v, m = ok v ∧ P v := by
  cases m <;> simp_all

/-! ## Reading IP's record -/

/-- The network of a connection a segment over `n` (the peer's address the
source, this host's the destination) is for, as `rfc/tcp` names it: this
host's address first (`Network.localAddress`). A notation, so the
statements name no definition of this package (the acceptance test's
check 2). -/
local notation "connNet " n:max => (match n with
  | fictionet_proto_tcp.segment.Network.V4 src dst =>
    TcpProtoSpec.Network.ipv4 (UScalar.bv dst) (UScalar.bv src)
  | fictionet_proto_tcp.segment.Network.V6 src dst =>
    TcpProtoSpec.Network.ipv6 (UScalar.bv dst) (UScalar.bv src) : TcpProtoSpec.Network)

private def transportLocalGroup (n : fictionet_proto_tcp.segment.Network) : Bool :=
  (connNet n).localGroup

local notation "sourceAddress " n:max => (match n with
  | fictionet_proto_tcp.segment.Network.V4 src _ => AddressesRoutes.Address.v4 src.bv
  | fictionet_proto_tcp.segment.Network.V6 src _ => AddressesRoutes.Address.v6 src.bv)

/-- What IP hands up with the segment `seg` in the datagram `d` over `n`, as
`rfc/tcp`'s `Arrival` (`StackBoundary.Arrival`) reads it: addressed to a
broadcast or multicast address when IP says the destination is a directed
broadcast, the frame was not sent to this host alone, or this host's
address is a group (`Network.localGroup`); its source valid when it is no
directed broadcast, no IPv6 anycast address and no group
(`Network.remoteGroup`). The TCP model reads the datagram record the same
way (`engines/tcp/model`, `dgArrival`). -/
local notation "arrivalOf " dg:max nn:max sg:max =>
  ({ segment := sg
     broadcastDestination := fictionet_interface_datagrams.Datagram.directed_broadcast dg ||
       (match fictionet_interface_datagrams.Datagram.link dg with
         | fictionet_interface_packets.LinkCast.Unicast => false
         | _ => true) || TcpProtoSpec.Network.localGroup (connNet nn)
     sourceValid := !fictionet_interface_datagrams.Datagram.source_directed_broadcast dg &&
       !fictionet_interface_datagrams.Datagram.source_anycast dg &&
       !TcpProtoSpec.Network.remoteGroup (connNet nn)
     sourceUnspecified := TcpProtoSpec.unspecifiedSource (sourceAddress nn) } : TcpProtoSpec.Arrival)

/-! ## Groups -/

theorem group_v4 (x : U32) :
    fictionet_core.endpoints.Address.is_group
        (fictionet_core.addresses.Address.V4 (core.num.U32.to_be_bytes x)) =
      ok (decide ((0xE0000000 ≤ x.val ∧ x.val < 0xF0000000) ∨ x.val = 0xFFFFFFFF)) := by
  unfold fictionet_core.endpoints.Address.is_group
  simp only [lift, bind_ok, AddressOctets.u32_from_to]
  obtain ⟨i, hi, hiv, -⟩ := ok_of_spec (UScalar.ShiftRight_IScalar_spec x 28#i32 (by decide) (by decide))
  rw [hi, bind_ok]
  have hv : i.val = x.val / 2 ^ 28 := by rw [hiv, Nat.shiftRight_eq_div_pow]; rfl
  have hx : x.val < 2 ^ 32 := by have := x.hBounds; simpa using this
  by_cases h14 : i = 14#u32
  · have e : i.val = 14 := by rw [h14]; rfl
    simp only [h14, ↓reduceIte, ok.injEq]
    symm; simp only [decide_eq_true_eq]; left; omega
  · have e : i.val ≠ 14 := fun e => h14 (UScalar.eq_of_val_eq (by simpa using e))
    simp only [h14, ↓reduceIte, ok.injEq]
    rw [Bool.eq_iff_iff]
    simp only [decide_eq_true_eq]
    constructor
    · intro hm; right; rw [hm]; rfl
    · rintro (⟨a, b⟩ | hm)
      · omega
      · exact UScalar.eq_of_val_eq (by rw [hm]; rfl)

theorem group_v6 (x : U128) :
    fictionet_core.endpoints.Address.is_group
        (fictionet_core.addresses.Address.V6 (core.num.U128.to_be_bytes x)) =
      ok (decide (x.val / 2 ^ 120 = 0xFF)) := by
  unfold fictionet_core.endpoints.Address.is_group
  simp only [lift, bind_ok, AddressOctets.u128_from_to]
  obtain ⟨i, hi, hiv, -⟩ :=
    ok_of_spec (UScalar.ShiftRight_IScalar_spec x 120#i32 (by decide) (by decide))
  rw [hi, bind_ok]
  have hv : i.val = x.val / 2 ^ 120 := by rw [hiv, Nat.shiftRight_eq_div_pow]; rfl
  simp only [ok.injEq]
  rw [Bool.eq_iff_iff]
  simp only [decide_eq_true_eq]
  constructor
  · intro e; rw [← hv, e]; rfl
  · intro e; exact UScalar.eq_of_val_eq (by rw [hv, e]; rfl)

/-- `addresses_of` builds the two addresses of the network. -/
theorem addresses_of_v4 (s d : U32) :
    addresses_of (.V4 s d) = ok (.V4 (core.num.U32.to_be_bytes s), .V4 (core.num.U32.to_be_bytes d)) := by
  simp [addresses_of, fictionet_core.addresses.Address.v4, lift]

theorem addresses_of_v6 (s d : U128) :
    addresses_of (.V6 s d) =
      ok (.V6 (core.num.U128.to_be_bytes s), .V6 (core.num.U128.to_be_bytes d)) := by
  simp [addresses_of, fictionet_core.addresses.Address.v6, lift]

theorem unspecified_source_eq (n : fictionet_proto_tcp.segment.Network) :
    syn_source_unspecified n = ok (TcpProtoSpec.unspecifiedSource (sourceAddress n)) := by
  cases n with
  | V4 src dst =>
    change (do
      let i ← src >>> 24#i32
      ok (decide (i = 0#u32))) =
      ok (TcpProtoSpec.unspecifiedSource (.v4 src.bv))
    obtain ⟨shifted, run, val, -⟩ :=
      ok_of_spec (UScalar.ShiftRight_IScalar_spec src 24#i32 (by decide) (by decide))
    rw [run, bind_ok]
    simp only [TcpProtoSpec.unspecifiedSource, AddressesRoutes.thisNetwork4, ok.injEq]
    rw [Bool.eq_iff_iff]
    simp only [beq_iff_eq, decide_eq_true_eq]
    have shiftedVal : shifted.val = src.val / 2 ^ 24 := by
      rw [val, Nat.shiftRight_eq_div_pow]
      rfl
    constructor
    · intro zero
      change src.val / 2 ^ 24 = 0
      rw [← shiftedVal, zero]
      rfl
    · intro zero
      exact UScalar.eq_of_val_eq (shiftedVal.trans zero)
  | V6 src dst =>
    unfold syn_source_unspecified
    simp only [TcpProtoSpec.unspecifiedSource, ok.injEq]
    rw [Bool.eq_iff_iff]
    simp only [beq_iff_eq, decide_eq_true_eq]
    constructor
    · intro zero
      rw [zero]
      rfl
    · intro zero
      exact UScalar.eq_of_val_eq (congrArg BitVec.toNat zero)

/-- The group test of the two addresses of `n` is `rfc/tcp`'s: this host's
address (`localGroup`) or the peer's (`remoteGroup`). -/
theorem groups_eq (n : fictionet_proto_tcp.segment.Network) :
    (do
      let (source, destination) ← addresses_of n
      let unspecified ← syn_source_unspecified n
      let b1 ← fictionet_core.endpoints.Address.is_group source
      let b2 ← fictionet_core.endpoints.Address.is_group destination
      ok (unspecified || b1 || b2)) =
    ok (TcpProtoSpec.unspecifiedSource (sourceAddress n) ||
      (connNet n).remoteGroup || transportLocalGroup n) := by
  cases n with
  | V4 s d =>
    rw [addresses_of_v4, bind_ok]
    change (do
        let unspecified ← syn_source_unspecified (.V4 s d)
        let b1 ← fictionet_core.endpoints.Address.is_group
          (fictionet_core.addresses.Address.V4 (core.num.U32.to_be_bytes s))
        let b2 ← fictionet_core.endpoints.Address.is_group
          (fictionet_core.addresses.Address.V4 (core.num.U32.to_be_bytes d))
        ok (unspecified || b1 || b2)) = _
    simp [unspecified_source_eq, group_v4, TcpProtoSpec.Network.remoteGroup,
      TcpProtoSpec.Network.localGroup, transportLocalGroup]
  | V6 s d =>
    rw [addresses_of_v6, bind_ok]
    change (do
        let unspecified ← syn_source_unspecified (.V6 s d)
        let b1 ← fictionet_core.endpoints.Address.is_group
          (fictionet_core.addresses.Address.V6 (core.num.U128.to_be_bytes s))
        let b2 ← fictionet_core.endpoints.Address.is_group
          (fictionet_core.addresses.Address.V6 (core.num.U128.to_be_bytes d))
        ok (unspecified || b1 || b2)) = _
    simp [unspecified_source_eq, group_v6, TcpProtoSpec.Network.remoteGroup,
      TcpProtoSpec.Network.localGroup, transportLocalGroup]

/-- Read the native destination group test over the network's destination. -/
private theorem destination_group_eq
    {source destination : fictionet_core.addresses.Address}
    {n : fictionet_proto_tcp.segment.Network}
    (network : network_of source destination = ok (some n)) :
    fictionet_core.endpoints.Address.is_group destination = ok (transportLocalGroup n) := by
  cases source with
  | V4 src =>
    cases destination with
    | V4 dst =>
      simp only [network_of, lift, bind_ok, ok.injEq, Option.some.injEq] at network
      subst n
      have octets : dst = core.num.U32.to_be_bytes (core.num.U32.from_be_bytes dst) :=
        AddressOctets.u32_from_be_bytes_inj _ _ (AddressOctets.u32_from_to _).symm
      conv_lhs => rw [octets]
      exact group_v4 _
    | V6 _ => simp [network_of] at network
  | V6 src =>
    cases destination with
    | V4 _ => simp [network_of] at network
    | V6 dst =>
      simp only [network_of, lift, bind_ok, ok.injEq, Option.some.injEq] at network
      subst n
      have octets : dst = core.num.U128.to_be_bytes (core.num.U128.from_be_bytes dst) :=
        AddressOctets.u128_from_be_bytes_inj _ _ (AddressOctets.u128_from_to _).symm
      conv_lhs => rw [octets]
      exact group_v6 _

/-- The native destination and link checks admit exactly the datagrams that
the TCP arrival record classifies as unicast. -/
theorem transport_destination_admitted
    (d : fictionet_interface_datagrams.Datagram (Slice U8))
    (source destination : fictionet_core.addresses.Address)
    (n : fictionet_proto_tcp.segment.Network)
    (network : network_of source destination = ok (some n)) :
    (do
      let isGroup ← fictionet_core.endpoints.Address.is_group destination
      ok ((!isGroup && !d.directed_broadcast) &&
        (match d.link with | .Unicast => true | _ => false))) =
      ok (!(d.directed_broadcast ||
        (match d.link with | .Unicast => false | _ => true) || transportLocalGroup n)) := by
  rw [destination_group_eq network, bind_ok]
  cases d.link <;> cases d.directed_broadcast <;> cases transportLocalGroup n <;> rfl

/-! ## SYNs the address rules ignore -/

theorem has_syn (f : U8) : arrive.has f arrive.SYN = ok (TcpProtoSpec.Flags.ofNat f.val).syn := by
  unfold arrive.has
  simp only [lift, bind_ok]
  have hm : arrive.SYN.val = 2 ^ 1 := by simp [arrive.SYN]
  by_cases h : f &&& arrive.SYN = 0#u8
  · have e : (f &&& arrive.SYN).val = 0 := by rw [h]; rfl
    rw [UScalar.val_and, hm, Nat.and_two_pow] at e
    simp only [h, ne_eq, not_true_eq_false, decide_false, ok.injEq]
    simp only [TcpProtoSpec.Flags.ofNat]
    cases hb : f.val.testBit 1 <;> simp_all
  · have e : (f &&& arrive.SYN).val ≠ 0 := fun e => h (UScalar.eq_of_val_eq (by simpa using e))
    rw [UScalar.val_and, hm, Nat.and_two_pow] at e
    simp only [h, ne_eq, not_false_eq_true, decide_true, ok.injEq]
    simp only [TcpProtoSpec.Flags.ofNat]
    cases hb : f.val.testBit 1 <;> simp_all

theorem syns_of_eq (d : fictionet_interface_datagrams.Datagram (Slice U8)) :
    syns_of d = ok (if (d.directed_broadcast || (match d.link with
        | .Unicast => false
        | _ => true)) || (d.source_directed_broadcast || d.source_anycast)
      then Syns.Ignored else Syns.Taken) := by
  unfold syns_of
  cases d.link <;> by_cases h1 : d.directed_broadcast <;> by_cases h2 : d.source_directed_broadcast <;>
    by_cases h3 : d.source_anycast <;> simp [h1, h2, h3]

/-- RFC 9293 section 3.9.2.3 as `rfc/tcp` states it (`discardsSyn`, the
`.ignored` of `Lookup.Dispatch`): "An incoming SYN with an invalid source
address MUST be ignored either by TCP or by the IP layer (MUST-63)"; "A TCP
implementation MUST silently discard an incoming SYN segment that is
addressed to a broadcast or multicast address (MUST-57)". For a segment
`seg` whose control bits are the octet `f`, in the datagram `d` over `n`:
`Tcp::take` drops it before any row sees it (`syns_of`, then `syn_ignored`)
exactly when `discardsSyn` holds of the arrival IP's record is read as. -/
theorem syn_ignored_rfc (d : fictionet_interface_datagrams.Datagram (Slice U8))
    (n : fictionet_proto_tcp.segment.Network) (f : U8) (seg : TcpProtoSpec.Segment)
    (hf : seg.header.flags = TcpProtoSpec.Flags.ofNat f.val) :
    ∃ syns, syns_of d = ok syns ∧
      syn_ignored f syns n = ok (TcpProtoSpec.discardsSyn (arrivalOf d n seg)) := by
  refine ⟨_, syns_of_eq d, ?_⟩
  unfold syn_ignored syn_ignored_at
  rw [has_syn, bind_ok]
  simp only [TcpProtoSpec.discardsSyn, hf]
  cases hs : (TcpProtoSpec.Flags.ofNat f.val).syn
  · simp
  · simp only [↓reduceIte, Bool.true_and]
    have hg := groups_eq n
    cases hb : (d.directed_broadcast || (match d.link with
        | .Unicast => false
        | _ => true)) || (d.source_directed_broadcast || d.source_anycast)
    · simp only [Bool.false_eq_true, ↓reduceIte, bind_ok, hg]
      simp only [Bool.or_eq_false_iff] at hb
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hb
      rw [h1, h2, h3, h4]
      simp only [Bool.false_or, Bool.not_false, Bool.true_and, Bool.not_not, transportLocalGroup]
      ac_rfl
    · simp only [↓reduceIte, bind_ok, ok.injEq]
      simp only [Bool.or_eq_true] at hb
      rcases hb with (h | h) | (h | h) <;> simp [h]

/-! ## No room while resets fill the queue -/

section room
variable {M Bf Rn Rw Ow Ls : Type} (mem : memory.Memory M Bf Rn Rw Ow Ls)
  (lw : PoolProofs.Lawful mem.coreconvertAsRefSelf_OwedSliceOwedInst
    mem.coreconvertAsMutSelf_OwedSliceOwedInst)

/-- The TCP layer's two traits. -/
local notation "tcpTakes " a:max =>
  Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple
    a

theorem transport_network_readback {α : Type}
    (d : fictionet_interface_datagrams.Datagram (Slice U8))
    (s t : fictionet_core.addresses.Address) (n : fictionet_proto_tcp.segment.Network)
    (addresses : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses d = ok (s, t))
    (network : network_of s t = ok (some n))
    (k : Option fictionet_proto_tcp.segment.Network → Result α) :
    (do
      let ipv6 ← fictionet_interface_datagrams.DatagramSharedASliceU8.has_ipv6_header d
      let net ← if ipv6 then do
        let (source, destination) ← fictionet_interface_datagrams.DatagramSharedASliceU8.ipv6_endpoints d
        let high ← destination >>> 120#i32
        if high = 255#u128 then ok none
        else ok (some (fictionet_proto_tcp.segment.Network.V6 source destination))
      else do
        let (source, destination) ← fictionet_interface_datagrams.DatagramSharedASliceU8.ipv4_endpoints d
        let high ← destination >>> 28#i32
        if (high != 14#u32) && (destination != core.num.U32.MAX)
        then ok (some (fictionet_proto_tcp.segment.Network.V4 source destination)) else ok none
      k net) = k (if transportLocalGroup n then none else some n) := by
  have group := destination_group_eq network
  unfold fictionet_interface_datagrams.DatagramSharedASliceU8.addresses at addresses
  obtain ⟨v6, family, addresses⟩ := bind_ok_inv addresses
  rw [family, bind_ok]
  cases v6 with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at addresses ⊢
    obtain ⟨src, source, addresses⟩ := bind_ok_inv addresses
    obtain ⟨dst, destination, addresses⟩ := bind_ok_inv addresses
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerScoreboard.ok_inj addresses)
    simp only [network_of, lift, bind_ok, ok.injEq, Option.some.injEq] at network
    subst n
    simp only [fictionet_interface_datagrams.DatagramSharedASliceU8.ipv4_endpoints,
      source, destination, lift, bind_ok, uncurry_apply_pair]
    obtain ⟨high, shifted, _, _⟩ := ok_of_spec
      (UScalar.ShiftRight_IScalar_spec (core.num.U32.from_be_bytes dst) 28#i32 (by decide) (by decide))
    rw [shifted, bind_ok]
    unfold fictionet_core.endpoints.Address.is_group at group
    simp only [lift, bind_ok, shifted] at group
    by_cases multicast : high = 14#u32
    · simp [multicast] at group ⊢
      simp_all
    · by_cases broadcast : core.num.U32.from_be_bytes dst = core.num.U32.MAX <;>
        simp [multicast, broadcast] at group ⊢ <;> simp_all
  | true =>
    simp only [↓reduceIte] at addresses ⊢
    obtain ⟨src, source, addresses⟩ := bind_ok_inv addresses
    obtain ⟨dst, destination, addresses⟩ := bind_ok_inv addresses
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerScoreboard.ok_inj addresses)
    simp only [network_of, lift, bind_ok, ok.injEq, Option.some.injEq] at network
    subst n
    simp only [fictionet_interface_datagrams.DatagramSharedASliceU8.ipv6_endpoints,
      source, destination, lift, bind_ok, uncurry_apply_pair]
    obtain ⟨high, shifted, _, _⟩ := ok_of_spec
      (UScalar.ShiftRight_IScalar_spec (core.num.U128.from_be_bytes dst) 120#i32 (by decide) (by decide))
    rw [shifted, bind_ok]
    unfold fictionet_core.endpoints.Address.is_group at group
    simp only [lift, bind_ok, shifted] at group
    by_cases multicast : high = 255#u128 <;>
      simp [multicast] at group ⊢ <;> simp_all

/-- A datagram addressed to a group advances the host clock (`step_clock`,
`TcpLayerStepClock.stepped`) and returns before reading the TCP segment or
selecting a row. -/
theorem arrive_discard_group (s : Tcp M Bf Rn Rw Ow Ls) (now : U64) (protocol : U8)
    (d : fictionet_interface_datagrams.Datagram (Slice U8))
    (source destination : fictionet_core.addresses.Address)
    (n : fictionet_proto_tcp.segment.Network)
    (addresses : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses d =
      ok (source, destination))
    (network : network_of source destination = ok (some n))
    (group : (d.directed_broadcast ||
      (match d.link with | .Unicast => false | _ => true) || transportLocalGroup n) = true) :
    (tcpTakes mem).arrive s now (.Upward (.Transport protocol d)) =
      ok (.Done, TcpLayerStepClock.stepped s now) := by
  show Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple.arrive
    mem s now (.Upward (.Transport protocol d)) = _
  simp only [Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple.arrive]
  rw [transport_network_readback d source destination n addresses network]
  by_cases addressGroup : transportLocalGroup n = true
  · simp [addressGroup, TcpLayerStepClock.step_clock_eq]
  · have unicast : transportLocalGroup n = false := Bool.eq_false_of_not_eq_true addressGroup
    rw [unicast] at group
    simp only [unicast, Bool.false_eq_true, ↓reduceIte]
    cases link : d.link <;> cases directed : d.directed_broadcast <;>
      simp [link, directed, TcpLayerStepClock.step_clock_eq] at group ⊢

/-- The clock-only native arrival is the host form's silent discard for
a decoded segment carrying the actual group destination facts. -/
theorem arrive_discard_group_rfc {Message : Type}
    (s : Tcp M Bf Rn Rw Ow Ls) (now : U64) (protocol : U8) (t : Nat)
    (d : fictionet_interface_datagrams.Datagram (Slice U8))
    (source destination : fictionet_core.addresses.Address)
    (n : fictionet_proto_tcp.segment.Network)
    (a : TcpProtoSpec.HostForm.Arriving)
    (cs : Nat → List (TcpProtoSpec.HostForm.Inc Message))
    (pre : List (TcpProtoSpec.HostForm.HostEv Message))
    (addresses : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses d =
      ok (source, destination))
    (network : network_of source destination = ok (some n))
    (broadcast : a.s.facts.broadcastDestination =
      (d.directed_broadcast ||
        (match d.link with | .Unicast => false | _ => true) || transportLocalGroup n))
    (group : a.s.facts.broadcastDestination = true)
    (localAddress : a.s.ip.localAddress = a.destination) (accepted : a.Accepted) :
    (tcpTakes mem).arrive s now (.Upward (.Transport protocol d)) =
      ok (.Done, TcpLayerStepClock.stepped s now) ∧
    TcpProtoSpec.HostForm.EvOk cs pre (.ignored t a) :=
  ⟨arrive_discard_group mem s now protocol d source destination n addresses network
      (broadcast.symm.trans group),
    TcpProtoSpec.HostForm.evOk_ignored_group cs pre t a localAddress accepted group⟩

/-- For a unicast destination, arrival hands the original datagram to the
ordinary TCP receive path with the same SYN and congestion decisions. -/
theorem arrive_take_unicast (s : Tcp M Bf Rn Rw Ow Ls) (now : U64) (protocol : U8)
    (d : fictionet_interface_datagrams.Datagram (Slice U8))
    (source destination : fictionet_core.addresses.Address)
    (n : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) (syns : Syns)
    (ce : Bool) (r : Arrived) (next : Tcp M Bf Rn Rw Ow Ls)
    (addresses : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses d =
      ok (source, destination))
    (network : network_of source destination = ok (some n))
    (group : (d.directed_broadcast ||
      (match d.link with | .Unicast => false | _ => true) || transportLocalGroup n) = false)
    (datagram : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram d = ok bytes)
    (readSyns : syns_of d = ok syns) (readCe : ce_of n d = ok ce)
    (taken : (if ce then Tcp.take_with_ce mem s n bytes syns true now
      else Tcp.take mem s n bytes syns now) = ok (r, next)) :
    (tcpTakes mem).arrive s now (.Upward (.Transport protocol d)) = ok (.Done, next) := by
  obtain ⟨facts, addressGroup⟩ := Bool.or_eq_false_iff.mp group
  obtain ⟨directed, _⟩ := Bool.or_eq_false_iff.mp facts
  have link : d.link = .Unicast := by
    cases h : d.link <;> simp [h] at group ⊢
  have readSource : (if d.source_directed_broadcast || d.source_anycast
      then ok Syns.Ignored else ok Syns.Taken) = ok syns := by
    rw [syns_of_eq d, link, directed] at readSyns
    by_cases invalid : (d.source_directed_broadcast || d.source_anycast) = true <;>
      simpa [invalid] using readSyns
  have same : { d with link := .Unicast } = d := by
    rw [← link]
  show Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple.arrive
    mem s now (.Upward (.Transport protocol d)) = _
  simp only [Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple.arrive]
  rw [transport_network_readback d source destination n addresses network]
  simp only [bind_ok, uncurry_apply_pair, link, directed, addressGroup, Bool.false_eq_true, not_false_eq_true, decide_true,
    Bool.true_and, ↓reduceIte, readSource, same, readCe]
  cases ce <;> simp_all only [Bool.false_eq_true, ↓reduceIte, bind_ok, uncurry_apply_pair]

theorem length_ok (n : Usize) : ∃ r, fictionet_interface_datagrams.length n = ok r := by
  unfold fictionet_interface_datagrams.length
  simp only [lift, bind_ok]
  split <;> exact ⟨_, rfl⟩

theorem send_of_ok (n : fictionet_proto_tcp.segment.Network) (len : Usize) :
    ∃ r, send_of n len = ok r := by
  obtain ⟨p, hp⟩ := length_ok len
  cases n with
  | V4 s d => exact ⟨_, by unfold send_of send_of_with; simp only [addresses_of_v4, hp, bind_ok]; rfl⟩
  | V6 s d => exact ⟨_, by unfold send_of send_of_with; simp only [addresses_of_v6, hp, bind_ok]; rfl⟩

theorem send_of_owed_ok (o : Owed) (len : Usize) :
    ∃ r, send_of_owed o len = ok r := by
  obtain ⟨p, hp⟩ := length_ok len
  cases h : o.ends.network with
  | V4 s d =>
    exact ⟨_, by unfold send_of_owed send_of_with; simp only [h, addresses_of_v4, hp, bind_ok]; rfl⟩
  | V6 s d =>
    exact ⟨_, by unfold send_of_owed send_of_with; simp only [h, addresses_of_v6, hp, bind_ok]; rfl⟩

/-- `owed_segment_len` answers a length for every owed reset. -/
theorem owed_segment_len_ok (o : Owed) : ∃ r, owed_segment_len o = ok r := by
  have hout : ∃ out, owed_outgoing o = ok out := by
    unfold owed_outgoing
    unfold fictionet_proto_tcp.segment.Summary.absent
    split <;> simp only [bind_ok] <;> split <;> exact ⟨_, rfl⟩
  obtain ⟨out, hout⟩ := hout
  obtain ⟨r, hr, -⟩ := ok_of_spec (TcpSegmentRfc.header_len_spec o.ends.network out 0#usize 0#usize)
  unfold owed_segment_len
  rw [hout, bind_ok, hr, bind_ok]
  split <;> exact ⟨_, rfl⟩

/-- `cookie_of` does not read the host clock. -/
theorem cookie_of_clock (s : Tcp M Bf Rn Rw Ow Ls) (c : U64) (n : fictionet_proto_tcp.segment.Network)
    (sg : arrive.Seg) (sp dp : U16) (t : U64) :
    cookie.Tcp.cookie_of mem { s with clock := c } n sg sp dp t = cookie.Tcp.cookie_of mem s n sg sp dp t := by
  rfl

/-- A lookup that finds no row leaves the host as it was, and finds none on the
same host at any clock. -/
theorem find_for_none (s s' : Tcp M Bf Rn Rw Ow Ls) (c : U64) (n : fictionet_proto_tcp.segment.Network)
    (sp dp : U16) (h : Tcp.find_for mem s n sp dp = ok (none, s')) :
    s' = s ∧ Tcp.find_for mem { s with clock := c } n sp dp = ok (none, { s with clock := c }) := by
  unfold Tcp.find_for at h ⊢
  obtain ⟨i, hi, h⟩ := bind_ok_inv h
  obtain ⟨i1, hi1, h⟩ := bind_ok_inv h
  obtain ⟨first, hfirst, h⟩ := bind_ok_inv h
  obtain ⟨o, ho, h⟩ := bind_ok_inv h
  simp only [hi, hi1, hfirst, ho, bind_ok]
  have after : ∀ first : Usize, Tcp.find_after mem s first n sp dp = ok (none, s') →
      s' = s ∧ Tcp.find_after mem { s with clock := c } first n sp dp = ok (none, { s with clock := c }) := by
    intro first h
    unfold Tcp.find_after at h ⊢
    obtain ⟨count, hcount, h⟩ := bind_ok_inv h
    obtain ⟨found, hfound, h⟩ := bind_ok_inv h
    simp only [hcount, hfound, bind_ok]
    split at h
    · simp at h
    · rename_i hlt
      simp only [hlt, ↓reduceIte]
      obtain ⟨⟨found1, listener⟩, hl, h⟩ := bind_ok_inv h
      simp only [hl, bind_ok, uncurry_apply_pair] at h ⊢
      split at h
      · obtain ⟨_, _, h⟩ := bind_ok_inv h; simp at h
      · rename_i h1
        simp only [h1, ↓reduceIte]
        split at h
        · simp at h
        · rename_i h2
          simp only [h2, ↓reduceIte]
          exact ⟨(Prod.mk.inj (TcpLayerScoreboard.ok_inj h)).2.symm, trivial⟩
  cases o with
  | none => exact after first h
  | some row =>
    obtain ⟨m, hm, h⟩ := bind_ok_inv h
    obtain ⟨b, hb, h⟩ := bind_ok_inv h
    simp only [hm, hb, bind_ok]
    split at h
    · simp at h
    · rename_i hb'
      simp only [hb', ↓reduceIte]
      exact after first h

/-- Whenever the host owes at least one closed-port reset (`s.owed_len > 0`)
and no deferrals are pending (`s.deferred_mask = 0`), `prepare` immediately
answers that reset (`OwesPrepare`). -/
theorem owes_prepare_while_owed (s : Tcp M Bf Rn Rw Ow Ls) (now : U64)
    (hq : TcpLayerQueue.HostOk lw s) (hpos_val : 0 < s.owed_len.val)
    (hdef : s.deferred_mask = 0#u8) :
    Machines.Calls.OwesPrepare (tcpTakes mem) s now := by
  have hpos : s.owed_len > 0#usize := by
    show (0#usize).val < s.owed_len.val
    simp; omega
  obtain ⟨o, ho, -⟩ := ok_of_spec (Slice.index_usize_spec (lw.view s.owed) s.owed_start hq.1)
  let s1 := TcpLayerStepClock.stepped s (TcpLayerStepClock.clockAt now)
  have hs1 : s1 = { s with clock := TcpLayerStepClock.effNow s (TcpLayerStepClock.clockAt now) } :=
    TcpLayerStepClock.stepped_eq s _
  have hmask0 : (0#u8 &&& DEFERRED_OWED) = 0#u8 := by unfold DEFERRED_OWED; decide
  obtain ⟨len, hlen⟩ := owed_segment_len_ok o
  obtain ⟨r, hr⟩ := send_of_owed_ok o len
  have hc : Tcp.choose_len mem s now = ok (some len, { s1 with prepared := Prepared.Reset }) := by
    unfold Tcp.choose_len
    simp only [TcpLayerStepClock.clock_at_eq, TcpLayerStepClock.step_clock_eq, TcpLayerStepClock.stepped_eq, hs1, hpos, hdef,
      hmask0, lw.as_ref, ho, hlen, lift, bind_ok, uncurry_apply_pair, decide_true, Bool.true_or,
      ↓reduceIte, bne_self_eq_false, Bool.false_eq_true]
  refine ⟨{ len := len, requested := r, least := 0#usize },
    { s1 with prepared := Prepared.Reset }, ?_⟩
  show Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare mem s now = _
  unfold Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
  rw [hc, bind_ok]
  simp [hs1, lw.as_ref, ho, hr]

/-- The call form's Form 2 Option C room rule (`MeetsRfc.arrive`'s second case)
for TCP: while the host holds as many closed-port resets as its owed arena has
places, an unmatched decoded non-ignored segment (no row, and no valid SYN
cookie) is left untaken (`Arrived.Untaken`, only `clock` stepped, as
`step_clock` steps it) while `prepare` owes an output (`OwesPrepare`), whereas
open rows and cookie ACKs continue taking segments. -/
theorem untaken_while_owed (s : Tcp M Bf Rn Rw Ow Ls) (n : fictionet_proto_tcp.segment.Network)
    (bytes : Slice U8) (syns : Syns) (ce : Bool) (now : U64)
    (decoded : fictionet_proto_tcp.segment.Decoded) (sg : arrive.Seg)
    (hq : TcpLayerQueue.HostOk lw s)
    (hfull : s.owed_len.val = (lw.view s.owed).length)
    (hdef : s.deferred_mask = 0#u8)
    (hdec : fictionet_proto_tcp.segment.decode_received n bytes = ok (.Ok decoded))
    (hsg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (hign : syn_ignored sg.flags syns n = ok false)
    (hfind : ∃ s', Tcp.find_for mem s n decoded.fields.source_port decoded.fields.destination_port =
      ok (none, s'))
    (hcookie : cookie.Tcp.cookie_of mem s n sg decoded.fields.source_port
      decoded.fields.destination_port (TcpLayerStepClock.effNow s now) = ok none) :
    Tcp.take_general mem s n bytes syns ce now =
      ok (.Untaken, TcpLayerStepClock.stepped s now) ∧
      Machines.Calls.OwesPrepare (tcpTakes mem) s now := by
  have heq : s.owed_len = Slice.len (lw.view s.owed) :=
    UScalar.eq_of_val_eq (by rw [Slice.len_val]; exact hfull)
  obtain ⟨s', hfind⟩ := hfind
  obtain ⟨s1, hs1⟩ : ∃ s1 : Tcp M Bf Rn Rw Ow Ls,
      s1 = { s with clock := TcpLayerStepClock.effNow s now } := ⟨_, rfl⟩
  have hadm : listener.Tcp.find_admitted mem s1 n
      decoded.fields.source_port decoded.fields.destination_port = ok (none, s1) := by
    subst hs1
    unfold listener.Tcp.find_admitted
    rw [listener.Tcp.find_admitted_loop.eq_def,
      (find_for_none mem s s' (TcpLayerStepClock.effNow s now) n _ _ hfind).2, bind_ok]
    rfl
  have hroom : ∀ sg' : arrive.Seg, sg' = sg →
      cookie.Tcp.cookie_room mem s1 n sg'
        decoded.fields.source_port decoded.fields.destination_port (TcpLayerStepClock.effNow s now) =
      ok (none, s1) := by
    rintro sg' rfl
    subst hs1
    unfold cookie.Tcp.cookie_room
    rw [cookie_of_clock, hcookie, bind_ok]
    rfl
  refine ⟨?_, owes_prepare_while_owed mem lw s now hq (by have := hq.1; omega) hdef⟩
  rw [TcpLayerStepClock.stepped_eq]
  unfold Tcp.take_general
  rw [TcpLayerStepClock.step_clock_eq, TcpLayerStepClock.stepped_eq, bind_ok, ← hs1]
  simp only [hdec, hsg, hign, bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
  cases hst : sg.stamps with
  | none =>
    simp only [hadm, hroom { sg with stamps := none } (by rw [← hst]), bind_ok, uncurry_apply_pair]
    simp [hs1, lw.as_ref, heq]
  | some p =>
    rcases p with ⟨v, e⟩
    simp only [hadm, hroom { sg with stamps := some (v, e) } (by rw [← hst]), bind_ok,
      uncurry_apply_pair]
    simp [hs1, lw.as_ref, heq]

/-- TCP pads nothing: its `header` answers no header, so no least length
(`PadsNothing`, which the whole-stack joins take of each layer above the
link). -/
theorem pads_nothing : Machines.Calls.PadsNothing (tcpTakes mem) (fun _ => True) := by
  intro s rq hd _ h
  simp [Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.header] at h

end room

#print axioms transport_destination_admitted
#print axioms arrive_discard_group
#print axioms arrive_discard_group_rfc
#print axioms arrive_take_unicast
#print axioms syn_ignored_rfc
#print axioms untaken_while_owed
#print axioms pads_nothing

end TcpLayerHost
