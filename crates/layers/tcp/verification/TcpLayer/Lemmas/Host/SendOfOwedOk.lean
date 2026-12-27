import FictionetLayerTcp
import FictionetInterfaceDatagrams.Groups.DatagramSharedASliceU8_addresses
import TcpProtoSpec.Lookup
import TcpProtoSpec.Endpoint
import LayerRfc
import AddressOctets
import RfcFormTcpHost
import RfcFormTcpHost.Facts4
import TcpSerialEquivalence
import TcpSegment
import Pool
import TcpProtoSpec.SackRecovery
import RttProofs
import Sockets.Spec.Core
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Arrive.Constants
import DatagramsInterface.Effect.DatagramAddresses
import TcpLayer.Effect.Tcp.AddressesOf
import TcpLayer.Effect.Tcp.NetworkOf
import TcpLayer.Effect.Tcp.SendOfOwed
import TcpLayer.Effect.Tcp.SendOfWith
import TcpLayer.Effect.Tcp.SynIgnored
import TcpLayer.Effect.Tcp.SynIgnoredAt
import TcpLayer.Effect.Tcp.SynSourceUnspecified
import TcpLayer.Effect.Tcp.SynsOf
import TcpLayer.Effect.Tcp.TakesArrive
import TcpLayer.Effect.Tcp.TakeWithCe
import TcpLayer.Effect.Tcp.DestinationGroup
import TcpLayer.Effect.Tcp.TransportNetwork

open Aeneas Aeneas.Std Result
open TcpLayerArrive (bind_ok_inv)
open fictionet_layer_tcp

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option quotPrecheck false

namespace TcpLayerHost

/-! # The host's arrival rules, against rfc/tcp and the call form

Three facts of the whole TCP layer (`Tcp`), each a piece of its top theorem
in the call form (`Calls.MeetsRfc`, `crates/base/core/verification/LayerRfc.lean`):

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

theorem ok_of_spec {α : Type} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ v, m = ok v ∧ P v := by
  cases m <;> simp_all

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

/-! ## Reading IP's record -/

private def transportLocalGroup (n : fictionet_proto_tcp.segment.Network) : Bool :=
  (connNet n).localGroup

local notation "sourceAddress " n:max => (match n with
  | fictionet_proto_tcp.segment.Network.V4 src _ => AddressesRoutes.Address.v4 src.bv
  | fictionet_proto_tcp.segment.Network.V6 src _ => AddressesRoutes.Address.v6 src.bv)

/-- What IP hands up with the segment `seg` in the datagram `d` over `n`, as
`rfc/tcp`'s `Arrival` (`StackBoundary.Arrival`) reads it: addressed to a
broadcast or multicast address when the carrier delivered it to a group
(`Datagram.delivery`) or this host's address is a group
(`Network.localGroup`); its source valid when the carrier classed the source
neither a broadcast nor an anycast address (`Datagram.source_class`) and it
is no group (`Network.remoteGroup`). The TCP model reads the datagram record the same
way (`engines/tcp/model`, `dgArrival`). -/
local notation "arrivalOf " dg:max nn:max sg:max =>
  ({ segment := sg
     broadcastDestination :=
       (match (generalizing := false) fictionet_interface_datagrams.Datagram.delivery dg with
         | .Unicast => false
         | _ => true) || TcpProtoSpec.Network.localGroup (connNet nn)
     sourceValid := (match (generalizing := false) fictionet_interface_datagrams.Datagram.source_class dg with | .Broadcast | .Anycast => false | _ => true) &&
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
  simp [TcpEffect.addresses_of_eq, fictionet_core.addresses.Address.v4, lift]

theorem addresses_of_v6 (s d : U128) :
    addresses_of (.V6 s d) =
      ok (.V6 (core.num.U128.to_be_bytes s), .V6 (core.num.U128.to_be_bytes d)) := by
  simp [TcpEffect.addresses_of_eq, fictionet_core.addresses.Address.v6, lift]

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
    simp only [TcpEffect.syn_source_unspecified_eq]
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
      simp only [TcpEffect.network_of_eq, lift, bind_ok, ok.injEq, Option.some.injEq] at network
      subst n
      have octets : dst = core.num.U32.to_be_bytes (core.num.U32.from_be_bytes dst) :=
        AddressOctets.u32_from_be_bytes_inj _ _ (AddressOctets.u32_from_to _).symm
      conv_lhs => rw [octets]
      exact group_v4 _
    | V6 _ => simp [TcpEffect.network_of_eq] at network
  | V6 src =>
    cases destination with
    | V4 _ => simp [TcpEffect.network_of_eq] at network
    | V6 dst =>
      simp only [TcpEffect.network_of_eq, lift, bind_ok, ok.injEq, Option.some.injEq] at network
      subst n
      have octets : dst = core.num.U128.to_be_bytes (core.num.U128.from_be_bytes dst) :=
        AddressOctets.u128_from_be_bytes_inj _ _ (AddressOctets.u128_from_to _).symm
      conv_lhs => rw [octets]
      exact group_v6 _

/-! ## SYNs the address rules ignore -/

/-- Whether the carrier delivered the datagram to a group. -/
abbrev groupDelivery (d : fictionet_interface_datagrams.Datagram (Slice U8)) : Bool :=
  match d.delivery with | .Unicast => false | _ => true

/-- Whether the carrier classed the datagram's source a broadcast or anycast address. -/
abbrev sourceInvalid (d : fictionet_interface_datagrams.Datagram (Slice U8)) : Bool :=
  match d.source_class with | .Broadcast | .Anycast => true | _ => false

theorem syns_of_eq (d : fictionet_interface_datagrams.Datagram (Slice U8)) :
    syns_of d = ok (if ((match d.delivery with | .Unicast => false | _ => true)) || (match d.source_class with | .Broadcast | .Anycast => true | _ => false)
      then Syns.Ignored else Syns.Taken) := by
  simp only [TcpEffect.syns_of_eq, TcpEffect.datagramSyns]
  cases d.delivery <;> cases d.source_class <;> rfl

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
  simp only [TcpEffect.syn_ignored_eq, TcpEffect.syn_ignored_at_eq]
  rw [TcpLayerArrive.has_syn, bind_ok]
  simp only [TcpProtoSpec.discardsSyn, hf]
  cases hs : (TcpProtoSpec.Flags.ofNat f.val).syn
  · simp
  · have hg := groups_eq n
    cases hd : d.delivery <;> cases hc : d.source_class <;>
      simp only [hd, hc, Bool.true_or, Bool.or_true, Bool.false_or, Bool.or_false, ↓reduceIte,
        bind_ok, Bool.false_eq_true, Bool.not_false, Bool.not_true, Bool.true_and, Bool.and_false,
        Bool.false_and, Bool.not_not] <;>
      (rw [hg]; simp only [transportLocalGroup]; ac_rfl)

/-- `syn_ignored_at`, the test `syn_ignored` makes of a SYN, read the same
way: for a SYN `seg` in the datagram `d` over `n` it holds exactly when
`discardsSyn` holds of the arrival IP's record is read as. -/
theorem syn_ignored_at_rfc (d : fictionet_interface_datagrams.Datagram (Slice U8))
    (n : fictionet_proto_tcp.segment.Network) (seg : TcpProtoSpec.Segment)
    (hsyn : seg.header.flags.syn = true) :
    ∃ syns, syns_of d = ok syns ∧
      syn_ignored_at syns n = ok (TcpProtoSpec.discardsSyn (arrivalOf d n seg)) := by
  refine ⟨_, syns_of_eq d, ?_⟩
  simp only [TcpEffect.syn_ignored_at_eq, TcpProtoSpec.discardsSyn, hsyn, Bool.true_and]
  have hg := groups_eq n
  cases hd : d.delivery <;> cases hc : d.source_class <;>
    simp only [hd, hc, Bool.true_or, Bool.or_true, Bool.false_or, Bool.or_false, ↓reduceIte,
      bind_ok, Bool.false_eq_true, Bool.not_false, Bool.not_true, Bool.true_and, Bool.and_false,
      Bool.false_and, Bool.not_not] <;>
    (rw [hg]; simp only [transportLocalGroup]; ac_rfl)

/-- `syn_ignored_at` answers. -/
theorem syn_ignored_at_total (syns : Syns) (n : fictionet_proto_tcp.segment.Network) :
    ∃ b, syn_ignored_at syns n = ok b := by
  rw [TcpEffect.syn_ignored_at_eq]
  cases syns with
  | Taken =>
    simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
    exact ⟨_, groups_eq n⟩
  | Ignored =>
    simp only [bind_ok, ↓reduceIte]
    exact ⟨true, rfl⟩

section room
variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)
  (lw : PoolProofs.Lawful mem.coreconvertAsRefSelf_OwedSliceOwedInst
    mem.coreconvertAsMutSelf_OwedSliceOwedInst)

/-- The TCP layer's two traits. -/
local notation "tcpTakes " a:max =>
  Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple
    a

/-! ## No room while resets fill the queue -/

/-- The guard's group test is the model's: this host's address is a group
(`Network.localGroup`). -/
theorem endpoints_group_local (n : fictionet_proto_tcp.segment.Network)
    (d : fictionet_interface_datagrams.Datagram (Slice U8))
    {source destination : fictionet_core.addresses.Address}
    (addresses : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses d =
      ok (source, destination))
    (network : network_of source destination = ok (some n)) :
    TcpEffect.endpointsGroup d.endpoints = transportLocalGroup n := by
  have net := TcpEffect.network_of_addresses d addresses network
  rw [TcpEffect.transport_network_eq, ok.injEq] at net
  subst net
  cases d.endpoints with
  | V4 s t =>
    simp only [TcpEffect.endpointsGroup, TcpEffect.endpointsNetwork, transportLocalGroup,
      TcpProtoSpec.Network.localGroup, UScalar.bv_toNat]
    have hb : t.val ≤ 4294967295 := by scalar_tac
    rw [Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    omega
  | V6 s t =>
    simp only [TcpEffect.endpointsGroup, TcpEffect.endpointsNetwork, transportLocalGroup,
      TcpProtoSpec.Network.localGroup, UScalar.bv_toNat]

/-- A datagram the carrier delivered to a group, or addressed to a group,
advances the host clock and returns before reading the TCP segment or
selecting a row (RFC 1122 section 4.2.3.14). -/
theorem arrive_discard_group (s : Tcp M Bf Rn Rw Ow) (now : U64) (protocol : U8)
    (d : fictionet_interface_datagrams.Datagram (Slice U8))
    (source destination : fictionet_core.addresses.Address)
    (n : fictionet_proto_tcp.segment.Network)
    (addresses : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses d =
      ok (source, destination))
    (network : network_of source destination = ok (some n))
    (group : (groupDelivery d || transportLocalGroup n) = true) :
    (tcpTakes mem).arrive s now (.Upward (.Transport protocol d)) =
      ok (.Done, if TcpLayerStepClock.clockAt now > s.clock then { s with clock := TcpLayerStepClock.clockAt now } else s) := by
  have hlocal := endpoints_group_local n d addresses network
  show Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple.arrive
    mem s now (.Upward (.Transport protocol d)) = _
  rw [TcpEffect.Tcp.takes_arrive_eq, TcpEffect.Tcp.arrive_slow_eq]
  have stepped : (do
      let (_, next) ← Tcp.step_clock mem s now
      ok (fictionet_core.layer.Arrival.Done, next) :
        Result (fictionet_core.layer.Arrival (fictionet_interface_streams.Notice
          fictionet_interface_streams.tcp.TcpRowReport fictionet_interface_streams.tcp.TcpError)
          (fictionet_interface_datagrams.PortUnreachable
            (fictionet_interface_datagrams.Datagram (Slice U8))) × Tcp M Bf Rn Rw Ow)) =
      ok (.Done, if TcpLayerStepClock.clockAt now > s.clock then { s with clock := TcpLayerStepClock.clockAt now } else s) := by
    simp only [TcpLayerStepClock.step_clock_ite]
    by_cases advance : s.clock.val < (TcpLayerStepClock.clockAt now).val <;>
      simp [UScalar.lt_equiv, advance]
  cases hd : d.delivery with
  | Unicast =>
    have g : TcpEffect.endpointsGroup d.endpoints = true := by
      rw [hlocal]; simpa [groupDelivery, hd] using group
    simp only [hd, bind_ok, uncurry_apply_pair, ↓reduceIte, TcpEffect.destination_group_eq, g]
    exact stepped
  | Broadcast | Multicast =>
    simp only [hd, bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
    exact stepped

/-- The clock-only native arrival is the host form's silent discard for
a decoded segment carrying the actual group destination facts. -/
theorem arrive_discard_group_rfc {Message : Type} {mmsS : TcpProtoSpec.IpVersion → Nat}
    (s : Tcp M Bf Rn Rw Ow) (now : U64) (protocol : U8) (t : Nat)
    (d : fictionet_interface_datagrams.Datagram (Slice U8))
    (source destination : fictionet_core.addresses.Address)
    (n : fictionet_proto_tcp.segment.Network)
    (a : TcpProtoSpec.HostForm.Arriving)
    (cs : Nat → List (TcpProtoSpec.HostForm.Inc Message))
    (pre : List (TcpProtoSpec.HostForm.HostEv Message))
    (addresses : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses d =
      ok (source, destination))
    (network : network_of source destination = ok (some n))
    (broadcast : a.s.facts.broadcastDestination = (groupDelivery d || transportLocalGroup n))
    (group : a.s.facts.broadcastDestination = true)
    (localAddress : a.s.ip.localAddress = a.destination) (accepted : a.Accepted) :
    (tcpTakes mem).arrive s now (.Upward (.Transport protocol d)) =
      ok (.Done, if TcpLayerStepClock.clockAt now > s.clock then { s with clock := TcpLayerStepClock.clockAt now } else s) ∧
    TcpProtoSpec.HostForm.EvOk mmsS cs pre (.ignored t a) :=
  ⟨arrive_discard_group mem s now protocol d source destination n addresses network
      (broadcast.symm.trans group),
    TcpProtoSpec.HostForm.evOk_ignored_group cs pre t a localAddress accepted group⟩

/-- A datagram the carrier delivered to a group advances the host clock and
returns before reading the TCP segment or selecting a row, whatever its
addresses. -/
theorem arrive_discard_group_delivery (s : Tcp M Bf Rn Rw Ow) (now : U64) (protocol : U8)
    (d : fictionet_interface_datagrams.Datagram (Slice U8))
    (group : groupDelivery d = true) :
    (tcpTakes mem).arrive s now (.Upward (.Transport protocol d)) =
      ok (.Done, if TcpLayerStepClock.clockAt now > s.clock then { s with clock := TcpLayerStepClock.clockAt now } else s) := by
  show Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple.arrive
    mem s now (.Upward (.Transport protocol d)) = _
  rw [TcpEffect.Tcp.takes_arrive_eq, TcpEffect.Tcp.arrive_slow_eq]
  cases hd : d.delivery with
  | Unicast => simp [groupDelivery, hd] at group
  | Broadcast | Multicast =>
    simp only [hd, bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, TcpLayerStepClock.step_clock_ite]
    by_cases advance : s.clock.val < (TcpLayerStepClock.clockAt now).val <;>
      simp [UScalar.lt_equiv, advance]

/-- The clock-only native arrival is the host form's silent discard for
a decoded segment the carrier delivered to a group. -/
theorem arrive_discard_group_delivery_rfc {Message : Type} {mmsS : TcpProtoSpec.IpVersion → Nat}
    (s : Tcp M Bf Rn Rw Ow) (now : U64) (protocol : U8) (t : Nat)
    (d : fictionet_interface_datagrams.Datagram (Slice U8))
    (n : fictionet_proto_tcp.segment.Network)
    (a : TcpProtoSpec.HostForm.Arriving)
    (cs : Nat → List (TcpProtoSpec.HostForm.Inc Message))
    (pre : List (TcpProtoSpec.HostForm.HostEv Message))
    (broadcast : a.s.facts.broadcastDestination = (groupDelivery d || transportLocalGroup n))
    (group : groupDelivery d = true)
    (localAddress : a.s.ip.localAddress = a.destination) (accepted : a.Accepted) :
    (tcpTakes mem).arrive s now (.Upward (.Transport protocol d)) =
      ok (.Done, if TcpLayerStepClock.clockAt now > s.clock then { s with clock := TcpLayerStepClock.clockAt now } else s) ∧
    TcpProtoSpec.HostForm.EvOk mmsS cs pre (.ignored t a) :=
  ⟨arrive_discard_group_delivery mem s now protocol d group,
    TcpProtoSpec.HostForm.evOk_ignored_group cs pre t a localAddress accepted
      (by rw [broadcast, group]; rfl)⟩

/-- The layer's arrival of a unicast segment to a host address, at device
MTU zero, is `take_with_ce` (`take` without a CE mark), answering `Done`. -/
theorem arrive_unicast_eq (s : Tcp M Bf Rn Rw Ow) (now : U64) (protocol : U8)
    (d : fictionet_interface_datagrams.Datagram (Slice U8))
    (source destination : fictionet_core.addresses.Address)
    (n : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) (syns : Syns)
    (ce : Bool)
    (zero : s.device_mtu = 0#u32)
    (addresses : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses d =
      ok (source, destination))
    (network : network_of source destination = ok (some n))
    (group : (groupDelivery d || transportLocalGroup n) = false)
    (datagram : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram d = ok bytes)
    (readSyns : syns_of d = ok syns) (readCe : TcpEffect.dgCe d = ce) :
    (tcpTakes mem).arrive s now (.Upward (.Transport protocol d)) =
      ((if ce then Tcp.take_with_ce mem s n bytes syns true now
        else Tcp.take mem s n bytes syns now) >>= fun p => ok (.Done, p.2)) := by
  have unicast : d.delivery = .Unicast := by
    cases h : d.delivery <;> simp_all [groupDelivery]
  have net := TcpEffect.network_of_addresses d addresses network
  have source : source_syns d.source_class = ok syns := by
    rw [TcpEffect.syns_of_eq] at readSyns
    cases hc : d.source_class <;>
      simp_all [TcpEffect.datagramSyns, source_syns]
  show Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple.arrive
    mem s now (.Upward (.Transport protocol d)) = _
  have notGroup : TcpEffect.endpointsGroup d.endpoints = false := by
    rw [endpoints_group_local n d addresses network]
    simp_all [groupDelivery]
  rw [TcpEffect.Tcp.takes_arrive_zero_eq mem s now _ zero]
  simp only [unicast, TcpEffect.destination_group_eq, notGroup, Bool.false_eq_true, ↓reduceIte,
    net, source, datagram, bind_ok, TcpEffect.traffic_ce, readCe]
  cases ce
  · rw [TcpLayerTakeWithCe.take_with_ce_eq]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rfl
  · simp only [↓reduceIte]
    rfl

/-- At device MTU zero, for a datagram the carrier delivered to this host
alone, arrival hands its transport octets to the ordinary TCP receive path
with the SYN and congestion decisions of its typed classes. -/
theorem arrive_take_unicast (s : Tcp M Bf Rn Rw Ow) (now : U64) (protocol : U8)
    (d : fictionet_interface_datagrams.Datagram (Slice U8))
    (source destination : fictionet_core.addresses.Address)
    (n : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) (syns : Syns)
    (ce : Bool) (r : Arrived) (next : Tcp M Bf Rn Rw Ow)
    (zero : s.device_mtu = 0#u32)
    (addresses : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses d =
      ok (source, destination))
    (network : network_of source destination = ok (some n))
    (group : (groupDelivery d || transportLocalGroup n) = false)
    (datagram : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram d = ok bytes)
    (readSyns : syns_of d = ok syns) (readCe : TcpEffect.dgCe d = ce)
    (taken : (if ce then Tcp.take_with_ce mem s n bytes syns true now
      else Tcp.take mem s n bytes syns now) = ok (r, next)) :
    (tcpTakes mem).arrive s now (.Upward (.Transport protocol d)) = ok (.Done, next) := by
  have unicast : d.delivery = .Unicast := by
    cases h : d.delivery <;> simp_all [groupDelivery]
  have net := TcpEffect.network_of_addresses d addresses network
  have source : source_syns d.source_class = ok syns := by
    rw [TcpEffect.syns_of_eq] at readSyns
    cases hc : d.source_class <;>
      simp_all [TcpEffect.datagramSyns, source_syns]
  show Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple.arrive
    mem s now (.Upward (.Transport protocol d)) = _
  have notGroup : TcpEffect.endpointsGroup d.endpoints = false := by
    rw [endpoints_group_local n d addresses network]
    simp_all [groupDelivery]
  rw [TcpEffect.Tcp.takes_arrive_zero_eq mem s now _ zero]
  simp only [unicast, TcpEffect.destination_group_eq, notGroup, Bool.false_eq_true, ↓reduceIte,
    net, source, datagram, bind_ok, TcpEffect.traffic_ce, readCe]
  cases ce
  · rw [TcpLayerTakeWithCe.take_with_ce_eq]
    simp only [Bool.false_eq_true, ↓reduceIte] at taken ⊢
    rw [taken]; simp only [bind_ok, uncurry_apply_pair]
  · simp only [↓reduceIte] at taken
    rw [taken]; simp only [bind_ok, uncurry_apply_pair]

theorem length_ok (n : Usize) : ∃ r, fictionet_interface_datagrams.length n = ok r := by
  unfold fictionet_interface_datagrams.length
  simp only [lift, bind_ok]
  split <;> exact ⟨_, rfl⟩

theorem send_of_owed_ok (o : Owed) (len : Usize) :
    ∃ r, send_of_owed o len = ok r := by
  obtain ⟨p, hp⟩ := length_ok len
  cases h : o.ends.network with
  | V4 s d =>
    exact ⟨_, by simp only [TcpEffect.send_of_owed_eq, TcpEffect.send_of_with_eq]; simp only [h, addresses_of_v4, hp, bind_ok]; rfl⟩
  | V6 s d =>
    exact ⟨_, by simp only [TcpEffect.send_of_owed_eq, TcpEffect.send_of_with_eq]; simp only [h, addresses_of_v6, hp, bind_ok]; rfl⟩

end room

#print axioms arrive_discard_group
#print axioms arrive_discard_group_rfc
#print axioms arrive_take_unicast
#print axioms syn_ignored_rfc
end TcpLayerHost
