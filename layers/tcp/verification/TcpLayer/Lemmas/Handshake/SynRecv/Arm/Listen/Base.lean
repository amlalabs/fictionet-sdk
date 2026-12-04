import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSerialEquivalence
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.Progress
import AddressOctets
import Pool
import TcpProtoSpec.SackRecovery
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Handshake.SynRecv.Front
import TcpLayer.Lemmas.Handshake.SynRecv.Settle
import TcpLayer.Lemmas.Scoreboard

/-! # The SYN-RECEIVED arrival's arms: what every arm reads off the front

The per-action arms of a segment for a SYN-RECEIVED row start from
`SynRecvFront` (`TcpLayerTopHandshakeSynRecvFront`). This file holds what
they share:

* `input_eq`: the receiver's decision `x` on the arrival the host form reads
  (`arrOf`) gives back that arrival as its input (`Rx.input`).
* `arm_inputs`: the facts every connection step takes about its arrival: the
  record's pair is the arrival's, the layer's record of the step
  (`tcpReading.below`), the ports and local address, the return route, the
  dispatch to the record, and the arrival's time.
* `listenConflict_back_iff`: writing the row back at `at_` changes no other
  slot, so a conflicting listener elsewhere is the same before and after.
* `slotSome_back`: the written-back row is in its slot.
* `reports_back`: the row's report flag adds nothing to the host's.
* `arriveObl_of_step`: a take that ends with the row (`.Row at_`) and a step
  that keeps `TcpTopRel` give `ArriveObl`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopHandshakeSynRecvFront

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynRecvArmListenBase

/-- A decision on the arrival `arrOf` reads, with the arrival's octets, has
that arrival as its input. -/
theorem input_eq (x : Rx) (srcA dstA : fictionet_core.addresses.Address) (si : SegmentIn)
    (seg : TcpProtoSpec.Segment) (hx_arr : x.arrival = (arrOf srcA dstA si seg).arrival)
    (hx_bytes : x.bytes = si.bytes)
    (hsource : si.facts.sourceUnspecified = unspecifiedSource (tcpToAddr srcA)) : x.input si.ip = si := by
  obtain ⟨bts, ⟨u, a1, a2, a3, a4, a5, source⟩, ip⟩ := si
  cases u
  change source = _ at hsource
  subst source
  simp only [Rx.input, hx_arr, hx_bytes, arrOf, HostForm.Arriving.arrival]

variable {M Bf Rn Rw Ow : Type}

/-- The facts a connection step takes about the arrival, read off the front
and the row's match with its record's last log. -/
theorem arm_inputs {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64} {b : Bl}
    {srcA dstA : fictionet_core.addresses.Address}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {syns : Syns} {ce : Bool}
    {segIn : TcpProtoSpec.SegmentIn} {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : TcpProtoSpec.Segment} {at_ : Usize} {row : conn.Conn Bf Rn}
    {eff : U64} {s0 s2 : Tcp M Bf Rn Rw Ow} {back2 : Option (conn.Conn Bf Rn) → Rw}
    {sg : arrive.Seg} {ends : conn.Ends}
    (F : SynRecvFront mem laws config key s l now srcA dstA net bytes syns ce segIn decoded seg at_ row
      eff s0 s2 back2 sg ends)
    {cs : Nat → List (Inc Msg)}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hft : HasFourTuple row.state) {inc : Inc Msg}
    (hm : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    (hbelow_eq : tcpReading.below (downs h) (.record b) =
      .host (.segment (tcpToAddr srcA) (tcpToAddr dstA) segIn))
    (hloc_eq : segIn.ip.localAddress = tcpToAddr dstA)
    (hretRoute : segIn.facts.returnRoute.isSome → segIn.ip.ipOptions.any ipOptionUnderstood)
    {x : Rx} (hx_arr : x.arrival = (arrOf srcA dstA segIn seg).arrival)
    (hx_bytes : x.bytes = segIn.bytes) (hx_t : x.t = eff.val) :
    tcpReading.below (downs h) (.record b) =
      .host (.segment inc.pair.remoteSocket.address inc.pair.localSocket.address (x.input segIn.ip)) ∧
    (x.seg.header.dstPort = inc.pair.localSocket.port ∧
      x.seg.header.srcPort = inc.pair.remoteSocket.port ∧
      segIn.ip.localAddress = inc.pair.localSocket.address) ∧
    (x.arrival.returnRoute.isSome → segIn.ip.ipOptions.any ipOptionUnderstood) ∧
    Lookup.Dispatch (held cs (toHostLog l)) inc.pair x.arrival (.tcb inc.pair) ∧
    x.t = (tcpHostForm config.receive_bytes key).clock l now := by
  have hpair : inc.pair = (arrOf srcA dstA segIn seg).pair := (hm.pair_eq hft).symm.trans F.pair_eq.symm
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hpair, input_eq x srcA dstA segIn seg hx_arr hx_bytes F.source_eq]
    exact hbelow_eq
  · rw [hpair]
    simp only [Rx.seg, hx_arr, arrOf, HostForm.Arriving.arrival, HostForm.Arriving.pair]
    refine ⟨?_, ?_, hloc_eq⟩ <;> simp
  · rw [hx_arr]; exact hretRoute
  · rw [hpair, hx_arr]; exact (F.dispatch cs hR hRows).1
  · rw [hx_t, F.clock_eq]

/-- A slot other than `at_` holds the same row after the write-back. -/
theorem slotSome_back_other {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {now : U64}
    {srcA dstA : fictionet_core.addresses.Address}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {syns : Syns} {ce : Bool}
    {segIn : TcpProtoSpec.SegmentIn} {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : TcpProtoSpec.Segment} {at_ : Usize} {row : conn.Conn Bf Rn}
    {eff : U64} {s0 s2 : Tcp M Bf Rn Rw Ow} {back2 : Option (conn.Conn Bf Rn) → Rw}
    {sg : arrive.Seg} {ends : conn.Ends}
    (F : SynRecvFront mem laws config key s l now srcA dstA net bytes syns ce segIn decoded seg at_ row
      eff s0 s2 back2 sg ends) (c : conn.Conn Bf Rn) (t : Tcp M Bf Rn Rw Ow)
    (ht : t.rows = back2 (some c)) (j : Usize) (r : conn.Conn Bf Rn) (hj : j ≠ at_) :
    SlotSome mem t j r ↔ SlotSome mem s j r := by
  constructor
  · rintro ⟨n, hn, hlt, hr⟩
    rw [ht, F.back_count] at hn
    rw [ht, F.back_other c j hj] at hr
    exact ⟨n, hn, hlt, hr⟩
  · rintro ⟨n, hn, hlt, hr⟩
    refine ⟨n, ?_, hlt, ?_⟩
    · rw [ht, F.back_count]; exact hn
    · rw [ht, F.back_other c j hj]; exact hr

/-- The written-back row is in slot `at_`. -/
theorem slotSome_back {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {now : U64}
    {srcA dstA : fictionet_core.addresses.Address}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {syns : Syns} {ce : Bool}
    {segIn : TcpProtoSpec.SegmentIn} {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : TcpProtoSpec.Segment} {at_ : Usize} {row : conn.Conn Bf Rn}
    {eff : U64} {s0 s2 : Tcp M Bf Rn Rw Ow} {back2 : Option (conn.Conn Bf Rn) → Rw}
    {sg : arrive.Seg} {ends : conn.Ends}
    (F : SynRecvFront mem laws config key s l now srcA dstA net bytes syns ce segIn decoded seg at_ row
      eff s0 s2 back2 sg ends) (hslot : SlotSome mem s at_ row)
    (c : conn.Conn Bf Rn) (t : Tcp M Bf Rn Rw Ow) (ht : t.rows = back2 (some c)) :
    SlotSome mem t at_ c := by
  obtain ⟨n, hn, hlt, -⟩ := hslot
  refine ⟨n, ?_, hlt, ?_⟩
  · rw [ht, F.back_count]; exact hn
  · rw [ht]; exact F.back_at c

/-- A conflicting listener at another slot is the same after the write-back. -/
theorem listenConflict_back_iff {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {now : U64}
    {srcA dstA : fictionet_core.addresses.Address}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {syns : Syns} {ce : Bool}
    {segIn : TcpProtoSpec.SegmentIn} {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : TcpProtoSpec.Segment} {at_ : Usize} {row : conn.Conn Bf Rn}
    {eff : U64} {s0 s2 : Tcp M Bf Rn Rw Ow} {back2 : Option (conn.Conn Bf Rn) → Rw}
    {sg : arrive.Seg} {ends : conn.Ends}
    (F : SynRecvFront mem laws config key s l now srcA dstA net bytes syns ce segIn decoded seg at_ row
      eff s0 s2 back2 sg ends) (c : conn.Conn Bf Rn) (t : Tcp M Bf Rn Rw Ow)
    (ht : t.rows = back2 (some c)) (p : U16) (bd : conn.Bound) :
    TcpLayerTopHandshakeSynRecvSettle.ListenConflict mem t at_ p bd ↔
      TcpLayerTopHandshakeSynRecvSettle.ListenConflict mem s at_ p bd := by
  constructor
  · rintro ⟨j, r, hj, hs, hst, hp, hov⟩
    exact ⟨j, r, hj, (slotSome_back_other F c t ht j r hj).mp hs, hst, hp, hov⟩
  · rintro ⟨j, r, hj, hs, hst, hp, hov⟩
    exact ⟨j, r, hj, (slotSome_back_other F c t ht j r hj).mpr hs, hst, hp, hov⟩

/-- A row whose report flag is the old row's adds nothing to the host's flag. -/
theorem reports_back {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    (hQ : HostQueueInv mem laws s l) {at_ : Usize} {row : conn.Conn Bf Rn}
    (hslot : SlotSome mem s at_ row) (ro : Bool) (hro : ro = s.reports_owed) :
    (row.reports.pending || ro) = s.reports_owed := by
  subst hro
  cases hp : row.reports.pending with
  | false => rfl
  | true =>
    cases h0 : s.reports_owed with
    | true => rfl
    | false =>
      have := hQ.reports_owed_sound h0 at_ row hslot
      rw [hp] at this; cases this

/-- A take that ends with the row and a step that keeps `TcpTopRel` with its
events at the call's clock give the arrival's obligation. -/
theorem arriveObl_of_step {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64} {b : Bl}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {syns : Syns} {ce : Bool}
    {at_ : Usize} {es : List (CallsEv Msg)}
    (htake_arr : ∀ (r : Arrived) (s' : Tcp M Bf Rn Rw Ow),
      (if ce then Tcp.take_with_ce mem s net bytes syns true now
       else Tcp.take mem s net bytes syns now) = ok (r, s') →
      (tcpTakes mem).arrive s now b = ok (.Done, s'))
    (htake : (if ce then Tcp.take_with_ce mem s net bytes syns true now
       else Tcp.take mem s net bytes syns now) = ok (.Row at_, s'))
    (hstep : TcpTopRel mem laws config key s' (l ++ es) (h ++ [.below b]) ∧
      (tcpHostForm config.receive_bytes key).At ((tcpHostForm config.receive_bytes key).clock l now) es ∧
      OnTime (tcpHostForm config.receive_bytes key) l es
        ((tcpHostForm config.receive_bytes key).clock l now)
        ((tcpHostForm config.receive_bytes key).clock l now)) :
    ArriveObl mem laws config key s l h now b :=
  ⟨.Done, s', htake_arr _ _ htake, trivial,
    Or.inl ⟨es, hstep.1, hstep.2.1, hstep.2.2, (fun h0 => by cases h0), (fun _ h0 => by cases h0)⟩⟩

end TcpLayerTopHandshakeSynRecvArmListenBase
