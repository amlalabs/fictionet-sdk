import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Handshake.Arrive.Base.TakesArriveOfTakeWithCe
import TcpLayer.Lemmas.Calls.TakeSegSpec
import TcpLayer.Lemmas.Close.Arrive.Common.CannotReopen
import TcpLayer.Lemmas.Close.Arrive.Untaken.Be32HdrPortsFlags
import TcpLayer.Lemmas.Close.Arrive.Untaken.TakeWithCePhase3ToGeneralReceived
import TcpLayer.Lemmas.Close.Helpers.StateOfSnocAbortRstTcbs
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Host.SendOfOwedOk
import TcpLayer.Lemmas.OwedHeadUnsentSyn
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Tcp.TickRowForTake
import TcpLayer.Effect.Alive.IdleDue
import TcpLayer.Effect.Output.Tick
import TcpLayer.Lemmas.Timers.Tick.Row.ArmIdleSpec
import TcpLayer.Effect.Seq.Reached
import TcpLayer.Effect.Seq.Sub0
import TcpLayer.Effect.Tcp.CeOf
import TcpLayer.Effect.Conn.Unsent

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopCloseSpec TcpLayerTopCloseArriveSpec
open TcpLayerTopCloseArriveUntaken
open TcpLayerTopCloseHelpers

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseArriveCommon

/-- The decoded transport destination passed the native group filter. -/
def DestinationUnicast (b : Bl) : Prop :=
  ∀ proto dg src dst net, b = .Upward (.Transport proto dg) →
    fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
    network_of src dst = ok (some net) →
    (dg.directed_broadcast ||
      (match dg.link with | .Unicast => false | _ => true) ||
      (netSwap (TcpSegmentRfc.netOf net)).localGroup) = false

/-- The runtime received segment, its option summary and the exact arrival fields. -/
theorem decode_received_ok_spec_facts {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {decoded : fictionet_proto_tcp.segment.Decoded} {seg : arrive.Seg}
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hseg : arrive.seg_of decoded (Slice.len bytes) = ok seg) :
    ∃ segSpec : TcpProtoSpec.Segment,
      Received (netSwap (TcpSegmentRfc.netOf net)) (tcpOcts bytes.val) (.accept segSpec) ∧
      TcpSegmentRfc.hdrOf decoded.fields = segSpec.header ∧
      TcpSegmentRfc.Rep decoded.options segSpec.options ∧
      segSpec.data = tcpOcts (bytes.val.drop (4 * decoded.fields.data_offset.val)) ∧
      seg.flags = decoded.fields.flags ∧
      seg.seq = decoded.fields.sequence ∧
      seg.ack = decoded.fields.acknowledgment ∧
      seg.window = decoded.fields.window ∧
      seg.text.val = segSpec.data.length ∧
      seg.stamps = (decoded.options.timestamps.map fun ts => (ts.value, ts.echo)) ∧
      segSpec.header.flags = TcpProtoSpec.Flags.ofNat seg.flags.val ∧
      segSpec.header.seq = UInt32.ofNat seg.seq.val ∧
      segSpec.header.ack = UInt32.ofNat seg.ack.val ∧
      segSpec.header.window = UInt16.ofNat seg.window.val ∧
      segSpec.header.srcPort = UInt16.ofNat decoded.fields.source_port.val ∧
      segSpec.header.dstPort = UInt16.ofNat decoded.fields.destination_port.val := by
  obtain ⟨segSpec, received, header, hrep⟩ :=
    TcpLayerCalls.decode_received_rfc_with_options net bytes (.Ok decoded) hdec
  have hrec0 : Received (TcpSegmentRfc.netOf net) (tcpOcts bytes.val) (.accept segSpec) := by
    cases net <;> exact received
  have hhdr : TcpSegmentRfc.hdrOf decoded.fields = segSpec.header := header.symm
  have hdata : segSpec.data = tcpOcts (bytes.val.drop (4 * decoded.fields.data_offset.val)) := by
    have offset := congrArg TcpProtoSpec.Header.dataOffset hrec0.2.2.2.2.2.1
    rw [header] at offset
    change decoded.fields.data_offset.val = TcpProtoSpec.byteAt (tcpOcts bytes.val) 12 / 16 at offset
    rw [hrec0.2.2.2.2.2.2.1]
    unfold TcpProtoSpec.payload TcpProtoSpec.headerLen
    rw [← offset]
    simp only [List.map_drop, tcpOcts]
  obtain ⟨_, _, _, h4do, _⟩ := decode_received_ok_hdr_facts hdec
  obtain ⟨seg0, hseg0, hseq, hack, hfl, hwin, _, _, htxt, hstmp⟩ := seg_of_spec decoded bytes h4do
  rw [hseg] at hseg0
  obtain rfl := Result.ok_injective hseg0
  have hdlen : segSpec.data.length = bytes.val.length - 4 * decoded.fields.data_offset.val := by
    rw [hdata]; simp [tcpOcts, List.length_drop]
  have hhdr_fields :
      segSpec.header.flags = TcpProtoSpec.Flags.ofNat decoded.fields.flags.val ∧
      segSpec.header.seq = UInt32.ofNat decoded.fields.sequence.val ∧
      segSpec.header.ack = UInt32.ofNat decoded.fields.acknowledgment.val ∧
      segSpec.header.window = UInt16.ofNat decoded.fields.window.val ∧
      segSpec.header.srcPort = UInt16.ofNat decoded.fields.source_port.val ∧
      segSpec.header.dstPort = UInt16.ofNat decoded.fields.destination_port.val := by
    rw [← hhdr]; simp [TcpSegmentRfc.hdrOf]
  have hstmp' : seg.stamps = (decoded.options.timestamps.map fun ts => (ts.value, ts.echo)) := by
    rw [hstmp]; cases decoded.options.timestamps <;> rfl
  exact ⟨segSpec, received_netSwap hrec0, hhdr, hrep, hdata,
    hfl, hseq, hack, hwin, by rw [htxt, hdlen], hstmp',
    by rw [hfl]; exact hhdr_fields.1,
    by rw [hseq]; exact hhdr_fields.2.1,
    by rw [hack]; exact hhdr_fields.2.2.1,
    by rw [hwin]; exact hhdr_fields.2.2.2.1,
    hhdr_fields.2.2.2.2.1, hhdr_fields.2.2.2.2.2⟩

/-- Exact `Arrival` matching both `tcpReading.below` and `TcpLayerHost.syn_ignored_rfc`. -/
def dgArrival (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (net : fictionet_proto_tcp.segment.Network) (seg : TcpProtoSpec.Segment) :
    TcpProtoSpec.Arrival :=
  { segment := seg
    broadcastDestination :=
      dg.directed_broadcast ||
      (match dg.link with | .Unicast => false | _ => true) ||
      (netSwap (TcpSegmentRfc.netOf net)).localGroup
    sourceValid :=
      !dg.source_directed_broadcast &&
      !dg.source_anycast &&
      !(netSwap (TcpSegmentRfc.netOf net)).remoteGroup
    sourceUnspecified := unspecifiedSource (TcpSegmentRfc.netOf net).localAddress
    more := false
    ce := dgCeBit dg
    returnRoute := none }

theorem ce_of_eq_dgCeBit {src dst : fictionet_core.addresses.Address}
    {net : fictionet_proto_tcp.segment.Network}
    {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    (haddr : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (hnet : network_of src dst = ok (some net)) :
    ce_of net dg = ok (dgCeBit dg) := by
  obtain ⟨src0, dst0, net0, haddr0, hnet0, hsrc0, _, hfam⟩ := dg_addresses_ok dg
  rw [haddr] at haddr0
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective haddr0)
  rw [hnet] at hnet0
  obtain rfl := Option.some.inj (Result.ok_injective hnet0)
  simp only [TcpEffect.ce_of_eq, dgCeBit]
  by_cases hlt : Slice.len dg.packet < 2#usize
  · have hltv : dg.packet.val.length < 2 := by
      have : (Slice.len dg.packet).val < 2 := hlt
      rw [Slice.len_val] at this; simpa [Slice.length] using this
    simp only [hlt, hltv, ↓reduceIte]
  · have hge : 2 ≤ dg.packet.val.length := by
      have : ¬ (Slice.len dg.packet).val < 2 := hlt
      rw [Slice.len_val] at this; simpa [Slice.length] using (Nat.le_of_not_lt this)
    have hnot_lt : ¬ dg.packet.val.length < 2 := by omega
    simp only [hlt, hnot_lt, ↓reduceIte]
    have h0_lt : 0 < dg.packet.val.length := by omega
    have h1_lt : 1 < dg.packet.val.length := by omega
    have hg0 : dg.packet.val.getD 0 0#u8 = dg.packet.val[0]'h0_lt := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h0_lt]
    have hg1 : dg.packet.val.getD 1 0#u8 = dg.packet.val[1]'h1_lt := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1_lt]
    have hhd0 : dg.packet.val.headD 0#u8 = dg.packet.val[0]'h0_lt := by
      rw [List.headD_eq_head?, List.head?_eq_getElem?, List.getElem?_eq_getElem h0_lt]; rfl
    rcases hfam with ⟨a, b, rfl, rfl, rfl⟩ | ⟨a, b, rfl, rfl, rfl⟩
    · have hndiv6 : (dg.packet.val.getD 0 0#u8).val / 16 ≠ 6 := by
        rw [hg0, ← hhd0]
        intro hdiv6
        simp only [toAddr, hdiv6, decide_true, ↓reduceIte] at hsrc0
        cases hsrc0
      simp only [hndiv6, ↓reduceIte]
      obtain ⟨tos, htos, htosv⟩ := TcpLayerScoreboard.ok_of_spec
        (Slice.index_usize_spec dg.packet 1#usize (by simpa [Slice.length] using h1_lt))
      simp only [UScalar.ofNatCore_val_eq] at htosv
      rw [htos, bind_ok]; simp only [lift, bind_ok, ok.injEq, hg1, ← htosv]
      have hand : (tos &&& 3#u8).val = tos.val % 4 := by
        rw [UScalar.val_and]; change (tos.val &&& 3) = tos.val % 4
        have : (3 : Nat) = 2 ^ 2 - 1 := rfl
        rw [this, Nat.and_two_pow_sub_one_eq_mod]
      by_cases h3 : (tos &&& 3#u8) = 3#u8
      · have heq : tos.val % 4 = 3 := by rw [← hand, h3]; rfl
        simp [h3, heq]
      · have hne : tos.val % 4 ≠ 3 := fun heq => h3 (UScalar.eq_of_val_eq (by rw [hand, heq]; rfl))
        have hbf2 : (tos.val % 4 == 3) = false := beq_eq_false_iff_ne.mpr hne
        simp [h3, hbf2]
    · have hdiv6 : (dg.packet.val.getD 0 0#u8).val / 16 = 6 := by
        rw [hg0, ← hhd0]
        by_contra hndiv6
        simp only [toAddr, hndiv6, decide_false, Bool.false_eq_true, ↓reduceIte] at hsrc0
        cases hsrc0
      simp only [hdiv6, ↓reduceIte]
      obtain ⟨i1, hi1, hi1v⟩ := TcpLayerScoreboard.ok_of_spec
        (Slice.index_usize_spec dg.packet 0#usize (by simpa [Slice.length] using h0_lt))
      obtain ⟨i3, hi3, hi3v, _⟩ := TcpLayerScoreboard.ok_of_spec
        (U8.ShiftLeft_IScalar_spec (i1 &&& 15#u8) 4#i32 (by decide) (by decide))
      obtain ⟨i4, hi4, hi4v⟩ := TcpLayerScoreboard.ok_of_spec
        (Slice.index_usize_spec dg.packet 1#usize (by simpa [Slice.length] using h1_lt))
      obtain ⟨i5, hi5, hi5v, _⟩ := TcpLayerScoreboard.ok_of_spec
        (UScalar.ShiftRight_IScalar_spec i4 4#i32 (by decide) (by decide))
      simp only [UScalar.ofNatCore_val_eq] at hi1v hi4v
      rw [hi1, bind_ok]; simp only [lift, bind_ok]
      rw [hi3, bind_ok, hi4, bind_ok, hi5, bind_ok, ok.injEq, hg0, hg1, ← hi1v, ← hi4v]
      have h15 : (i1 &&& 15#u8).val = i1.val % 16 := by
        rw [UScalar.val_and]; change (i1.val &&& 15) = i1.val % 16
        have : (15 : Nat) = 2 ^ 4 - 1 := rfl
        rw [this, Nat.and_two_pow_sub_one_eq_mod]
      have hi3_val : i3.val = i1.val % 16 * 16 := by
        rw [hi3v, h15, Nat.shiftLeft_eq]
        have hmod := Nat.mod_lt i1.val (by decide : 0 < 16)
        have h4 : (4#i32).toNat = 4 := by decide
        have h256 : U8.size = 256 := by rw [U8.size_def, U8.numBits_def]; rfl
        rw [h4, h256, Nat.mod_eq_of_lt (by omega)]
      have hi5_val : i5.val = i4.val / 16 := by
        rw [hi5v, Nat.shiftRight_eq_div_pow]; rfl
      have hor_val : (i3 ||| i5).val = i1.val % 16 * 16 + i4.val / 16 := by
        rw [UScalar.val_or, hi3_val, hi5_val]
        have h5lt : i4.val / 16 < 16 := by have := i4.hBounds; change i4.val < 256 at this; omega
        have hmul : i1.val % 16 * 16 = (i1.val % 16) <<< 4 := by rw [Nat.shiftLeft_eq]
        rw [hmul, Nat.shiftLeft_add_eq_or_of_lt h5lt]
      have hand : ((i3 ||| i5) &&& 3#u8).val = (i1.val % 16 * 16 + i4.val / 16) % 4 := by
        rw [UScalar.val_and, hor_val]
        have : (3 : Nat) = 2 ^ 2 - 1 := rfl
        change ((i1.val % 16 * 16 + i4.val / 16) &&& (2 ^ 2 - 1)) = _
        rw [Nat.and_two_pow_sub_one_eq_mod]
      by_cases heq : ((i3 ||| i5) &&& 3#u8) = 3#u8
      · have hv3 : (i1.val % 16 * 16 + i4.val / 16) % 4 = 3 := by rw [← hand, heq]; rfl
        simp [heq, hv3]
      · have hne3 : (i1.val % 16 * 16 + i4.val / 16) % 4 ≠ 3 := fun h =>
          heq (UScalar.eq_of_val_eq (by rw [hand, h]; rfl))
        have hbf : ((i1.val % 16 * 16 + i4.val / 16) % 4 == 3) = false := beq_eq_false_iff_ne.mpr hne3
        simp [heq, hbf]

/-- Exact `tcpReading.below` equality for an incoming `Transport` datagram,
matching `Rx.input` with `dgArrival` and `{ localAddress := toAddr dst, ipOptions := [] }`. -/
theorem below_transport_exact (h : List LayerEv) (proto : U8)
    (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    {src dst : fictionet_core.addresses.Address} {net : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8}
    (haddr : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (hnet : network_of src dst = ok (some net))
    (hbytes : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes) :
    let segIn : TcpProtoSpec.SegmentIn :=
      { bytes := tcpOcts bytes.val
        facts :=
          { segment := ()
            broadcastDestination :=
              dg.directed_broadcast ||
              (match dg.link with | .Unicast => false | _ => true) ||
              (netSwap (TcpSegmentRfc.netOf net)).localGroup
            sourceValid :=
              !dg.source_directed_broadcast &&
              !dg.source_anycast &&
              !(netSwap (TcpSegmentRfc.netOf net)).remoteGroup
            sourceUnspecified := unspecifiedSource (toAddr src)
            more := false
            ce := dgCeBit dg
            returnRoute := none }
        ip := { localAddress := toAddr dst, ipOptions := [] } }
    tcpReading.below (downs h) (.record (.Upward (.Transport proto dg))) =
      .host (.segment (toAddr src) (toAddr dst) segIn) := by
  intro segIn
  obtain ⟨src0, dst0, net0, haddr0, hnet0, hsrc0, hdst0, hfam⟩ := dg_addresses_ok dg
  rw [haddr] at haddr0
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective haddr0)
  rw [hnet] at hnet0
  obtain rfl := Option.some.inj (Result.ok_injective hnet0)
  obtain ⟨bytes0, hbytes0, hbytes_val⟩ := dg_datagram_ok dg
  rw [hbytes] at hbytes0
  obtain rfl := Result.ok_injective hbytes0
  unfold tcpReading
  dsimp only [segIn, dgCeBit]
  simp only [← hsrc0, ← hdst0, hbytes_val]
  have hbv32 : ∀ x : U32, BitVec.ofNat 32 x.val = x.bv := fun x =>
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt x.hBounds)
  have hbv128 : ∀ x : U128, BitVec.ofNat 128 x.val = x.bv := fun x =>
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt x.hBounds)
  by_cases hc : dg.start.val ≤ dg.end.val ∧ dg.end.val ≤ dg.packet.val.length <;>
    simp only [hc, ↓reduceIte, tcpOcts] <;>
    (rcases hfam with ⟨a, b, rfl, rfl, rfl⟩ | ⟨a, b, rfl, rfl, rfl⟩ <;>
      (simp [toAddr, netSwap, TcpSegmentRfc.netOf, hbv32, hbv128]; try rfl))

/-- `syn_ignored = ok false` implies `discardsSyn (dgArrival dg net segSpec) = false`
and `(segSpec.header.flags.syn && (netSwap (TcpSegmentRfc.netOf net)).localGroup) = false`. -/
theorem syn_ignored_false_facts
    {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {net : fictionet_proto_tcp.segment.Network} {f : U8} {sy : Syns}
    {segSpec : TcpProtoSpec.Segment}
    (hsy : syns_of dg = ok sy)
    (hign : syn_ignored f sy net = ok false)
    (hf : segSpec.header.flags = TcpProtoSpec.Flags.ofNat f.val) :
    discardsSyn (dgArrival dg net segSpec) = false ∧
    (segSpec.header.flags.syn && (netSwap (TcpSegmentRfc.netOf net)).localGroup) = false := by
  obtain ⟨sy0, hsy0, hign0⟩ := TcpLayerHost.syn_ignored_rfc dg net f segSpec hf
  rw [hsy] at hsy0
  obtain rfl := Result.ok_injective hsy0
  rw [hign] at hign0
  have hdis : discardsSyn (dgArrival dg net segSpec) = false := by
    have h1 := Result.ok_injective hign0
    unfold discardsSyn at h1 ⊢
    unfold dgArrival
    cases net <;> exact h1.symm
  refine ⟨hdis, ?_⟩
  unfold discardsSyn dgArrival at hdis
  cases hsyn : segSpec.header.flags.syn
  · rfl
  · simp only [hsyn, Bool.true_and, Bool.or_eq_false_iff] at hdis ⊢
    exact hdis.1.1.2

theorem ourFinAcked_implies_ourSyns_ne_nil {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network} {tolPpm : Nat}
    {a : Agreed} {p : List Event}
    (hvu : ValidTraceUntimed cfgOf secret net tolPpm a p)
    (hofa : ourFinAcked a p = true) :
    ourSyns p ≠ [] := by
  intro hnil
  unfold ourFinAcked at hofa
  cases hof : ourFinSeq p with
  | none => rw [hof] at hofa; cases hofa
  | some fs =>
    rw [hof] at hofa; dsimp only at hofa
    have hsnd0 : sndState a p = SndState.init := sndState_init_of_ourSyns_nil a p hnil
    rw [hsnd0] at hofa
    -- Find the FIRST FIN event in `p`
    have hEx : ∃ k, k < p.length ∧ ∃ tx, p[k]? = some (.sent tx) ∧
        tx.seg.header.flags.fin = true ∧ tx.seg.header.flags.rst = false ∧
        finSeqOf tx.seg = fs ∧ ourFinSeq (p.take k) = none := by
      unfold ourFinSeq at hof
      obtain ⟨tx, hfind, hfs⟩ := Option.map_eq_some_iff.mp hof
      have hmem_tx := List.mem_of_find?_eq_some hfind
      have hpr : tx.seg.header.flags.fin = true ∧ tx.seg.header.flags.rst = false := by
        have h0 := List.find?_some hfind
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at h0; exact h0
      obtain ⟨ev, hev, heq⟩ := List.mem_filterMap.mp hmem_tx
      cases ev with
      | sent tx0 =>
        simp [Event.tx?] at heq; subst heq
        -- Take the least index `k` with a non-RST FIN
        have hex0 : ∃ (k : Nat), ∃ (tx1 : Tx), p[k]? = some (Event.sent tx1) ∧
            tx1.seg.header.flags.fin = true ∧ tx1.seg.header.flags.rst = false := by
          obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hev
          exact ⟨k, tx0, hk, hpr.1, hpr.2⟩
        classical
        let k := Nat.find hex0
        obtain ⟨tx1, hk1, hf1, hr1⟩ := Nat.find_spec hex0
        have hk_lt : k < p.length := (List.getElem?_eq_some_iff.mp hk1).1
        have hnone : ourFinSeq (p.take k) = none := by
          unfold ourFinSeq
          rw [Option.map_eq_none_iff, List.find?_eq_none]
          intro tx2 htx2
          obtain ⟨ev2, hev2, heq2⟩ := List.mem_filterMap.mp htx2
          cases ev2 with
          | sent tx3 =>
            simp [Event.tx?] at heq2; subst heq2
            obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hev2
            have hj_lt : j < k := by
              have := (List.getElem?_eq_some_iff.mp hj).1; simp at this; omega
            rw [List.getElem?_take_of_lt hj_lt] at hj
            cases hf3 : tx3.seg.header.flags.fin
            · simp [hf3]
            · cases hr3 : tx3.seg.header.flags.rst
              · exact False.elim (Nat.find_min hex0 hj_lt ⟨tx3, hj, hf3, hr3⟩)
              · simp [hr3]
          | _ => simp [Event.tx?] at heq2
        have hfs1 : finSeqOf tx1.seg = fs := by
          -- `ourFinSeq p = finSeqOf tx1.seg` since `k` is the first FIN in `p`!
          have hsp : p = p.take k ++ [.sent tx1] ++ p.drop (k + 1) := by
            have := (List.take_append_drop k p).symm
            have hdrop : p.drop k = .sent tx1 :: p.drop (k + 1) := by
              have hget : p[k]'hk_lt = .sent tx1 := Option.some.inj ((List.getElem?_eq_getElem hk_lt).symm.trans hk1)
              rw [← hget]; exact List.drop_eq_getElem_cons hk_lt
            rw [hdrop] at this; simpa [List.append_assoc] using this
          have htx_sp : txs p = txs (p.take k) ++ [tx1] ++ txs (p.drop (k + 1)) := by
            conv_lhs => rw [hsp]
            simp [txs, List.filterMap_append, Event.tx?]
          unfold ourFinSeq at hnone
          rw [Option.map_eq_none_iff] at hnone
          have hof' : ourFinSeq p = some (finSeqOf tx1.seg) := by
            unfold ourFinSeq
            rw [htx_sp, List.find?_append, List.find?_append, hnone]
            simp [hf1, hr1]
          unfold ourFinSeq at hof'
          rw [hof'] at hof; exact Option.some.inj hof
        exact ⟨k, hk_lt, tx1, hk1, hf1, hr1, hfs1, hnone⟩
      | _ => simp [Event.tx?] at heq
    obtain ⟨k, _, tx1, hk1, hf1, hr1, hfs1, hnone⟩ := hEx
    have hevOk := hvu.2.2.2.2.2.2.2.2.2.2 (p.take k, .sent tx1) (withPrefix_take_snoc_ev p k (.sent tx1) hk1)
    have hseqOk := hevOk.2.2.2.2.2.2.2.1.1
    unfold SendSequenceOk at hseqOk
    have hnka : keepAliveForm (sndState a (p.take k)) tx1.seg = false := by
      unfold keepAliveForm; simp [Segment.segLen, hf1]
    rw [hnka] at hseqOk; simp only [Bool.false_eq_true, ↓reduceIte] at hseqOk
    have hle := (hseqOk hr1).2.2 hf1
    rw [hnone, hfs1] at hle
    have hnil_k : ourSyns (p.take k) = [] := by
      rw [List.eq_nil_iff_forall_not_mem]
      intro s hs
      have : s ∈ ourSyns p := by
        have hsp := (List.take_append_drop k p).symm
        rw [hsp]
        unfold ourSyns txs
        rw [List.filterMap_append, List.map_append, List.filter_append]
        exact List.mem_append_left _ hs
      rw [hnil] at this; cases this
    rw [sndState_init_of_ourSyns_nil a (p.take k) hnil_k] at hle
    have hltf := le32_not_lt32_local hle
    change lt32 fs 0 = false at hltf
    change lt32 fs 0 = true at hofa
    rw [hofa] at hltf; cases hltf

theorem owedReplies_head_synAck_of_iss_none {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network} {tolPpm : Nat}
    {a : Agreed} {p : List Event}
    (hvu : ValidTraceUntimed cfgOf secret net tolPpm a p)
    (hne : ended p = false) :
    ∀ n < p.length,
      (sndState a (p.take n)).iss = none →
      ((peerSyn (p.take n)).isNone = true ∧
        ∀ q ∈ owedReplies a (p.take n), ∃ o, q = .rst o) ∨
      ((peerSyn (p.take n)).isSome = true ∧
        ∃ rsts rest, owedReplies a (p.take n) = rsts ++ .synAck :: rest ∧
          ∀ q ∈ rsts, ∃ o, q = .rst o) := fun n hn =>
  TcpLayerTopOwedHeadUnsentSyn.owedReplies_head_synAck_of_iss_none_le hvu hne n (Nat.le_of_lt hn)
    (Or.inl hn)

section liveTw
variable {B E : Type}
variable (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
variable (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

theorem TwPreserved.trans {r0 r1 r2 : conn.Conn B E} {now1 : U64}
    (h1 : TwPreserved r0 r1 now1) (h2 : TwPreserved r1 r2 now1) :
    TwPreserved r0 r2 now1 :=
  { state := h2.state, now := h2.now,
    reports := h2.reports.trans h1.reports,
    generation := h2.generation.trans h1.generation,
    bound := h2.bound.trans h1.bound,
    ends := h2.ends.trans h1.ends,
    send := h2.send.trans h1.send,
    recv := h2.recv.trans h1.recv,
    ts_recent := h2.ts_recent.trans h1.ts_recent,
    recv_cold := h2.recv_cold.trans h1.recv_cold,
    agreed := h2.agreed.trans h1.agreed,
    tos := h2.tos.trans h1.tos,
    hop_limit := h2.hop_limit.trans h1.hop_limit,
    nagle := h2.nagle.trans h1.nagle,
    retrans := h2.retrans.trans h1.retrans,
    user_timeout_ms := h2.user_timeout_ms.trans h1.user_timeout_ms,
    keep_alive_ms := h2.keep_alive_ms.trans h1.keep_alive_ms,
    cc := h2.cc.trans h1.cc,
    opened := h2.opened.trans h1.opened,
    reopen := h2.reopen.trans h1.reopen,
    time_wait := h2.time_wait.trans h1.time_wait,
    sacked := h2.sacked.trans h1.sacked,
    idle := h2.idle.trans h1.idle,
    ack_delay_ms := h2.ack_delay_ms.trans h1.ack_delay_ms,
    challenge := h2.challenge.trans h1.challenge,
    rtt := h2.rtt.trans h1.rtt,
    rtt_config := h2.rtt_config.trans h1.rtt_config,
    congestion := h2.congestion.trans h1.congestion,
    karn := h2.karn.trans h1.karn,
    send_cold := h2.send_cold.trans h1.send_cold,
    last_ack_sent := h2.last_ack_sent.trans h1.last_ack_sent,
    tx_base_sum := h2.tx_base_sum.trans h1.tx_base_sum,
    tx_max_len := h2.tx_max_len.trans h1.tx_max_len,
    reset := h2.reset.trans h1.reset,
    ecn_enabled := h2.ecn_enabled.trans h1.ecn_enabled,
    ecn_ece := h2.ecn_ece.trans h1.ecn_ece,
    ecn_cwr := h2.ecn_cwr.trans h1.ecn_cwr,
    ecn_red := h2.ecn_red.trans h1.ecn_red,
    has_rx_ack_window := h2.has_rx_ack_window.trans h1.has_rx_ack_window,
    last_rx_ack_window := h2.last_rx_ack_window.trans h1.last_rx_ack_window,
    probe_answered := h2.probe_answered.trans h1.probe_answered,
    ack_inactive := h2.ack_inactive.trans h1.ack_inactive,
    settings := h2.settings.trans h1.settings,
    send_buffer := h2.send_buffer.trans h1.send_buffer,
    recv_buffer := h2.recv_buffer.trans h1.recv_buffer,
    early := h2.early.trans h1.early,
    tw_at_far := h2.tw_at_far.trans h1.tw_at_far
    probes_le := h2.probes_le.trans h1.probes_le
    outstanding_since := h2.outstanding_since.trans h1.outstanding_since,
    probe_clear := fun clear => h2.probe_clear (h1.probe_clear clear),
    last_send := h2.last_send.trans h1.last_send, isn := h2.isn.trans h1.isn,
    resend := h2.resend.trans h1.resend,
    cold_limited := h2.cold_limited.trans h1.cold_limited,
    next_rtt_config := h2.next_rtt_config.trans h1.next_rtt_config,
    orphaned := h2.orphaned.trans h1.orphaned,
    listener_port := h2.listener_port.trans h1.listener_port }

theorem tick_timeWait_live_spec (c : conn.Conn B E) (now1 : U64)
    (htw : c.incarnation.state = conn.State.TimeWait)
    (hnot_tw : isTimeWaitDue c now1 = false)
    (hnot_idle : ¬ (c.incarnation.timers.idle.val < seq.FAR.val ∧ c.incarnation.timers.idle.val ≤ now1.val))
    (hidle_ut : c.incarnation.timers.idle = c.incarnation.user_timeout_at)
    (hka_far : c.incarnation.keep_alive_at = seq.FAR)
    (hUnarmed : c.incarnation.timers.retransmit = seq.FAR) :
    ∃ c1, output.Conn.tick iR iM eR eM { c with now := now1 } now1 = ok c1 ∧
      TwPreserved c c1 now1 ∧
      c1.incarnation.keep_alive_at = seq.FAR ∧
      c1.incarnation.user_timeout_at = c.incarnation.user_timeout_at ∧
      c1.incarnation.timers.idle = c.incarnation.timers.idle ∧
      isTimeWaitDue c1 now1 = false ∧
      ¬ (c1.incarnation.timers.idle.val < seq.FAR.val ∧ c1.incarnation.timers.idle.val ≤ now1.val) ∧
      (c.incarnation.timers.retransmit = seq.FAR → c1.incarnation.timers.retransmit = seq.FAR) ∧
      (c1.incarnation.timers.retransmit.val < seq.FAR.val ∧
        c1.incarnation.timers.retransmit.val ≤ now1.val → c1.incarnation.ecn.timer_hold = true) := by
  have hclock : TcpEffect.tickClock { c with now := now1 } now1 = now1 := by
    unfold TcpEffect.tickClock
    have hngt : ¬ (now1 > now1) := by intro h; have : now1.val < now1.val := h; omega
    simp [hngt]
  have hclocked : TcpEffect.tickClocked { c with now := now1 } now1 = { c with now := now1 } := by
    simp [TcpEffect.tickClocked, hclock]
  have htw_due : conn.Conn.time_wait_due iR iM eR eM
      (TcpEffect.tickClocked { c with now := now1 } now1) now1 = ok false := by
    rw [hclocked, time_wait_due_spec]
    exact congrArg ok hnot_tw
  by_cases hwake : c.incarnation.timers.wake.val < seq.FAR.val ∧ c.incarnation.timers.wake.val ≤ now1.val
  · set s2 : conn.Conn B E := { c with owes := true, now := now1 } with hs2def
    have howed : TcpEffect.tickOwedRow { c with now := now1 } now1 = s2 := by
      simp [TcpEffect.tickOwedRow, hclock, s2]
    have hnot_ut : ¬ (c.incarnation.user_timeout_at.val < seq.FAR.val ∧ c.incarnation.user_timeout_at.val ≤ now1.val) := by
      rwa [← hidle_ut]
    have hidle_due : alive.Conn.idle_due iR iM eR eM (TcpEffect.tickOwedRow { c with now := now1 } now1) now1 =
        ok (false, s2) := by
      rw [howed]
      obtain ⟨gap, gapCall, -⟩ :=
        TcpLayerTopTimersTickRow.seq_sub0_spec now1 c.incarnation.outstanding_since
      have htw2 : s2.incarnation.state = .TimeWait := htw
      exact TcpEffect.idle_due_quiet_eq iR iM eR eM _ now1 gap gapCall
        (by rw [TcpLayerTier1.reached_eq_set_first, decide_eq_false hnot_ut])
        (by rw [TcpLayerTier1.reached_eq_set_first, decide_eq_false hnot_idle])
        (fun far => by have active := far.active; simp [TcpEffect.inactive, htw2] at active)
    have noRetry : ¬ (c.incarnation.timers.retransmit.val < seq.FAR.val ∧
        c.incarnation.timers.retransmit.val ≤ now1.val) := by
      rw [hUnarmed]
      exact fun due => Nat.lt_irrefl _ due.1
    have hNotRto : seq.reached s2.incarnation.timers.retransmit now1 = ok false := by
      rw [TcpLayerTier1.reached_eq_set_first, decide_eq_false noRetry]
    have htp2 : TwPreserved c s2 now1 :=
      ⟨htw, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Iff.rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_refl _, rfl, id, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    set ackDue := decide (s2.incarnation.timers.ack.val < seq.FAR.val ∧ s2.incarnation.timers.ack.val ≤ now1.val)
    have hack_due : seq.reached s2.incarnation.timers.ack now1 = ok ackDue := by
      rw [TcpLayerTier1.reached_eq_set_first]
    set persistDue := decide (s2.incarnation.timers.persist.val < seq.FAR.val ∧ s2.incarnation.timers.persist.val ≤ now1.val)
    have hpersist_due : seq.reached s2.incarnation.timers.persist now1 = ok persistDue := by
      rw [TcpLayerTier1.reached_eq_set_first]
    have hunsent : ∃ u : U64, conn.Conn.unsent iR iM eR eM (TcpEffect.tickAcked s2 ackDue) = ok u := by
      simp only [conn.Conn.unsent_eq, TcpEffect.sub0_eq, bind_ok, lift]
      exact ⟨_, rfl⟩
    obtain ⟨u, hu⟩ := hunsent
    obtain ⟨w, hw, _⟩ := TcpEffect.settle_exists
      { s2.incarnation.timers with
        persist := TcpEffect.tickPersistTimer s2 persistDue u,
        ack := TcpEffect.tickAckTimer s2 ackDue }
    have htick : output.Conn.tick iR iM eR eM { c with now := now1 } now1 =
        ok (TcpEffect.tickTailRow s2 ackDue
          { s2.incarnation.timers with
            persist := TcpEffect.tickPersistTimer s2 persistDue u,
            ack := TcpEffect.tickAckTimer s2 ackDue,
            wake := w }) :=
      (TcpEffect.tick_effect iR iM eR eM { c with now := now1 } now1 _).mpr
        (.timers htw_due (TcpEffect.tickWakeDue_iff.mpr (Or.inl ⟨hwake.2, hwake.1⟩))
          (by simp [TcpEffect.isFinWait2Due, TcpEffect.finWait2State, htw]) hidle_due (.not_due hNotRto)
          (.mk hack_due hpersist_due hu hw))
    refine ⟨_, htick,
      ⟨htw, htp2.now, htp2.reports, htp2.generation, htp2.bound, htp2.ends, htp2.send, htp2.recv,
       htp2.ts_recent, htp2.recv_cold, htp2.agreed, htp2.tos, htp2.hop_limit, htp2.nagle,
       htp2.retrans, htp2.user_timeout_ms, htp2.keep_alive_ms, htp2.cc, htp2.opened, htp2.reopen,
       htp2.time_wait, htp2.sacked, htp2.idle, htp2.ack_delay_ms, htp2.challenge, htp2.rtt,
       htp2.rtt_config, htp2.congestion, htp2.karn, htp2.send_cold, htp2.last_ack_sent,
       htp2.tx_base_sum, htp2.tx_max_len, htp2.reset, htp2.ecn_enabled, htp2.ecn_ece,
       htp2.ecn_cwr, htp2.ecn_red, htp2.has_rx_ack_window, htp2.last_rx_ack_window,
       htp2.probe_answered, ?_, htp2.settings, htp2.send_buffer, htp2.recv_buffer, htp2.early,
       htp2.tw_at_far, htp2.probes_le, htp2.outstanding_since, htp2.probe_clear, htp2.last_send, htp2.isn, htp2.resend, htp2.cold_limited, htp2.next_rtt_config, htp2.orphaned, htp2.listener_port⟩,
      hka_far, rfl, rfl, ?_, hnot_idle, id, fun due => (noRetry due).elim⟩
    · exact (tickAck_inactive s2.incarnation.ack_owed s2.incarnation.timers.ack now1).trans htp2.ack_inactive
    · unfold isTimeWaitDue TcpEffect.tickTailRow at *
      dsimp only [s2, conn.Conn.state, conn.Conn.timers, conn.Conn.tw_at_far] at *
      rw [htw] at hnot_tw ⊢
      exact hnot_tw
  · have hwake_not_due : TcpEffect.tickWakeDue { c with now := now1 } now1 = false := by
      apply Bool.eq_false_iff.mpr
      intro due
      rcases TcpEffect.tickWakeDue_iff.mp due with finite | ⟨atFar, exactEnd⟩
      · exact hwake ⟨finite.2, finite.1⟩
      · simp [isTimeWaitDue, htw, atFar, show c.tw_at_far = true from exactEnd] at hnot_tw
    have htick : output.Conn.tick iR iM eR eM { c with now := now1 } now1 = ok { c with now := now1 } := by
      simpa only [hclocked] using
        (TcpEffect.tick_effect iR iM eR eM { c with now := now1 } now1 _).mpr
          (.quiet htw_due hwake_not_due)
    exact ⟨{ c with now := now1 }, htick, ⟨htw, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Iff.rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_refl _, rfl, id, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hka_far, rfl, rfl, hnot_tw, hnot_idle, id,
      fun due => (Nat.lt_irrefl _ (hUnarmed ▸ due.1)).elim⟩

end liveTw

variable {M Bf Rn Rw Ow : Type}

/-- `Tcp.tick_row_for_take` on a live `TimeWait` row (`isTimeWaitDue = false`,
`timers.idle` not due, `send.una = send.max`, `keep_alive_at = FAR`) returns
`(false, { s with rows := rows1 })` updating only slot `at_` to `row1`. -/
theorem tick_row_for_take_timeWait_live_spec
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (s : Tcp M Bf Rn Rw Ow) (at_ : Usize) (row : conn.Conn Bf Rn) (now1 : U64)
    (hrow : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ = ok (some row))
    (htw : row.incarnation.state = conn.State.TimeWait)
    (hnow : row.now.val ≤ now1.val)
    (hnot_tw : isTimeWaitDue row now1 = false)
    (hnot_idle : ¬ (row.incarnation.timers.idle.val < seq.FAR.val ∧ row.incarnation.timers.idle.val ≤ now1.val))
    (hidle_ut : row.incarnation.timers.idle = row.incarnation.user_timeout_at)
    (hka_far : row.incarnation.keep_alive_at = seq.FAR)
    (hUnarmed : row.incarnation.timers.retransmit = seq.FAR)
    (hrep_sound : row.reports.pending = true → s.reports_owed = true)
    (hadv_sound : row.retrans.negative_advice_owed = true → s.advice_owed = true) :
    ∃ row1 rows1,
      Tcp.tick_row_for_take mem s at_ now1 = ok (false, { s with rows := rows1 }) ∧
      TwPreserved row row1 now1 ∧
      row1.keep_alive_at = seq.FAR ∧
      row1.user_timeout_at = row.incarnation.user_timeout_at ∧
      row1.timers.idle = row.incarnation.timers.idle ∧
      isTimeWaitDue row1 now1 = false ∧
      ¬ (row1.timers.idle.val < seq.FAR.val ∧ row1.timers.idle.val ≤ now1.val) ∧
      (row.incarnation.timers.retransmit = seq.FAR → row1.incarnation.timers.retransmit = seq.FAR) ∧
      (row1.incarnation.timers.retransmit.val < seq.FAR.val ∧
        row1.incarnation.timers.retransmit.val ≤ now1.val → row1.incarnation.ecn.timer_hold = true) ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count rows1 =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rows1 at_ = ok (some row1) ∧
      (∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rows1 j =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j) ∧
      ∃ back, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows at_ = ok (some row, back) ∧
        rows1 = back (some row1) ∧
        TcpLayerTickRowForTake.TickRun mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst row now1 row1 := by
  obtain ⟨o, back, ho, hrm⟩ := laws.rows.1 s.rows at_
  rw [hrow] at ho; obtain rfl := Result.ok_injective ho
  have hupd := laws.rows.2.1 s.rows at_ row back hrm
  have htw_far_f := timeWaitFarGuard_false htw hnot_tw
  have clock : (if now1 > row.now then now1 else row.now) = now1 := by
    by_cases later : now1 > row.now
    · simp [later]
    · have upper : now1.val ≤ row.now.val := Nat.le_of_not_gt later
      have equal : row.now = now1 := UScalar.eq_of_val_eq (Nat.le_antisymm hnow upper)
      simp [later, equal]
  have notFar : ¬ (now1 = seq.FAR ∧ row.incarnation.tw_at_far = true) := by
    intro late
    have far : row.tw_at_far = true := late.2
    simp [late.1, far] at htw_far_f
  have hrow1 : ∃ row1,
      TcpLayerTickRowForTake.TickRun mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row now1 row1 ∧
      TwPreserved row row1 now1 ∧
      row1.keep_alive_at = seq.FAR ∧
      row1.user_timeout_at = row.incarnation.user_timeout_at ∧
      row1.timers.idle = row.incarnation.timers.idle ∧
      isTimeWaitDue row1 now1 = false ∧
      ¬ (row1.timers.idle.val < seq.FAR.val ∧ row1.timers.idle.val ≤ now1.val) ∧
      (row.incarnation.timers.retransmit = seq.FAR → row1.incarnation.timers.retransmit = seq.FAR) ∧
      (row1.incarnation.timers.retransmit.val < seq.FAR.val ∧
        row1.incarnation.timers.retransmit.val ≤ now1.val → row1.incarnation.ecn.timer_hold = true) := by
    by_cases hw : row.incarnation.timers.wake.val ≤ now1.val ∧
        row.incarnation.timers.wake.val < seq.FAR.val
    · obtain ⟨row1, hr1, rest⟩ := tick_timeWait_live_spec
        mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst
        row now1 htw hnot_tw hnot_idle hidle_ut hka_far hUnarmed
      refine ⟨row1, ?_, rest⟩
      rw [TcpLayerTickRowForTake.tickRun_due _ _ _ _ row now1 row1 (Or.inl hw), clock]
      exact hr1
    · have quiet := TcpLayerTickRowForTake.tickRun_quiet
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        row now1 hw notFar
      rw [clock] at quiet
      exact ⟨{ row with now := now1 }, quiet, ⟨htw, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Iff.rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_refl _, rfl, id, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hka_far, rfl, rfl, hnot_tw, hnot_idle, id,
      fun due => (Nat.lt_irrefl _ (hUnarmed ▸ due.1)).elim⟩
  obtain ⟨row1, run, htp1, hka1, hut1, hid1, hntw1, hnidl1, farRto, heldRto⟩ := hrow1
  obtain ⟨hcnt1, hrow_upd1⟩ := hupd row1
  have hrep_eq : row1.reports.pending = row.reports.pending := by rw [htp1.reports]
  have hadv_eq : row1.incarnation.retrans.negative_advice_owed = row.incarnation.retrans.negative_advice_owed :=
    congrArg conn.RetransLimits.negative_advice_owed htp1.retrans
  have hState : row1.incarnation.state = .TimeWait := htp1.state
  refine ⟨row1, back (some row1), ?_, htp1, hka1, hut1, hid1, hntw1, hnidl1, farRto, heldRto,
    hcnt1, by simpa using hrow_upd1 at_, (fun j hj => by simpa [hj] using hrow_upd1 j),
    back, hrm, rfl, run⟩
  rw [TcpLayerTickRowForTake.tick_row_for_take_spec mem s at_ now1 row row1 back hrm run,
    TcpLayerTickRowForTake.raiseFlags_of_raised row1 { s with rows := back (some row1) }
      (fun h => hrep_sound (hrep_eq ▸ h)) (fun h => hadv_sound (hadv_eq ▸ h)), hState]
  rfl

#print axioms TcpLayerTopCloseArriveCommon.decode_received_ok_spec_facts
#print axioms TcpLayerTopCloseArriveCommon.below_transport_exact
#print axioms TcpLayerTopCloseArriveCommon.tick_row_for_take_timeWait_live_spec

end TcpLayerTopCloseArriveCommon

namespace TcpLayerTopCloseArrivalRoute

open TcpLayerTopCloseArriveCommon
open TcpLayerTopHandshakeArriveBase (arrive_transport_setup arrive_transport_group)

variable {M Bf Rn Rw Ow : Type}

/-- The native transport selection and the history of its active slot. -/
structure SelectedCloseArrival
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (config : memory.Config) (key : Array U8 32#usize)
    (s : Tcp M Bf Rn Rw Ow) (l : List (CallsEv Msg))
    (b : Bl) (i : Usize) (row : conn.Conn Bf Rn) (hasFin : Bool) : Prop where
  target : TargetsRow mem s b i row hasFin
  active : ∃ (cs : Nat → List (Inc Msg)) (inc : Inc Msg),
    HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs ∧
    RowsInv mem laws config key s cs l ∧
    NotBeforeInv mem laws s cs l ∧ DueInv mem laws s cs l ∧
    ActiveRowInc mem laws s cs l i row inc

variable {M Bf Rn Rw Ow : Type}

theorem selectedCloseArrival
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {b : Bl} {i : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool}
    (rel : TcpTopRel mem laws config key s l h) (target : TargetsRow mem s b i row hasFin)
    (four : HasFourTuple row.state) : SelectedCloseArrival mem laws config key s l b i row hasFin := by
  have selected : SlotSome mem s i row := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, slot, _⟩ := target
    exact slot
  obtain ⟨cs, reads, rows, notBefore, due⟩ := rel.witness
  have wf := rows.slot_wf i row selected
  obtain ⟨inc, last, matched, _⟩ := (wf.connected four).matched
  have live : row.state ≠ .Closed := by
    intro closed
    rw [closed] at four
    exact four
  exact ⟨target, cs, inc, reads, rows, notBefore, due, selected, live, last, matched⟩

/-- A selected close arrival uses the decoded group verdict before touching a row: either
the destination is unicast, or the arrival is the group discard, with the facts
`arrive_transport_group` reads. -/
theorem arrive_close_transport_cases
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} {P : Prop}
    (now : U64) (b : Bl)
    (rel : TcpTopRel mem laws config key s l h) (phase : IsPhase3Arrival mem s b)
    (unicast : DestinationUnicast b → P)
    (onGroup : ∀ (eff : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
      (src dst : fictionet_core.addresses.Address) (net : fictionet_proto_tcp.segment.Network)
      (bytes : Slice U8) (input : SegmentIn) (seg : TcpProtoSpec.Segment),
      b = .Upward (.Transport proto dg) →
      eff.val = max s.clock.val (callTime now) →
      (∀ e ∈ toHostLog l, ∀ t, e.time = some t →
        t ≤ (tcpHostForm config.receive_bytes key).clock l now) →
      (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) =
        ok (.Done, { s with clock := eff }) →
      input.facts.broadcastDestination = true →
      input.bytes = tcpOcts bytes.val →
      input.ip.localAddress = tcpToAddr dst →
      (∀ sp dp : UInt16, HostForm.network ⟨⟨tcpToAddr dst, dp⟩, ⟨tcpToAddr src, sp⟩⟩ =
        some (TcpLayerTopHandshakeArriveBase.netSwap (TcpSegmentRfc.netOf net))) →
      tcpReading.below (Machines.Calls.downs h) (.record (.Upward (.Transport proto dg))) =
        .host (.segment (tcpToAddr src) (tcpToAddr dst) input) →
      Received (TcpSegmentRfc.netOf net) (tcpOcts bytes.val) (.accept seg) → P) :
    P := by
  obtain ⟨i, row, hasFin, target, _⟩ := phase
  obtain ⟨proto, dg, src, dst, net, bytes, decoded, sy, hb, addresses, network, datagram, decode,
    _, _, _, _, _⟩ := target
  subst b
  obtain ⟨src', dst', net', bytes', _, _, input, addresses', network', datagram',
    _, _, inputBytes, inputLocal, broadcast, _, pairNet, below, clockOnly, _⟩ :=
      arrive_transport_setup mem proto dg h
  rw [addresses] at addresses'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective addresses')
  rw [network] at network'
  obtain rfl := Option.some.inj (Result.ok_injective network')
  rw [datagram] at datagram'
  obtain rfl := Result.ok_injective datagram'
  cases group : input.facts.broadcastDestination with
  | true =>
      obtain ⟨eff, clock, effVal, _, _⟩ := TcpLayerStepClock.step_clock_spec mem s now
      have hostTime : ∀ event ∈ toHostLog l, ∀ time, event.time = some time →
          time ≤ (tcpHostForm config.receive_bytes key).clock l now := by
        intro event member time recorded
        have before := rel.clock_inv.host_time_le event member time recorded
        rw [rel.clock_inv.clock_eq] at before
        exact Nat.le_trans before (Nat.le_max_right _ _)
      obtain ⟨seg, wire, _⟩ := TcpLayerCalls.decode_received_rfc_detailed net bytes (.Ok decoded) decode
      have received : Received (TcpSegmentRfc.netOf net) (tcpOcts bytes.val) (.accept seg) := by
        cases net <;> exact wire
      exact onGroup eff proto dg src dst net bytes input seg rfl effVal hostTime
        (clockOnly s now eff group clock) group inputBytes inputLocal pairNet below received
  | false =>
      apply unicast
      intro p d s' d' n' transport readAddr readNetwork
      cases transport
      rw [addresses] at readAddr
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective readAddr)
      rw [network] at readNetwork
      obtain rfl := Option.some.inj (Result.ok_injective readNetwork)
      exact broadcast.symm.trans group

/-- A selected close arrival uses the decoded group verdict before touching a row. -/
theorem arrive_close_transport
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (b : Bl)
    (rel : TcpTopRel mem laws config key s l h) (phase : IsPhase3Arrival mem s b)
    (unicast : DestinationUnicast b → ArriveObl mem laws config key s l h now b) :
    ArriveObl mem laws config key s l h now b :=
  arrive_close_transport_cases now b rel phase unicast
    fun eff proto dg src dst net bytes input seg routed effVal hostTime arrived group inputBytes
      inputLocal pairNet below received => by
      subst routed
      exact arrive_transport_group now eff proto dg src dst net bytes input seg rel effVal
        hostTime arrived group inputBytes inputLocal pairNet below received

end TcpLayerTopCloseArrivalRoute
