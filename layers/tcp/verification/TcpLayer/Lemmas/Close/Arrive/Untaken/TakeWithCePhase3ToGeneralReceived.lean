import TcpSegmentRfc
import FictionetLayerTcp
import TcpLayer.Effect.Tcp.TakeGeneralLooked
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
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Calls.TakeSegSpec
import TcpLayer.Lemmas.Close.Arrive.Untaken.Be32HdrPortsFlags
import TcpLayer.Lemmas.Handshake.Arrive.Base.TakesArriveOfTakeWithCe
import TcpLayer.Lemmas.Host.SendOfOwedOk
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Tcp.TakeGeneral
import TcpLayer.Effect.Arrive.Constants
import TcpLayer.Effect.Tcp.TakeWithCe
import TcpLayer.Effect.Seq.Reached
import DatagramsInterface.Effect.DatagramAddresses
import DatagramsInterface.Lemmas.Read
import TcpLayer.Effect.Seq.Wire
import TcpLayer.Effect.Tcp.NetworkOf
import TcpLayer.Effect.Tcp.Take
import TcpLayer.Lemmas.Flow.TakeByFindFor
import TcpLayer.Effect.Tcp.TakePredictedStateAckDue

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseArriveUntaken

open TcpLayerScoreboard (ok_of_spec ok_inj bind_ok_inv)

theorem dg_addresses_ok (d : fictionet_interface_datagrams.Datagram (Slice U8)) :
    ∃ src dst net,
      fictionet_interface_datagrams.DatagramSharedASliceU8.addresses d = ok (src, dst) ∧
      network_of src dst = ok (some net) ∧
      toAddr src = (if decide ((d.packet.val.headD 0#u8).val / 16 = 6) then
          AddressesRoutes.Address.v6 (BitVec.ofNat 128 (BitVec.fromBEBytes
            (if 24 ≤ d.packet.val.length then ((d.packet.val.drop 8).take 16).map UScalar.bv
             else List.replicate 16 0#8)).toNat)
        else
          AddressesRoutes.Address.v4 (BitVec.ofNat 32 (BitVec.fromBEBytes
            (if 16 ≤ d.packet.val.length then ((d.packet.val.drop 12).take 4).map UScalar.bv
             else List.replicate 4 0#8)).toNat)) ∧
      toAddr dst = (if decide ((d.packet.val.headD 0#u8).val / 16 = 6) then
          AddressesRoutes.Address.v6 (BitVec.ofNat 128 (BitVec.fromBEBytes
            (if 40 ≤ d.packet.val.length then ((d.packet.val.drop 24).take 16).map UScalar.bv
             else List.replicate 16 0#8)).toNat)
        else
          AddressesRoutes.Address.v4 (BitVec.ofNat 32 (BitVec.fromBEBytes
            (if 20 ≤ d.packet.val.length then ((d.packet.val.drop 16).take 4).map UScalar.bv
             else List.replicate 4 0#8)).toNat)) ∧
      ((∃ a b, src = .V4 a ∧ dst = .V4 b ∧
          net = .V4 (core.num.U32.from_be_bytes a) (core.num.U32.from_be_bytes b)) ∨
       (∃ a b, src = .V6 a ∧ dst = .V6 b ∧
          net = .V6 (core.num.U128.from_be_bytes a) (core.num.U128.from_be_bytes b))) := by
  have h40 := usize_max_ge_40
  have hzero_map : ∀ k, (List.replicate k (0#u8 : U8)).map UScalar.bv = List.replicate k 0#8 := by
    intro k; simp [List.map_replicate]
  by_cases hdiv6 : (d.packet.val.headD 0#u8).val / 16 = 6
  · have hflag : fictionet_interface_datagrams.DatagramSharedASliceU8.has_ipv6_header d = ok true := by
      rw [DatagramsEffect.datagram_has_ipv6_header_eq]
      simp only [DatagramsEffect.datagramIsIpv6, hdiv6, decide_true]
    obtain ⟨a, ha_run, hav⟩ := DatagramsInterface.sixteen_run_val d.packet 8#usize (by simp; omega)
    obtain ⟨a1, ha1_run, ha1v⟩ := DatagramsInterface.sixteen_run_val d.packet 24#usize (by simp; omega)
    refine ⟨.V6 a, .V6 a1, .V6 (core.num.U128.from_be_bytes a) (core.num.U128.from_be_bytes a1),
      DatagramsEffect.datagram_addresses_of_run (.v6 hflag ha_run ha1_run),
      by simp [TcpEffect.network_of_eq, lift], ?_, ?_, Or.inr ⟨a, a1, rfl, rfl, rfl⟩⟩
    · simp only [hdiv6, decide_true, ↓reduceIte]
      have hmap : a.val.map UScalar.bv =
          if 24 ≤ d.packet.val.length then ((d.packet.val.drop 8).take 16).map UScalar.bv
          else List.replicate 16 0#8 := by
        rw [hav]; by_cases hlen : 24 ≤ d.packet.val.length <;> simp [hlen, hzero_map, Slice.length]
      simp only [toAddr, u128_from_be_bv]
      exact congrArg (fun x => AddressesRoutes.Address.v6 (BitVec.ofNat 128 (BitVec.fromBEBytes x).toNat)) hmap
    · simp only [hdiv6, decide_true, ↓reduceIte]
      have hmap : a1.val.map UScalar.bv =
          if 40 ≤ d.packet.val.length then ((d.packet.val.drop 24).take 16).map UScalar.bv
          else List.replicate 16 0#8 := by
        rw [ha1v]; by_cases hlen : 40 ≤ d.packet.val.length <;> simp [hlen, hzero_map, Slice.length]
      simp only [toAddr, u128_from_be_bv]
      exact congrArg (fun x => AddressesRoutes.Address.v6 (BitVec.ofNat 128 (BitVec.fromBEBytes x).toNat)) hmap
  · have hflag : fictionet_interface_datagrams.DatagramSharedASliceU8.has_ipv6_header d = ok false := by
      rw [DatagramsEffect.datagram_has_ipv6_header_eq]
      simp only [DatagramsEffect.datagramIsIpv6, hdiv6, decide_false]
    obtain ⟨a, ha_run, hav⟩ := DatagramsInterface.four_run_val d.packet 12#usize (by simp; omega)
    obtain ⟨a1, ha1_run, ha1v⟩ := DatagramsInterface.four_run_val d.packet 16#usize (by simp; omega)
    refine ⟨.V4 a, .V4 a1, .V4 (core.num.U32.from_be_bytes a) (core.num.U32.from_be_bytes a1),
      DatagramsEffect.datagram_addresses_of_run (.v4 hflag ha_run ha1_run),
      by simp [TcpEffect.network_of_eq, lift], ?_, ?_, Or.inl ⟨a, a1, rfl, rfl, rfl⟩⟩
    · simp only [hdiv6, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hmap : a.val.map UScalar.bv =
          if 16 ≤ d.packet.val.length then ((d.packet.val.drop 12).take 4).map UScalar.bv
          else List.replicate 4 0#8 := by
        rw [hav]; by_cases hlen : 16 ≤ d.packet.val.length <;> simp [hlen, hzero_map, Slice.length]
      simp only [toAddr, u32_from_be_bv]
      exact congrArg (fun x => AddressesRoutes.Address.v4 (BitVec.ofNat 32 (BitVec.fromBEBytes x).toNat)) hmap
    · simp only [hdiv6, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hmap : a1.val.map UScalar.bv =
          if 20 ≤ d.packet.val.length then ((d.packet.val.drop 16).take 4).map UScalar.bv
          else List.replicate 4 0#8 := by
        rw [ha1v]; by_cases hlen : 20 ≤ d.packet.val.length <;> simp [hlen, hzero_map, Slice.length]
      simp only [toAddr, u32_from_be_bv]
      exact congrArg (fun x => AddressesRoutes.Address.v4 (BitVec.ofNat 32 (BitVec.fromBEBytes x).toNat)) hmap

theorem accepted_syn_transport_unicast
    (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (net : fictionet_proto_tcp.segment.Network) (flags : U8) (segment : TcpProtoSpec.Segment)
    (sy : Syns) (readSyns : syns_of dg = ok sy) (kept : syn_ignored flags sy net = ok false)
    (readFlags : segment.header.flags = TcpProtoSpec.Flags.ofNat flags.val)
    (syn : segment.header.flags.syn = true) :
    (dg.directed_broadcast || (match dg.link with | .Unicast => false | _ => true) ||
      (netSwap (TcpSegmentRfc.netOf net)).localGroup) = false := by
  obtain ⟨actual, mode, observed⟩ := TcpLayerHost.syn_ignored_rfc dg net flags segment readFlags
  rw [readSyns] at mode
  obtain rfl := ok_inj mode
  rw [kept] at observed
  have accepted := (ok_inj observed).symm
  unfold TcpProtoSpec.discardsSyn at accepted
  rw [syn, Bool.true_and, Bool.or_eq_false_iff, Bool.or_eq_false_iff] at accepted
  cases net <;> exact accepted.1.1

theorem below_transport_eq (h : List LayerEv) (proto : U8)
    (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    {src dst : fictionet_core.addresses.Address} {net : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8}
    (haddr : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (hnet : network_of src dst = ok (some net))
    (hbytes : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes) :
    ∃ segIn : TcpProtoSpec.SegmentIn,
      tcpReading.below (downs h) (.record (.Upward (.Transport proto dg))) =
        .host (.segment (toAddr src) (toAddr dst) segIn) ∧
      segIn.bytes = tcpOcts bytes.val ∧
      ((∃ a b, src = .V4 a ∧ dst = .V4 b ∧
          net = .V4 (core.num.U32.from_be_bytes a) (core.num.U32.from_be_bytes b)) ∨
       (∃ a b, src = .V6 a ∧ dst = .V6 b ∧
          net = .V6 (core.num.U128.from_be_bytes a) (core.num.U128.from_be_bytes b))) := by
  obtain ⟨src0, dst0, net0, haddr0, hnet0, hsrc0, hdst0, hfam⟩ := dg_addresses_ok dg
  rw [haddr] at haddr0
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj haddr0)
  rw [hnet] at hnet0
  obtain rfl := Option.some.inj (ok_inj hnet0)
  obtain ⟨bytes0, hbytes0, hbytes_val⟩ := dg_datagram_ok dg
  rw [hbytes] at hbytes0
  obtain rfl := ok_inj hbytes0
  have hnet_match :
      (match toAddr src, toAddr dst with
       | .v4 s, .v4 d => TcpProtoSpec.Network.ipv4 d s
       | .v6 s, .v6 d => TcpProtoSpec.Network.ipv6 d s
       | _, _ => TcpProtoSpec.Network.ipv4 0#32 0#32) = netSwap (TcpSegmentRfc.netOf net) := by
    rcases hfam with ⟨a, b, rfl, rfl, rfl⟩ | ⟨a, b, rfl, rfl, rfl⟩ <;> rfl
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
          more := false
          ce :=
            if dg.packet.val.length < 2 then false
            else if (dg.packet.val.getD 0 0#u8).val / 16 = 6 then
              ((((dg.packet.val.getD 0 0#u8).val % 16 * 16 +
                (dg.packet.val.getD 1 0#u8).val / 16) % 4) == 3)
            else
              (((dg.packet.val.getD 1 0#u8).val % 4) == 3)
          returnRoute := none
          sourceUnspecified := unspecifiedSource (toAddr src) }
      ip := { localAddress := toAddr dst, ipOptions := [] } }
  refine ⟨segIn, ?_, rfl, hfam⟩
  unfold tcpReading
  dsimp only [segIn]
  simp only [← hsrc0, ← hdst0, hbytes_val]
  have hbv32 : ∀ x : U32, BitVec.ofNat 32 x.val = x.bv := fun x =>
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt x.hBounds)
  have hbv128 : ∀ x : U128, BitVec.ofNat 128 x.val = x.bv := fun x =>
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt x.hBounds)
  by_cases hc : dg.start.val ≤ dg.end.val ∧ dg.end.val ≤ dg.packet.val.length <;>
    simp only [hc, ↓reduceIte, tcpOcts] <;>
    (rcases hfam with ⟨a, b, rfl, rfl, rfl⟩ | ⟨a, b, rfl, rfl, rfl⟩ <;>
      (simp [toAddr, netSwap, TcpSegmentRfc.netOf, hbv32, hbv128]; try rfl))

theorem decode_received_ok_hdr_facts {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {decoded : fictionet_proto_tcp.segment.Decoded}
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded)) :
    20 ≤ bytes.length ∧
    bytes.length ≤ 65535 ∧
    5 ≤ decoded.fields.data_offset.val ∧
    4 * decoded.fields.data_offset.val ≤ bytes.length ∧
    TcpSegmentRfc.hdrOf decoded.fields = TcpProtoSpec.parseHeader (tcpOcts bytes.val) := by
  obtain ⟨r, hr, hpost⟩ := TcpLayerCalls.decode_received_total_rfc net bytes
  rw [hdec] at hr
  obtain rfl := ok_inj hr
  obtain ⟨seg, hrec, hhdr, -⟩ := hpost
  obtain ⟨h20, hmax, h5, h4do, -, hph, -, -⟩ := hrec
  change TcpProtoSpec.fixedHeaderLen ≤ (tcpOcts bytes.val).length at h20
  change (tcpOcts bytes.val).length ≤
    TcpProtoSpec.maxSegmentLen (TcpSegmentRfc.netOf net) at hmax
  change 5 ≤ (TcpProtoSpec.parseHeader (tcpOcts bytes.val)).dataOffset at h5
  change 4 * (TcpProtoSpec.parseHeader (tcpOcts bytes.val)).dataOffset ≤
    (tcpOcts bytes.val).length at h4do
  change seg.header = TcpProtoSpec.parseHeader (tcpOcts bytes.val) at hph
  have hlen : (tcpOcts bytes.val).length = bytes.length := by
    simp [tcpOcts, Slice.length]
  have maxBound : ∀ network : fictionet_proto_tcp.segment.Network,
      TcpProtoSpec.maxSegmentLen (TcpSegmentRfc.netOf network) ≤ 65535 := by
    intro network
    cases network <;> simp [TcpSegmentRfc.netOf, TcpProtoSpec.maxSegmentLen]
  have hmax_le := maxBound net
  have hhdr_eq : TcpSegmentRfc.hdrOf decoded.fields = TcpProtoSpec.parseHeader (tcpOcts bytes.val) := by
    rw [← hph, hhdr]; rfl
  have hdo_eq : decoded.fields.data_offset.val = (TcpProtoSpec.parseHeader (tcpOcts bytes.val)).dataOffset := by
    have := congrArg TcpProtoSpec.Header.dataOffset hhdr_eq
    simpa [TcpSegmentRfc.hdrOf] using this
  refine ⟨?_, ?_, ?_, ?_, hhdr_eq⟩
  · simp only [TcpProtoSpec.fixedHeaderLen, hlen] at h20; exact h20
  · rw [hlen] at hmax; omega
  · omega
  · rw [hlen] at h4do; omega

variable {M Bf Rn Rw Ow : Type}

/-- Same Phase-3 predicted path bypass as `take_with_ce_phase3_to_general`, accepting
`segment.decode_received` directly (matching `TcpLayerTopAssembly.TargetsRow` and
`Tcp.take_general`). -/
theorem take_with_ce_phase3_to_general_received
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (s : Tcp M Bf Rn Rw Ow) (net : fictionet_proto_tcp.segment.Network)
    (bytes : Slice U8) (syns : Syns) (ce : Bool) (now : U64)
    {decoded : fictionet_proto_tcp.segment.Decoded} {i : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool}
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hfind : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port = ok (some i))
    (hslot : SlotSome mem s i row)
    (hfin : hasFin = ((decoded.fields.flags.val &&& arrive.FIN.val) != 0))
    (hp3 : IsClosingState row.state ∨ (IsOpenDataState row.state ∧ hasFin = true))
    (hack_due : row.state = .Closing ∨ row.state = .LastAck →
      (decoded.fields.flags &&& ((((((arrive.SYN ||| arrive.RST) ||| arrive.FIN) ||| arrive.URG) |||
        arrive.ECE) ||| arrive.CWR) ||| arrive.ACK)) = arrive.ACK →
      row.timers.wake.val ≤ (if TcpLayerStepClock.clockAt now > s.clock then TcpLayerStepClock.clockAt now
        else s.clock).val ∧ row.timers.wake.val < seq.FAR.val)
    (one : ∀ sp dp, TcpLayerFlow.OneConnection mem s.rows net sp dp := by one_connection) :
    let now1 : U64 := if TcpLayerStepClock.clockAt now > s.clock then TcpLayerStepClock.clockAt now else s.clock
    let sClk : Tcp M Bf Rn Rw Ow := { s with clock := now1 }
    ∃ rows', SameRows mem rows' s.rows ∧
      Tcp.take_with_ce mem s net bytes syns ce now =
        Tcp.take_general mem { sClk with rows := rows' } net bytes syns ce now1 := by
  intro now1 sClk
  have hsc : Tcp.step_clock mem s now = ok (now1, sClk) := by
    rw [TcpLayerStepClock.step_clock_ite]
    by_cases hgt : TcpLayerStepClock.clockAt now > s.clock <;> simp [now1, sClk, hgt]
  have htg_idem : ∀ rows', SameRows mem rows' s.rows →
      Tcp.take_general mem { sClk with rows := rows' } net bytes syns ce now1 =
      Tcp.take_general mem { s with rows := rows' } net bytes syns ce now := by
    intro rows' _
    rw [TcpLayerTakeGeneral.take_general_step mem { s with rows := rows' }]; rfl
  rw [TcpLayerTakeWithCe.take_with_ce_eq]
  cases ce
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [TcpLayerFlow.take_by_find_for laws.rows (by obtain ⟨n, hn, -⟩ := hslot; exact ⟨n, hn⟩) net one
        bytes syns now, TcpLayerFlow.takeWith_of_clock _ hsc]
    simp only [TcpLayerFlow.takeAfterClock, TcpLayerFlow.scanPredicted]
    obtain ⟨h20, -, -, -, hph⟩ := decode_received_ok_hdr_facts hdec
    have hge20 : Slice.len bytes >= 20#usize := by
      show (20#usize).val ≤ (Slice.len bytes).val; rw [Slice.len_val]; simpa using h20
    simp only [hge20, ↓reduceIte]
    obtain ⟨w0, i1, i2, w3, i3, i4, i5, w1, w2, w4, hlen,
      hw0, hi1, hsp, hdp, hw1, hw2, hw3, hi3, hi4, hfl, hw4, hhlen, rfl, rfl⟩ :=
      be32_hdr_ports_flags bytes h20 decoded hph
    simp only [hw0, hi1, hsp, hdp, hw1, hw2, hw3, hi3, hi4, hfl, hw4, hhlen, lift, bind_ok]
    set mask : U8 := ((((((arrive.SYN ||| arrive.RST) ||| arrive.FIN) ||| arrive.URG) |||
      arrive.ECE) ||| arrive.CWR) ||| arrive.ACK)
    by_cases hfast : ((((UScalar.cast .Usize i3 = 5#usize) || (UScalar.cast .Usize i3 = 8#usize)) &&
        (hlen <= Slice.len bytes)) && ((decoded.fields.flags &&& mask) = arrive.ACK)) = true
    · simp only [hfast, ↓reduceIte]
      rcases hp3 with hcl | ⟨_, hfin_true⟩
      · have hfind1 : Tcp.find_for mem sClk net decoded.fields.source_port decoded.fields.destination_port = ok (some i) :=
          find_for_congr_ok mem (s2 := s) ⟨rfl, fun _ => rfl⟩ net _ _ hfind
        rw [hfind1, bind_ok]
        dsimp only
        obtain ⟨o, back, ho, hmut⟩ := (laws.rows).1 sClk.rows i
        obtain ⟨_, _, _, hrow⟩ := hslot
        have hrow1 : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row sClk.rows i = ok (some row) := hrow
        rw [hrow1] at ho; obtain rfl := ok_inj ho
        rw [TcpEffect.Tcp.take_predicted_eq, hmut, bind_ok]; simp only [uncurry_apply_pair]
        have hwire : ∃ w, seq.wire row.recv.next = ok w := by exact ⟨_, TcpEffect.wire_eq _⟩
        obtain ⟨wr, hwr⟩ := hwire
        have hreach : ∃ b, seq.reached row.timers.wake now1 = ok b := by
          exact TcpLayerTier1.reached_ok _ _
        obtain ⟨br, hbr⟩ := hreach
        have hsame_t : SameRows mem (back (some row)) s.rows := by
          obtain ⟨hcnt, hget⟩ := (laws.rows).2.1 sClk.rows i row back hmut row
          refine ⟨hcnt, fun j => ?_⟩
          rw [hget j]
          by_cases hji : j = i
          · subst hji; simp [hrow]
          · simp [hji, sClk]
        -- a pure ACK on a CLOSING or LAST-ACK row goes on to `take_predicted_state_ack`, which
        -- declines it when the row's timer is due (`hack_due`) and puts the row back
        have hfive_take : row.state = .Closing ∨ row.state = .LastAck →
            ∃ back2 : Option (conn.Conn Bf Rn) → Rw,
              SameRows mem (back2 (some row)) s.rows ∧
              Tcp.take_predicted_state_ack mem { sClk with rows := back (some row) } i bytes now1 =
                ok (none, { sClk with rows := back2 (some row) }) := by
          intro hfive
          have hflg : (decoded.fields.flags &&& mask) = arrive.ACK := by
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hfast; exact hfast.2
          have hdue := hack_due hfive hflg
          obtain ⟨hcnt', hrow'⟩ := (laws.rows).2.1 sClk.rows i row back hmut row
          obtain ⟨o2, back2, hrd2, hmut2⟩ := laws.rows.1 (back (some row)) i
          rw [hrow' i] at hrd2
          simp only [↓reduceIte] at hrd2
          obtain rfl := (ok_inj hrd2).symm
          obtain ⟨hcnt2, hget2⟩ := laws.rows.2.1 (back (some row)) i row back2 hmut2 row
          have hge' : ¬ (Slice.len bytes < fictionet_proto_tcp.segment.FIXED_LEN) := by
            unfold fictionet_proto_tcp.segment.FIXED_LEN; exact not_lt.mpr hge20
          refine ⟨back2, ⟨hcnt2.trans hcnt', fun j => ?_⟩,
            TcpLayerTakePredictedStateAckDeclined.take_predicted_state_ack_due mem _ i bytes now1
              row back2 w1 w2 w3 w4 i3 i4 hlen hge' hw1 hw2 hw3 hi3 hi4 hw4 hhlen hmut2
              (TcpLayerTier1.reached_true hdue.1 hdue.2)⟩
          rw [hget2 j, hrow' j]
          by_cases hji : j = i
          · subst hji; simp [hrow]
          · simp [hji, sClk]
        cases hs : row.state <;> simp only [IsClosingState, hs] at hcl
        case Closing | LastAck =>
          obtain ⟨back2, hsame2, htf⟩ := hfive_take (by simp [hs])
          refine ⟨back2 (some row), hsame2, ?_⟩
          cases hfn : row.send.fin <;> cases hid : row.idle <;>
            (simp only [hs, hfn, hid, bind_ok, uncurry_apply_pair, hwr, hbr,
              Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
             rw [← hs, ← hfn, ← hid, htf]
             simp only [bind_ok, uncurry_apply_pair])
        all_goals
          refine ⟨back (some row), hsame_t, ?_⟩
          cases hfn : row.send.fin <;> cases hid : row.idle <;>
            (simp only [hs, hfn, hid, bind_ok, uncurry_apply_pair, hwr, hbr,
              Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte];
             rw [← hs, ← hfn, ← hid])
      · exfalso
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hfast
        have hfl_eq := hfast.2
        have hfin_bit : (decoded.fields.flags.val &&& arrive.FIN.val) ≠ 0 := by
          rw [hfin_true] at hfin; simpa [bne_iff_ne] using hfin.symm
        have h1 : ((decoded.fields.flags &&& mask) &&& arrive.FIN).val = (arrive.ACK &&& arrive.FIN).val := by
          rw [hfl_eq]
        have h2 : (arrive.ACK &&& arrive.FIN).val = 0 := by rewrite [arrive.ACK_eq, arrive.FIN_eq]; decide
        have h3 : (mask &&& arrive.FIN).val = arrive.FIN.val := by
          (unfold mask; rewrite [arrive.SYN_eq, arrive.RST_eq, arrive.FIN_eq, arrive.URG_eq, arrive.ECE_eq, arrive.CWR_eq, arrive.ACK_eq]); decide
        have h4 : ((decoded.fields.flags &&& mask) &&& arrive.FIN).val =
            (decoded.fields.flags.val &&& arrive.FIN.val) := by
          have ha1 : ((decoded.fields.flags &&& mask) &&& arrive.FIN).val =
              (decoded.fields.flags &&& mask).val &&& arrive.FIN.val :=
            BitVec.toNat_and (decoded.fields.flags &&& mask).bv arrive.FIN.bv
          have ha2 : (decoded.fields.flags &&& mask).val = decoded.fields.flags.val &&& mask.val :=
            BitVec.toNat_and decoded.fields.flags.bv mask.bv
          have ha3 : mask.val &&& arrive.FIN.val = arrive.FIN.val :=
            calc mask.val &&& arrive.FIN.val
              _ = (mask &&& arrive.FIN).val := (BitVec.toNat_and mask.bv arrive.FIN.bv).symm
              _ = arrive.FIN.val := h3
          rw [ha1, ha2, Nat.and_assoc, ha3]
        omega
    · simp only [hfast, ↓reduceIte]
      exact ⟨s.rows, ⟨rfl, fun _ => rfl⟩, rfl⟩
  · simp only [↓reduceIte]
    exact ⟨s.rows, ⟨rfl, fun _ => rfl⟩, (htg_idem s.rows ⟨rfl, fun _ => rfl⟩).symm⟩

/-- A decoded segment with no matching row uses the general receive path.
The ACK predicted path does not borrow a row in this case. -/
theorem take_with_ce_no_match_eq
    (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8)
    (syns : Syns) (ce : Bool) (now : U64)
    {decoded : fictionet_proto_tcp.segment.Decoded}
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (unmatched : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port = ok none) :
    Tcp.take_with_ce mem s net bytes syns ce now = Tcp.take_general mem s net bytes syns ce now := by
  cases ce
  case true => rfl
  case false =>
    let effective := if TcpLayerStepClock.clockAt now > s.clock then TcpLayerStepClock.clockAt now else s.clock
    let clocked : Tcp M Bf Rn Rw Ow := { s with clock := effective }
    have advance : Tcp.step_clock mem s now = ok (effective, clocked) := by
      rw [TcpLayerStepClock.step_clock_ite]
      by_cases later : TcpLayerStepClock.clockAt now > s.clock <;> simp [effective, clocked, later]
    have restart : Tcp.take_general mem s net bytes syns false now =
        Tcp.take_general mem clocked net bytes syns false effective := by
      rw [TcpLayerTakeGeneral.take_general_step mem s]; rfl
    change Tcp.take mem s net bytes syns now = Tcp.take_general mem s net bytes syns false now
    rw [restart, TcpLayerTakeGeneralLooked.take_general_eq_looked mem clocked effective net bytes syns
      false rfl]
    simp only [TcpEffect.Tcp.take_eq]
    rw [advance, bind_ok]
    simp only [uncurry_apply_pair]
    obtain ⟨minimum, _, _, _, header⟩ := decode_received_ok_hdr_facts decode
    have length : Slice.len bytes >= 20#usize := by
      show (20#usize).val ≤ (Slice.len bytes).val
      rw [Slice.len_val]
      simpa using minimum
    simp only [length, ↓reduceIte]
    obtain ⟨_, _, _, _, i3, _, _, _, _, _, headerLength,
      word0, high, source, destination, word1, word2, word3, offset, flags, low, word4,
      lengthRead, rfl, rfl⟩ := be32_hdr_ports_flags bytes minimum decoded header
    simp only [word0, high, source, destination, word1, word2, word3, offset, flags, low, word4,
      lengthRead, lift, bind_ok]
    let mask : U8 := ((((((arrive.SYN ||| arrive.RST) ||| arrive.FIN) ||| arrive.URG) |||
      arrive.ECE) ||| arrive.CWR) ||| arrive.ACK)
    by_cases predicts : ((((UScalar.cast .Usize i3 = 5#usize) ||
        (UScalar.cast .Usize i3 = 8#usize)) && (headerLength <= Slice.len bytes)) &&
        ((decoded.fields.flags &&& mask) = arrive.ACK)) = true
    · have noneAtClock : Tcp.find_for mem clocked net decoded.fields.source_port
          decoded.fields.destination_port = ok none := unmatched
      simp only [mask] at predicts
      simp only [predicts, ↓reduceIte, bind_ok, TcpEffect.Tcp.take_unfiled_eq, word0, high, source,
        destination, word1, word2, word3, offset, flags, low, word4, lengthRead, lift, noneAtClock,
        TcpLayerFlow.find_filed_none_of_find_for (at_ := 0#usize) (Or.inl noneAtClock)]
      refine TcpLayerTakeGeneralLooked.looked_missing mem clocked net bytes syns false effective 0#u32
        (fun d' hd' => ?_)
      rw [decode] at hd'
      have same := ok_inj hd'
      injection same with same
      subst same
      exact noneAtClock
    · simp only [mask] at predicts
      simp only [predicts, Bool.false_eq_true, ↓reduceIte]

#print axioms TcpLayerTopCloseArriveUntaken.take_with_ce_no_match_eq

#print axioms TcpLayerTopCloseArriveUntaken.take_with_ce_phase3_to_general_received
#print axioms TcpLayerTopCloseArriveUntaken.accepted_syn_transport_unicast
#print axioms TcpLayerTopCloseArriveUntaken.takes_arrive_of_take_with_ce
#print axioms TcpLayerTopCloseArriveUntaken.below_transport_eq

end TcpLayerTopCloseArriveUntaken
