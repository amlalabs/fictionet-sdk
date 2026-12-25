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
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Calls.TakeSegSpec
import TcpLayer.Lemmas.Close.Arrive.Untaken.TakeWithCeRoute
import TcpLayer.Effect.Tcp.TakeWithCe
import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveTransportGroup
import TcpLayer.Lemmas.Handshake.Host.Specs.CallOpenActiveRefusedListen
import TcpLayer.Lemmas.Handshake.RowSpecs.SettingPreservesArmAfterSettle
import TcpLayer.Lemmas.Handshake.Specs.MatchesPeerSpec
import TcpLayer.Lemmas.Handshake.Specs.RowMatchesIncOfToHostLogEq
import TcpLayer.Lemmas.Handshake.SynRecv.Front
import TcpLayer.Lemmas.Handshake.SynRecv.Take
import TcpLayer.Lemmas.Host.SendOfOwedOk
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Cookie.Tag

/-! # The front half of a SYN-RECEIVED row's arrival: `synRecv_front`

`synRecv_front` proves `SynRecvFront` for a decoded, non-ignored segment that
`find_for` sends to a SYN-RECEIVED row whose timers are not reached at the
stepped clock, with the hypotheses
`TcpLayerTopHandshakeArriveDispatch.arrive_transport_listen_non_syn` takes for
a LISTEN row. `SynRecvFront.take_spec` reads
`TcpLayerTopHandshakeSynRecvTake.take_general_synReceived_spec` on the take.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopHandshakeSpecs TcpLayerTopHandshakeRowSpecs
open TcpLayerTopHandshakeArriveDispatch TcpLayerTopHandshakeArriveBase
open TcpLayerTopHandshakeSynRecvFront

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynRecvFrontStep

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

open TcpLayerArrive (ok_inj)

/-- The selected native header, text, and timestamp fields agree with the
accepted segment read by the endpoint. -/
theorem segRel_of_front_fields (decoded : fictionet_proto_tcp.segment.Decoded)
    (sg : arrive.Seg) (bytes : Slice U8) (seg : Segment) (net : Network)
    (hrecv : Received net (tcpOcts bytes.val) (.accept seg))
    (hheader : seg.header =
      { srcPort := UInt16.ofNat decoded.fields.source_port.val
        dstPort := UInt16.ofNat decoded.fields.destination_port.val
        seq := UInt32.ofNat decoded.fields.sequence.val
        ack := UInt32.ofNat decoded.fields.acknowledgment.val
        dataOffset := decoded.fields.data_offset.val
        reserved := decoded.fields.reserved.val
        flags := Flags.ofNat decoded.fields.flags.val
        window := UInt16.ofNat decoded.fields.window.val
        checksum := UInt16.ofNat decoded.fields.checksum.val
        urgent := UInt16.ofNat decoded.fields.urgent.val })
    (hrep : TcpSegmentRfc.Rep decoded.options seg.options)
    (hseq : sg.seq = decoded.fields.sequence) (hack : sg.ack = decoded.fields.acknowledgment)
    (hflags : sg.flags = decoded.fields.flags) (hwin : sg.window = decoded.fields.window)
    (hurg : sg.urgent = decoded.fields.urgent)
    (htext : sg.text.val = (Slice.len bytes).val - 4 * decoded.fields.data_offset.val)
    (hstamp : sg.stamps = decoded.options.timestamps.map (fun t => (t.value, t.echo)))
    (hlimit : sg.text.val ≤ 65535) :
    TcpLayerTopDataGeneralRxBridge.SegRel sg seg := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hlimit, ?_⟩
  · rw [hheader, hflags]
  · rw [hheader, hseq]
  · rw [hheader, hack]
  · rw [hheader, hwin]
  · have offset : (parseHeader (tcpOcts bytes.val)).dataOffset = decoded.fields.data_offset.val := by
      rw [← hrecv.2.2.2.2.2.1, hheader]
    have data : seg.data = (tcpOcts bytes.val).drop (4 * decoded.fields.data_offset.val) := by
      rw [hrecv.2.2.2.2.2.2.1, ← offset]
      rfl
    rw [htext, data, List.length_drop, tcpOcts, List.length_map, Slice.len_val]
  · have vals : seg.tsValues = seg.options.filterMap TcpSegmentRfc.tsOf := rfl
    rw [vals, ← hrep.ts, hstamp]
    cases decoded.options.timestamps <;> rfl
  · rw [hheader, hurg]
    exact UInt16.toNat_ofNat_of_lt' (by simpa using decoded.fields.urgent.hBounds)

variable {M Bf Rn Rw Ow : Type}

theorem synRecv_front {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (srcA dstA : fictionet_core.addresses.Address)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) (syns : Syns) (ce : Bool)
    (segIn : TcpProtoSpec.SegmentIn)
    (decoded : fictionet_proto_tcp.segment.Decoded) (seg : TcpProtoSpec.Segment)
    (at_ : Usize) (row : conn.Conn Bf Rn)
    (hRel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (hnet_of : network_of srcA dstA = ok (some net))
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hsyns : syns_of dg = ok syns)
    (hign : syn_ignored decoded.fields.flags syns net = ok false)
    (hfind : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port = ok (some at_))
    (hslot : SlotSome mem s at_ row)
    (hsr : row.state = .SynReceived)
    (hwake : ¬ (row.timers.wake.val ≤ max (callTime now) s.clock.val ∧ row.timers.wake < seq.FAR))
    (hrec_raw : TcpProtoSpec.Received (netOf net) (tcpOcts bytes.val) (.accept seg))
    (hseg_hdr : seg.header =
      { srcPort := UInt16.ofNat decoded.fields.source_port.val
        dstPort := UInt16.ofNat decoded.fields.destination_port.val
        seq := UInt32.ofNat decoded.fields.sequence.val
        ack := UInt32.ofNat decoded.fields.acknowledgment.val
        dataOffset := decoded.fields.data_offset.val
        reserved := decoded.fields.reserved.val
        flags := TcpProtoSpec.Flags.ofNat decoded.fields.flags.val
        window := UInt16.ofNat decoded.fields.window.val
        checksum := UInt16.ofNat decoded.fields.checksum.val
        urgent := UInt16.ofNat decoded.fields.urgent.val })
    (hbytes_eq : segIn.bytes = tcpOcts bytes.val)
    (hsource_eq : segIn.facts.sourceUnspecified = unspecifiedSource (tcpToAddr srcA))
    (hnot_broadcast : segIn.facts.broadcastDestination = false)
    (hbcast_eq : segIn.facts.broadcastDestination =
      ((match dg.delivery with | .Unicast => false | _ => true) ||
        (netSwap (netOf net)).localGroup))
    (hsrcv_eq : segIn.facts.sourceValid =
      ((match dg.source_class with | .Broadcast | .Anycast => false | _ => true) &&
        !(netSwap (netOf net)).remoteGroup))
    (hnet_pair : ∀ sp dp : UInt16,
      HostForm.network ⟨⟨tcpToAddr dstA, dp⟩, ⟨tcpToAddr srcA, sp⟩⟩ =
        some (netSwap (netOf net))) :
    ∃ eff s0 s2 back2 sg ends,
      SynRecvFront mem laws config key cookieKey deviceMtu s l now srcA dstA net bytes syns ce segIn decoded seg at_ row
        eff s0 s2 back2 sg ends := by
  have hft : HasFourTuple row.state := by rw [hsr]; trivial
  have hne_cl : row.state ≠ .Closed := by rw [hsr]; intro h0; cases h0
  have hrow_at : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ = ok (some row) := by
    obtain ⟨_, _, _, hr⟩ := hslot; exact hr
  -- The take answers `take_general`'s answer on `s0` up to flows (`take_with_ce_route`).
  obtain ⟨eff, hclk, -, -, -⟩ := TcpLayerStepClock.step_clock_spec mem s now
  have heffN : TcpLayerStepClock.effNow s now = eff := by
    have h1 := TcpLayerStepClock.step_clock_eq (mem := mem) s now
    rw [hclk] at h1; exact (Prod.mk.inj (ok_inj h1)).1.symm
  obtain ⟨cs_r, -, hrows_r, hnb_r, -⟩ := hRel.witness
  obtain ⟨rows', same, fold⟩ := TcpLayerTopCloseArriveUntaken.take_with_ce_route hrows_r hnb_r
    hRel.host_queue net bytes syns ce now decoded hdec
  let s0 : Tcp M Bf Rn Rw Ow := { s with clock := eff, rows := rows' }
  have heq0 : TcpRowsEquiv mem s0 { s with clock := eff } :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, same.1, same.2, rfl, rfl, rfl, rfl, rfl⟩
  have htk_fold : ∀ arr sg, Tcp.take_general mem s0 net bytes syns ce eff = ok (arr, sg) →
      ∃ sf, (if ce then Tcp.take_with_ce mem s net bytes syns true now
        else Tcp.take mem s net bytes syns now) = ok (arr, sf) ∧
        TcpLayerTopDataGeneralDefs.TcpObsEq mem { sf with flows := sg.flows } sg := by
    intro arr sg h
    have h' : Tcp.take_general mem { s with clock := TcpLayerStepClock.effNow s now, rows := rows' }
        net bytes syns ce (TcpLayerStepClock.effNow s now) = ok (arr, sg) := by
      rw [heffN]; exact h
    obtain ⟨sf, h1, h2⟩ := fold arr sg h'
    refine ⟨sf, ?_, h2⟩
    cases ce <;> simp only [TcpLayerTakeWithCe.take_with_ce_eq, Bool.false_eq_true, ↓reduceIte] at h1 ⊢ <;>
      exact h1
  obtain ⟨eff', hclk', heff, hs_le, hn_le⟩ := TcpLayerStepClock.step_clock_spec mem s now
  rw [hclk] at hclk'; obtain ⟨rfl, -⟩ := Prod.mk.inj (ok_inj hclk')
  obtain ⟨ho0, hos0, hol0, hk0, ht0, -, -, hrep0, hadv0, hdm0, hda0, hclk0_eq, hcnt0, hrow0_eq, hgen0, hck0, ⟨-, ham0, hdev0⟩⟩ := heq0
  dsimp only at ho0 hos0 hol0 hk0 ht0 hrep0 hadv0 hdm0 hda0 hclk0_eq hcnt0 hrow0_eq
  have heff' : eff.val = max (callTime now) s.clock.val := by rw [heff, Nat.max_comm]
  have hclk0 : Tcp.step_clock mem s0 eff = ok (eff, { s0 with clock := eff }) := by
    obtain ⟨e2, h2, he2, -, -⟩ := TcpLayerStepClock.step_clock_spec mem s0 eff
    have : e2 = eff := by
      apply UScalar.eq_of_val_eq; rw [he2, hclk0_eq]; exact Nat.max_eq_left (TcpLayerStepClock.callTime_le eff)
    subst this; exact h2
  -- The segment.
  have h4do : 4 * decoded.fields.data_offset.val ≤ bytes.length := by
    have h1 := hrec_raw.2.2.2.1; rw [← hrec_raw.2.2.2.2.2.1, hseg_hdr] at h1
    simpa [Slice.length, tcpOcts] using h1
  have hdo_le : decoded.fields.data_offset.val ≤ 15 := by
    have hph := congrArg TcpProtoSpec.Header.dataOffset (hrec_raw.2.2.2.2.2.1.symm.trans hseg_hdr)
    dsimp only [TcpProtoSpec.parseHeader, TcpProtoSpec.byteAt] at hph
    have hlt : ((tcpOcts bytes.val).getD 12 0).toNat < 256 := UInt8.toNat_lt _
    omega
  obtain ⟨sg, hsg, gseq, gack, gfl, gwin, gurg, gat, gtxt, gst⟩ := seg_of_spec decoded (Slice.len bytes)
    hdo_le (by simpa [Slice.len_val] using h4do)
  have hlen : bytes.length ≤ 65535 := by
    have hlenNet : bytes.length ≤ TcpProtoSpec.maxSegmentLen (netOf net) := by
      simpa [Slice.length, tcpOcts] using hrec_raw.2.1
    apply Nat.le_trans hlenNet
    cases net <;> simp [netOf, TcpProtoSpec.maxSegmentLen]
  rw [Slice.len_val] at gtxt
  have hfit : sg.«at».val + sg.text.val ≤ bytes.length := by omega
  have htext : sg.text.val ≤ 65535 := by omega
  obtain ⟨ends, hends, -, -, -⟩ := ends_of_spec net decoded.fields.source_port
    decoded.fields.destination_port
  -- The row matches the segment's peer, and so does no other row.
  obtain ⟨cs_w, hreads_w, hrows_w, hnb_w, -⟩ := hRel.witness
  obtain ⟨n_cnt, hcnt, -⟩ := hrows_w.count_ok
  have hmc : MatchesPeerConn row net decoded.fields.source_port decoded.fields.destination_port := by
    obtain ⟨res, hres, hsome, -⟩ := find_for_spec laws.rows s n_cnt hcnt net
      decoded.fields.source_port decoded.fields.destination_port
    rw [hfind] at hres; obtain rfl := ok_inj hres
    obtain ⟨row', hs', hm'⟩ := hsome at_ rfl
    obtain ⟨_, _, _, hr'⟩ := hs'
    rw [hrow_at] at hr'; obtain rfl := Option.some.inj (ok_inj hr')
    rcases hm' with hc | ⟨hl, -⟩
    · exact hc
    · exact absurd (hsr.symm.trans hl.1) (by intro h0; cases h0)
  have hrow_ends : row.ends = ends := ends_of_matchesPeerConn hmc hends
  have hrow0 : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s0.rows at_ = ok (some row) := by
    rw [hrow0_eq at_]; exact hrow_at
  have hslot0 : SlotSome mem s0 at_ row := by
    obtain ⟨n1, hn1, hlt1, -⟩ := hslot
    exact ⟨n1, hcnt0.trans hn1, hlt1, hrow0⟩
  have hfind0 : Tcp.find_for mem s0 net decoded.fields.source_port
      decoded.fields.destination_port = ok (some at_) := by
    obtain ⟨res0, hres0, hsome0, hnone0⟩ := find_for_spec laws.rows s0 n_cnt (hcnt0.trans hcnt) net
      decoded.fields.source_port decoded.fields.destination_port
    cases res0 with
    | none => exact absurd hmc (hnone0 rfl at_ row hslot0).1
    | some j =>
      obtain ⟨rj, hsj0, hmj⟩ := hsome0 j rfl
      have hsj : SlotSome mem s j rj := by
        obtain ⟨n2, hn2, hj_lt, hrj⟩ := hsj0
        rw [hcnt0] at hn2; rw [hrow0_eq j] at hrj
        exact ⟨n2, hn2, hj_lt, hrj⟩
      rcases hmj with hc | ⟨-, hno⟩
      · by_cases hja : j = at_
        · subst hja; exact hres0
        · exfalso
          exact hrows_w.unique_tcb j at_ rj row hja hsj hslot hc.1 hft
            ((ends_of_matchesPeerConn hc hends).trans hrow_ends.symm)
      · exact absurd hmc (hno at_ row hslot0)
  have hs0eta : ({ s0 with clock := eff } : Tcp M Bf Rn Rw Ow) = s0 := by rw [← hclk0_eq]
  -- The tick moves only the row's clock.
  have htw_far : row.incarnation.tw_at_far = false :=
    (hnb_w.time_wait_only at_ row hslot (by simp [ClosingTimerInactive, hsr])).2
  have hrow_now_le : row.now.val ≤ eff.val :=
    Nat.le_trans (hRel.clock_inv.row_now_le at_ row hslot) (by rw [heff]; exact Nat.le_max_left _ _)
  have hwake' : ¬ (row.timers.wake ≤ eff ∧ row.timers.wake < seq.FAR) := by
    rintro ⟨h1, h2⟩
    have h1' : row.timers.wake.val ≤ eff.val := h1
    rw [heff'] at h1'
    exact hwake ⟨h1', h2⟩
  let row1 : conn.Conn Bf Rn := { row with now := eff }
  obtain ⟨o_mut, back, ho_mut, hmut⟩ := laws.rows.1 s0.rows at_
  rw [hrow0] at ho_mut; obtain rfl := ok_inj ho_mut
  obtain ⟨hcnt_b, hrow_b⟩ := laws.rows.2.1 s0.rows at_ row back hmut row1
  have hnow_b : (if eff > row.now then eff else row.now) = eff := by
    split
    · rfl
    · apply UScalar.eq_of_val_eq; rename_i hng; change ¬ (row.now.val < eff.val) at hng; omega
  have hrep_b : (row.reports.pending || s0.reports_owed) = s0.reports_owed := by
    cases hp : row.reports.pending with
    | false => rfl
    | true =>
      cases hro : s0.reports_owed with
      | true => rfl
      | false =>
        exfalso
        have := hRel.host_queue.reports_owed_sound (by rw [← hrep0, hro]) at_ row hslot
        rw [hp] at this; cases this
  have hadv_b : (row.retrans.negative_advice_owed || s0.advice_owed) = s0.advice_owed := by
    cases ha : row.retrans.negative_advice_owed with
    | false => rfl
    | true =>
      cases hao : s0.advice_owed with
      | true => rfl
      | false =>
        exfalso
        have := hRel.host_queue.advice_owed_sound (by rw [← hadv0, hao]) at_ row hslot
        rw [ha] at this; cases this
  let s2 : Tcp M Bf Rn Rw Ow := { s0 with clock := eff, rows := back (some row1) }
  have htick : Tcp.tick_row_for_take mem { s0 with clock := eff } at_ eff = ok (false, s2) := by
    rw [TcpLayerTopHandshakeSynRecvTake.tick_row_for_take_quiet_spec mem { s0 with clock := eff }
      at_ eff row back hmut hwake' (by rw [htw_far]; intro h0; cases h0.2) hne_cl]
    dsimp only
    rw [hnow_b, hrep_b, hadv_b]
  have hat2 : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s2.rows at_ = ok (some row1) := by
    show mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back (some row1)) at_ = _
    rw [hrow_b at_]; simp
  have hother2 : ∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s2.rows j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j := by
    intro j hj
    show mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back (some row1)) j = _
    rw [hrow_b j]; simp only [hj, ↓reduceIte]; exact hrow0_eq j
  have hcnt2 : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s2.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows := hcnt_b.trans hcnt0
  obtain ⟨o2, back2, ho2, hmut2⟩ := laws.rows.1 s2.rows at_
  rw [hat2] at ho2; obtain rfl := ok_inj ho2
  -- The row takes the segment with `arrive_open_with`, and what waits then starts to.
  have harr : arrive_row_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row1 s2.key decoded sg bytes net
      decoded.fields.source_port decoded.fields.destination_port ce (TcpEffect.rowSynOffer row sg) eff =
    TcpEffect.thenWaits (arrive.Conn.arrive_open_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row1 decoded sg bytes ce (TcpEffect.rowSynOffer row sg)) := by
    rw [TcpLayerTopHandshakeSynRecvTake.arrive_row_with_synReceived_quiet_spec _ _ _ _ row1 s2.key
      decoded sg bytes net _ _ ce (TcpEffect.rowSynOffer row sg) eff hsr hwake',
      TcpLayerTopHandshakeSynRecvTake.now_step_idem row1 eff (Nat.le_refl _)]
  -- The host form's side.
  let arr := arrOf srcA dstA segIn seg
  have hrec_sw := received_swap (netOf net) (tcpOcts bytes.val) (.accept seg) hrec_raw
  have hacc : arr.Accepted := ⟨netSwap (netOf net), hnet_pair _ _, by
    show Received (netSwap (netOf net)) segIn.bytes (.accept seg)
    rw [hbytes_eq]; exact hrec_sw⟩
  obtain ⟨syns', hsyns', hign_rfc⟩ := TcpLayerHost.syn_ignored_rfc dg net sg.flags seg (by rw [hseg_hdr, gfl])
  rw [hsyns] at hsyns'; obtain rfl := ok_inj hsyns'
  rw [gfl, hign] at hign_rfc
  have hdisc_false : TcpProtoSpec.discardsSyn arr.arrival = false := by
    have h1 : TcpProtoSpec.discardsSyn
        ({ segment := seg
           broadcastDestination :=
             (match dg.delivery with | .Unicast => false | _ => true) ||
               (netSwap (netOf net)).localGroup
           sourceValid :=
             (match dg.source_class with | .Broadcast | .Anycast => false | _ => true) &&
               !(netSwap (netOf net)).remoteGroup
           sourceUnspecified := unspecifiedSource (netOf net).localAddress } : TcpProtoSpec.Arrival) = false := by
      cases net <;> exact (ok_inj hign_rfc).symm
    rw [netOf_source_of_network hnet_of] at h1
    simpa [discardsSyn, HostForm.Arriving.arrival, arr, arrOf, hbcast_eq, hsrcv_eq] using h1
  have hpair_eq : arr.pair =
      ⟨⟨tcpToAddr dstA, UInt16.ofNat decoded.fields.destination_port.val⟩,
       ⟨tcpToAddr srcA, UInt16.ofNat decoded.fields.source_port.val⟩⟩ := by
    simp [HostForm.Arriving.pair, arr, arrOf, hseg_hdr]
  have hpair_row : arr.pair = endsToPair row.ends := by
    rw [hpair_eq]
    exact ((matchesPeerConn_iff_endsToPair row srcA dstA net _ _ hnet_of).mp hmc).2.symm
  refine ⟨eff, s0, s2, back2, sg, ends,
    { eff_eq := heff'
      clock_eq := ?_
      take_fold := htk_fold
      step_clock0 := hclk0
      find0 := by rw [hs0eta]; exact hfind0
      tick := htick
      mut2 := hmut2
      owed := ho0
      owed_start := hos0
      owed_len := hol0
      key_eq := hk0
      turn := ht0
      reports_owed := hrep0
      advice_owed := hadv0
      deferred_mask := hdm0
      deferred_at := hda0
      generation := hgen0
      cookies0 := hck0
      cookies2 := hck0
      cookie_ack_mtu0 := ham0
      cookie_ack_mtu2 := ham0
      device_mtu0 := hdev0
      device_mtu2 := hdev0
      clock2 := rfl
      count2 := hcnt2
      at2 := hat2
      other2 := hother2
      back_count := fun c => (laws.rows.2.1 s2.rows at_ row1 back2 hmut2 c).1.trans hcnt2
      back_at := fun c => by rw [(laws.rows.2.1 s2.rows at_ row1 back2 hmut2 c).2 at_]; simp
      back_other := fun c j hj => by
        rw [(laws.rows.2.1 s2.rows at_ row1 back2 hmut2 c).2 j]
        simp only [hj, ↓reduceIte]; exact hother2 j hj
      dec := hdec
      seg_of := hsg
      sg_fields := ⟨gseq, gack, gfl, gwin, gurg, gat, by simpa only [Slice.len_val] using gtxt, gst⟩
      text_fit := hfit
      text_limit := htext
      ign := by rw [gfl]; exact hign
      ends_of_eq := hends
      row_ends := hrow_ends
      arrive_row := harr
      source_eq := hsource_eq
      accepted := hacc
      bytes_eq := hbytes_eq
      disc := hdisc_false
      pair_eq := hpair_row
      dispatch := fun cs hreads hrows => ⟨⟨
          by exact Bool.or_eq_false_iff.mpr ⟨hnot_broadcast, hdisc_false⟩, rfl,
          (mem_held_tcbs_iff hreads hrows arr.pair).mpr ⟨at_, row, hslot, hft, hpair_row.symm⟩⟩,
        by
          show (recordAt cs (toHostLog l) (slotRecordId at_ row)).tcbs = [arr.pair]
          rw [recordAt_tcb hreads hrows hslot hft, hpair_row]⟩ }⟩
  show (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now = eff.val
  unfold tcpHostForm HostCalls.form; dsimp only [Rfc.clock]
  have hlat : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest l = s.clock.val :=
    hRel.clock_inv.clock_eq.symm
  change max (callTime now) ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest l) = eff.val
  rw [hlat, heff']

#print axioms synRecv_front

/-- **The segment's text is the octets the row reads** (the `RecvBufAt` premise
`hdata` of `TcpLayerTopHandshakeSynRecvGoMatch.synRecv_go_procRowOk`): the
host form accepts the octets the row decodes (`SynRecvFront.bytes_eq`), whose
header is the decoded one (`decode_received_rfc_with_options`), so the
segment's data starts at the decoded data offset, which is `sg.at`
(`SynRecvFront.sg_fields`). -/
theorem synRecv_front_seg_data {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {now : U64}
    {srcA dstA : fictionet_core.addresses.Address}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {syns : Syns} {ce : Bool}
    {segIn : TcpProtoSpec.SegmentIn} {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : TcpProtoSpec.Segment} {at_ : Usize} {row : conn.Conn Bf Rn}
    {eff : U64} {s0 s2 : Tcp M Bf Rn Rw Ow} {back2 : Option (conn.Conn Bf Rn) → Rw}
    {sg : arrive.Seg} {ends : conn.Ends}
    (F : SynRecvFront mem laws config key cookieKey deviceMtu s l now srcA dstA net bytes syns ce segIn decoded seg at_ row
      eff s0 s2 back2 sg ends) :
    ∀ i, i < sg.text.val →
      seg.data.getD i 0 = UInt8.ofNat (bytes.val.getD (sg.at.val + i) 0#u8).val := by
  obtain ⟨net', -, hrecv⟩ := F.accepted
  have hrecv' : Received net' (tcpOcts bytes.val) (.accept seg) := by
    rw [← F.bytes_eq]; exact hrecv
  obtain ⟨s0', hr0, hh0, -⟩ := TcpLayerCalls.decode_received_rfc_with_options net bytes _ F.dec
  have hhdr : seg.header = s0'.header := hrecv'.2.2.2.2.2.1.trans hr0.2.2.2.2.2.1.symm
  have hdo : (parseHeader (tcpOcts bytes.val)).dataOffset = decoded.fields.data_offset.val := by
    rw [← hrecv'.2.2.2.2.2.1, hhdr, hh0]
  have hdata : seg.data = (tcpOcts bytes.val).drop (4 * decoded.fields.data_offset.val) := by
    rw [hrecv'.2.2.2.2.2.2.1, ← hdo]; rfl
  obtain ⟨-, -, -, -, -, hat, -, -⟩ := F.sg_fields
  have hfit := F.text_fit
  have hblen : bytes.length = bytes.val.length := rfl
  intro i hi
  rw [hdata, hat, tcpOcts, List.getD_eq_getElem?_getD, List.getElem?_drop, List.getElem?_map,
    List.getD_eq_getElem?_getD]
  rw [List.getElem?_eq_getElem (by omega)]
  rfl

#print axioms synRecv_front_seg_data

end TcpLayerTopHandshakeSynRecvFrontStep
