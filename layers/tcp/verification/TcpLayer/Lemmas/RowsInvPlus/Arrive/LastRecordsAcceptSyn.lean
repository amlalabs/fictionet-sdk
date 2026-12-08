import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Arrive.Over
import TcpLayer.Lemmas.Data.Arrive.RfcCore.Endpoint
import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveTransportGroup
import TcpLayer.Lemmas.Handshake.Arrive.Dispatch.ArriveTransportUntakenWith
import TcpLayer.Lemmas.Handshake.Conn.Ops.AcceptSynFullSpec
import TcpLayer.Lemmas.Handshake.Conn.Ops.AcceptSynSpec
import TcpLayer.Lemmas.Handshake.Listen.Backpressure
import TcpLayer.Lemmas.Handshake.Listen.SynTrace.AcceptSynStamps
import TcpLayer.Lemmas.Handshake.Listen.SynTrace.EndpointTraceUntimedAndNoPendingSnocListenSyn
import TcpLayer.Lemmas.Handshake.PreEstRxTrace.ValidTraceUntimedSnocRx
import TcpLayer.Lemmas.Row.IdleProbeFar
import TcpLayer.Lemmas.Row.Path
import TcpLayer.Lemmas.Row.Reads.ClosingNoTextOfNotClosing
import TcpLayer.Lemmas.Row.Reads.FinAckOwedOfMono
import TcpLayer.Lemmas.Row.Reads.FirstSynAck
import TcpLayer.Lemmas.Row.Reads.Frame.OfStates
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Row.Reads.SynUnseenOfSame
import TcpLayer.Lemmas.Row.Recovery.Base.DeferredOriginRowInv
import TcpLayer.Lemmas.Row.Recovery.Base.DupAcksSnocLtQuiet
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Row.Recovery.FastGate
import TcpLayer.Lemmas.Row.Recovery.FastGate.Frames.OfSameOrNo
import TcpLayer.Lemmas.Row.Recovery.Received
import TcpLayer.Lemmas.Row.Recovery.Round
import TcpLayer.Lemmas.Row.Recovery.RtoSyncReceived
import TcpLayer.Lemmas.Row.Sack
import TcpLayer.Lemmas.Row.SynUnacked.MemAppendSynced
import TcpLayer.Lemmas.RowsInvPlus.Accept.CrossingSynSentExtraOfFresh
import TcpLayer.Lemmas.RowsInvPlus.Arrive.ArriveOblRecordsOfRowsSame
import TcpLayer.Lemmas.RowsInvPlus.Arrive.ReplaceListenRowNowWith
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Tick.Frame
import TcpLayer.Lemmas.Timers.Tick.Slot
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer
import TcpLayer.Effect.Conn.SendColdEmpty

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopHandshakeSpecs TcpLayerTopHandshakeRowSpecs TcpLayerTopHandshakeConnSpecs
open TcpLayerTopHandshakeHostSpecs TcpLayerTopHandshakeArriveBase
open TcpLayerTopHandshakeArriveDispatch
open TcpLayerTopHandshakeListenBackpressure
open TcpLayerTopRowsInvPlus TcpLayerTopArriveOver TcpLayerTopRowReads
open TcpLayerTopRowRecovery TcpLayerTopRowPath TcpLayerTopRowSack
open TcpLayerScoreboard (ok_inj bind_ok_inv ok_of_spec)

set_option autoImplicit false

namespace TcpLayerTopRowsInvPlusArrive

section
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize}

/-- `tcpTopRel_replace_recv_buf_free` at a named witness `cs`. -/
theorem tcpTopRel_replace_recv_buf_free_with {s_a s_b : Tcp M Bf Rn Rw Ow}
    {l' : List (CallsEv Msg)} {h' : List LayerEv} {cs : Nat → List (Inc Msg)}
    (at_ : Usize) (row : conn.Conn Bf Rn) (r_buf : ring.Ring Bf)
    (hearly0 : row.early.len = 0#usize)
    (hbuf_len : ((bufLaw laws).view r_buf.storage).length =
      ((bufLaw laws).view row.recv_buffer.storage).length)
    (hbuf_st : r_buf.start = row.recv_buffer.start)
    (hbuf_rl : r_buf.len = row.recv_buffer.len)
    (hbuf_live : ∀ k < row.recv_buffer.len.val,
      ((bufLaw laws).view r_buf.storage).val[(row.recv_buffer.start.val + k) %
        ((bufLaw laws).view row.recv_buffer.storage).length]? =
      ((bufLaw laws).view row.recv_buffer.storage).val[(row.recv_buffer.start.val + k) %
        ((bufLaw laws).view row.recv_buffer.storage).length]?)
    (h_o : s_a.owed = s_b.owed) (h_os : s_a.owed_start = s_b.owed_start)
    (h_ol : s_a.owed_len = s_b.owed_len) (h_k : s_a.key = s_b.key)
    (h_t : s_a.turn = s_b.turn) (h_rep : s_a.reports_owed = s_b.reports_owed)
    (h_adv : s_a.advice_owed = s_b.advice_owed)
    (h_dm : s_a.deferred_mask = s_b.deferred_mask) (h_da : s_a.deferred_at = s_b.deferred_at)
    (h_clk : s_a.clock = s_b.clock)
    (hcnt_ab : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s_a.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s_b.rows)
    (h_rne : ∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s_a.rows j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s_b.rows j)
    (h_rat_a : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s_a.rows at_ =
      ok (some { row with recv_buffer := r_buf }))
    (hslot_b : SlotSome mem s_b at_ row)
    (hR : TcpTopRel mem laws config key s_b l' h')
    (hreads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l') cs)
    (hrows : RowsInv mem laws config key s_b cs l')
    (hnb : NotBeforeInv mem laws s_b cs l') (hdue : DueInv mem laws s_b cs l')
    (hs'_gen : s_a.generation = s_b.generation := by first | rfl | assumption) :
    TcpTopRel mem laws config key s_a l' h' ∧ RowsInv mem laws config key s_a cs l' ∧
      NotBeforeInv mem laws s_a cs l' ∧ DueInv mem laws s_a cs l' := by
  let row2 : conn.Conn Bf Rn := { row with recv_buffer := r_buf }
  have hbyte_eq : ∀ k < row.recv_buffer.len.val,
      ringByteAt (bufLaw laws) r_buf k = ringByteAt (bufLaw laws) row.recv_buffer k := by
    intro k hk; unfold ringByteAt; dsimp only
    rw [hbuf_st, hbuf_len, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, hbuf_live k hk]
  have hboard_nil : TcpLayerSackInv.boardOf ((runsLaw laws).view row.early.rows) row.early.len = [] := by
    rw [hearly0]; simp [TcpLayerSackInv.boardOf]
  have hrm_iff : ∀ inc,
      RowMatchesInc (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ row) row2 inc ↔
      RowMatchesInc (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ row) row inc := by
    intro inc
    constructor <;> intro hrm
    · exact
        { hrm with
          ack_allowance_sync := fun hf hns => by
            have h := hrm.ack_allowance_sync hf hns; dsimp only [row2, OfferOpens] at h ⊢
            rwa [hbuf_len, hbuf_rl] at h
          recv_buf_bytes := fun hf hns => by
            obtain ⟨h1, h2, h3, h4⟩ := hrm.recv_buf_bytes hf hns
            dsimp only [row2] at h1 h2 h3 h4; rw [hbuf_rl] at h1 h4
            exact ⟨h1, h2, h3, fun k hk => by rw [← hbyte_eq k hk]; exact h4 k hk⟩
          recv_early_bytes := fun _ _ r hr => by rw [hboard_nil] at hr; cases hr
          syn_sent_syns := fun hs o ho => by
            have h := hrm.syn_sent_syns hs o ho; dsimp only [row2] at h; rwa [hbuf_len] at h }
    · exact
        { hrm with
          ack_allowance_sync := fun hf hns => by
            have h := hrm.ack_allowance_sync hf hns; dsimp only [row2, OfferOpens] at h ⊢
            rwa [hbuf_len, hbuf_rl]
          recv_buf_bytes := fun hf hns => by
            obtain ⟨h1, h2, h3, h4⟩ := hrm.recv_buf_bytes hf hns
            dsimp only [row2]; rw [hbuf_rl]
            exact ⟨h1, h2, h3, fun k hk => by rw [hbyte_eq k hk]; exact h4 k hk⟩
          recv_early_bytes := fun _ _ r hr => by
            dsimp only [row2] at hr; rw [hboard_nil] at hr; cases hr
          syn_sent_syns := fun hs o ho => by
            have h := hrm.syn_sent_syns hs o ho; dsimp only [row2]; rwa [hbuf_len] }
  have hact_iff : ∀ inc,
      TcpLayerTopTimersTickSlot.ActiveAt laws cs l' at_ row2 inc ↔
      TcpLayerTopTimersTickSlot.ActiveAt laws cs l' at_ row inc := fun inc =>
    ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h2, (hrm_iff inc).mp h3⟩,
     fun ⟨h1, h2, h3⟩ => ⟨h1, h2, (hrm_iff inc).mpr h3⟩⟩
  refine TcpLayerTopTimersTickFrame.rel_of_slot_update_with_records hR hreads hrows hnb hdue hslot_b
    { clock := h_clk, owed := h_o, owed_start := h_os, owed_len := h_ol, key_eq := h_k, turn := h_t,
      deferred_mask := h_dm, deferred_at := h_da, count := hcnt_ab, other := h_rne, at_row := h_rat_a }
    (fun h => h_rep.trans h) (fun h => h_adv.trans h) rfl rfl rfl rfl rfl rfl rfl rfl
    (fun inc hrm => (hrm_iff inc).mpr hrm) (fun hinv => ?_)
  rw [h_clk, h_rep, h_adv]
  exact
    { hinv with
      rx_shift_eq := by dsimp only [row2]; rw [hbuf_len]; exact hinv.rx_shift_eq
      pre_sync_clean := by dsimp only [row2]; rw [hbuf_rl]; exact hinv.pre_sync_clean
      slot_wf := by
        have hwf := hinv.slot_wf
        refine { hwf with
            recv_ring := by dsimp only [row2]; unfold RingWf; rw [hbuf_len, hbuf_st, hbuf_rl]; exact hwf.recv_ring
            recv_storage := by dsimp only [row2]; rw [hbuf_len]; exact hwf.recv_storage
            early_runs := by dsimp only [row2]; rw [hbuf_len, hbuf_rl]; exact hwf.early_runs
            listener := fun hl => by
                obtain ⟨hwk, inc, hlast, hrm, hpos⟩ := hwf.listener hl
                exact ⟨hwk, inc, hlast, (hrm_iff inc).mpr hrm, hpos⟩
            connected := fun hf => by
                have c28 := (hwf.connected hf).window_storage
                obtain ⟨inc, hlast, hrm, hpos⟩ := (hwf.connected hf).matched
                exact { (hwf.connected hf) with
                    window_storage := by dsimp only [row2]; rw [hbuf_len, hbuf_rl]; exact c28
                    matched := ⟨inc, hlast, (hrm_iff inc).mpr hrm, hpos⟩ } }
      reopen_saved_sync := fun inc ha => by
        dsimp only [row2]; rw [hbuf_len]
        exact hinv.reopen_saved_sync inc ((hact_iff inc).mp ha)
      rto_floor := fun inc ha => hinv.rto_floor inc ((hact_iff inc).mp ha)
      persist_floor := fun inc ha => hinv.persist_floor inc ((hact_iff inc).mp ha)
      persist_at_una := fun inc ha => hinv.persist_at_una inc ((hact_iff inc).mp ha)
      time_wait_exact := fun inc ha => hinv.time_wait_exact inc ((hact_iff inc).mp ha)
      owed_conn_replies := fun inc ha => hinv.owed_conn_replies inc ((hact_iff inc).mp ha)
      active_open_syn_due := fun inc ha => hinv.active_open_syn_due inc ((hact_iff inc).mp ha)
      ack_deadline_armed := fun inc idx rx ha => hinv.ack_deadline_armed inc idx rx ((hact_iff inc).mp ha)
      unacked_rto_armed := fun inc t0 ha => hinv.unacked_rto_armed inc t0 ((hact_iff inc).mp ha)
      unacked_retransmit_armed := fun inc ha => hinv.unacked_retransmit_armed inc ((hact_iff inc).mp ha)
      zwp_armed := fun inc b ha => hinv.zwp_armed inc b ((hact_iff inc).mp ha)
      fin_queued_progress := fun inc ha => hinv.fin_queued_progress inc ((hact_iff inc).mp ha)
      fin_queued_ready := fun inc ha => hinv.fin_queued_ready inc ((hact_iff inc).mp ha)
      unsent_progress := fun inc ha => hinv.unsent_progress inc ((hact_iff inc).mp ha)
      pending_report_pullable := fun inc ha => hinv.pending_report_pullable inc ((hact_iff inc).mp ha) }

theorem arrive_closed_port_untaken_plus {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv}
    (now : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (srcA dstA : fictionet_core.addresses.Address)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) (syns : Syns) (ce : Bool)
    (segIn : TcpProtoSpec.SegmentIn)
    (decoded : fictionet_proto_tcp.segment.Decoded) (seg : TcpProtoSpec.Segment)
    (H : TcpTopInvPlus mem laws config key s l h)
    (hprep : 0 < s.owed_len.val → OwesPrepare (tcpTakes mem) s now)
    (hnet_of : network_of srcA dstA = ok (some net))
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hign : syn_ignored decoded.fields.flags syns net = ok false)
    (hfull : s.owed_len.val = ((owedLaw laws).view s.owed).length)
    (hfind : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port = ok none)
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
    (hbelow_eq : tcpReading.below (downs h) (.record (.Upward (.Transport proto dg))) =
      .host (.segment (tcpToAddr srcA) (tcpToAddr dstA) segIn))
    (htake_arr : ∀ (r : Arrived) (s' : Tcp M Bf Rn Rw Ow),
      (if ce then Tcp.take_with_ce mem s net bytes syns true now
       else Tcp.take mem s net bytes syns now) = ok (r, s') →
      (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, s')) :
    ArriveOblPlus mem laws config key s l h now (.Upward (.Transport proto dg)) :=
  arriveOblPlus_of_rowsSame H fun _ =>
    arrive_transport_untaken_with now proto dg srcA dstA net bytes syns ce segIn decoded seg
      H.toRel hprep hnet_of hdec hign hfull hfind hrec_raw hseg_hdr hbytes_eq hbelow_eq htake_arr

/-- `arrive_listen_reset_full` at a named witness `cs`. -/
theorem arrive_listen_reset_full_with {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv}
    (now : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (srcA dstA : fictionet_core.addresses.Address)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) (syns : Syns) (ce : Bool)
    (segIn : TcpProtoSpec.SegmentIn) (decoded : fictionet_proto_tcp.segment.Decoded)
    (at_ : Usize) (row : conn.Conn Bf Rn)
    (hRel : TcpTopRel mem laws config key s l h)
    (hprep : 0 < s.owed_len.val → OwesPrepare (tcpTakes mem) s now)
    (hnet_of : network_of srcA dstA = ok (some net))
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hign : syn_ignored decoded.fields.flags syns net = ok false)
    (hfind : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port =
      ok (some at_))
    (hslot : SlotSome mem s at_ row)
    (hlis : row.state = .Listen)
    (hfull : s.owed_len.val = ((owedLaw laws).view s.owed).length)
    (hrst : (TcpProtoSpec.Flags.ofNat decoded.fields.flags.val).rst = false)
    (hack : (TcpProtoSpec.Flags.ofNat decoded.fields.flags.val).ack = true)
    (hbytes_eq : segIn.bytes = tcpOcts bytes.val)
    (hbelow_eq : tcpReading.below (downs h) (.record (.Upward (.Transport proto dg))) =
      .host (.segment (tcpToAddr srcA) (tcpToAddr dstA) segIn))
    (htake_arr : ∀ (r : Arrived) (s' : Tcp M Bf Rn Rw Ow),
      (if ce then Tcp.take_with_ce mem s net bytes syns true now
       else Tcp.take mem s net bytes syns now) = ok (r, s') →
      (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, s'))
    {cs : Nat → List (Inc Msg)}
    (hreads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hrows : RowsInv mem laws config key s cs l)
    (hnb : NotBeforeInv mem laws s cs l) (hdue : DueInv mem laws s cs l) :
    ArriveOblOver mem config key (RowBumpAt mem laws config key s cs) s l h now
      (.Upward (.Transport proto dg)) :=
  arrive_listen_reset_full_of_guard_with now proto dg srcA dstA net bytes syns ce segIn decoded
    at_ row hRel hprep hnet_of hdec hign hfind hslot hlis hfull hbytes_eq hbelow_eq
    (Or.inl ⟨hrst, hack⟩)
    htake_arr hreads hrows hnb hdue

theorem arrive_listen_reset_full_plus {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv}
    (now : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (srcA dstA : fictionet_core.addresses.Address)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) (syns : Syns) (ce : Bool)
    (segIn : TcpProtoSpec.SegmentIn) (decoded : fictionet_proto_tcp.segment.Decoded)
    (at_ : Usize) (row : conn.Conn Bf Rn)
    (H : TcpTopInvPlus mem laws config key s l h)
    (hprep : 0 < s.owed_len.val → OwesPrepare (tcpTakes mem) s now)
    (hnet_of : network_of srcA dstA = ok (some net))
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hign : syn_ignored decoded.fields.flags syns net = ok false)
    (hfind : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port =
      ok (some at_))
    (hslot : SlotSome mem s at_ row)
    (hlis : row.state = .Listen)
    (hfull : s.owed_len.val = ((owedLaw laws).view s.owed).length)
    (hrst : (TcpProtoSpec.Flags.ofNat decoded.fields.flags.val).rst = false)
    (hack : (TcpProtoSpec.Flags.ofNat decoded.fields.flags.val).ack = true)
    (hbytes_eq : segIn.bytes = tcpOcts bytes.val)
    (hbelow_eq : tcpReading.below (downs h) (.record (.Upward (.Transport proto dg))) =
      .host (.segment (tcpToAddr srcA) (tcpToAddr dstA) segIn))
    (htake_arr : ∀ (r : Arrived) (s' : Tcp M Bf Rn Rw Ow),
      (if ce then Tcp.take_with_ce mem s net bytes syns true now
       else Tcp.take mem s net bytes syns now) = ok (r, s') →
      (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, s')) :
    ArriveOblPlus mem laws config key s l h now (.Upward (.Transport proto dg)) :=
  arriveOblPlus_of_rowBump H fun _ =>
    arrive_listen_reset_full_with now proto dg srcA dstA net bytes syns ce segIn decoded
      at_ row H.toRel hprep hnet_of hdec hign hfind hslot hlis hfull hrst hack hbytes_eq hbelow_eq
      htake_arr

/-- `RowRecovery` for the accepted `SYN-RECEIVED` row (`RowRecovery.of_presyn`). -/
theorem rowRecovery_accept_syn (laws : TcpStorageLaws mem) {row row' : conn.Conn Bf Rn}
    {mss : Option U16} {ws : Option U8} {sack_perm : fictionet_proto_tcp.segment.Permitted}
    {sg : arrive.Seg} {ends : conn.Ends} {eff : U64} {ts_off : U32}
    {bound : conn.Bound} {inc inc' : Inc Msg} {rx : Rx} {more : RecvMore}
    (hlis : row.state = .Listen)
    (hacc : user.Conn.accept_syn
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row mss ws sack_perm sg ends eff = ok row')
    (hhandoff : row'.retrans.first_handoff = conn.FirstHandoff.None)
    (hent_ok : ∀ e ∈ entries inc.log, TcpLayerTopHandshakeListenSynTrace.ListenEntryOk bound e)
    (hproto0 : inc.proto = [])
    (hlog' : entries inc'.log = entries inc.log ++ [.received rx more])
    (hproto' : inc'.proto = [.received rx]) :
    RowRecovery
      { row' with incarnation.send_cold := { row'.send_cold with ts_offset := TcpLayerTopHandshakeConnSpecs.listenOffset row' ts_off } } inc' := by
  let finalRow : conn.Conn Bf Rn :=
    { row' with incarnation.send_cold := { row'.send_cold with ts_offset := TcpLayerTopHandshakeConnSpecs.listenOffset row' ts_off } }
  obtain ⟨actual, ⟨hrun, _, _, _, _, _, _, _, _, _, _, _, _, hiss, huna, hnxt, hmax,
      _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hret, _⟩, -, hsc0, -, -, -, -,
      hsackIff, -⟩ :=
    TcpLayerTopHandshakeConnOps.accept_syn_full_spec mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst
      (bufLaw laws) row mss ws sack_perm sg ends eff
  rw [hacc] at hrun; obtain rfl := ok_inj hrun
  obtain ⟨acceptedFacts, hrtt_none, _, _, _, _, ⟨_, hrecov0, _⟩, _⟩ :=
    TcpLayerTopHandshakeListenSynTrace.accept_syn_with_estimator_spec
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      (bufLaw laws) row row' mss ws sack_perm sg ends eff hlis hacc
  obtain ⟨_, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, hkarn, _, _, _, _, _, _, _, hps_far, _⟩ := acceptedFacts
  let tr0 := entries inc.log
  have hquiet0 : ∀ e ∈ tr0, TcpLayerTopRowRecovery.Quiet e := by
    intro e he
    have hok := hent_ok e he
    cases e with
    | user _ call =>
      cases call <;> simp [TcpLayerTopHandshakeListenSynTrace.ListenEntryOk, UserCall.isSetting] at hok
      all_goals exact ⟨Or.inl rfl, fun _ => nofun, fun _ _ _ => nofun, fun _ _ => nofun⟩
    | refused _ _ _ => exact ⟨Or.inl rfl, fun _ => nofun, fun _ _ _ => nofun, fun _ _ => nofun⟩
    | _ => simp [TcpLayerTopHandshakeListenSynTrace.ListenEntryOk] at hok
  have hlim0 : limitedSent inc'.agreed tr0 = 0 := by
    have h := TcpLayerTopRowRecovery.append_reaction_of_snoc (limitedSent inc'.agreed)
      (TcpLayerTopRowRecovery.limitedSent_snoc_reaction inc'.agreed) [] tr0 (fun e he => Or.inl (hquiet0 e he))
    rw [List.nil_append] at h; exact h
  have hpre_proj : proj tr0 = [] := hproto0
  have huna_rx : (sndState inc'.agreed (proj tr0 ++ [.received rx])).una =
      (sndState inc'.agreed (proj tr0)).una := by
    rw [hpre_proj, List.nil_append]
    simp [sndState, sndStep, SndState.init, withPrefix, withPrefixAux]
  have hno_ack : acksNew inc'.agreed (proj tr0) rx = false := by
    unfold acksNew
    rw [huna_rx, TcpLayerTopHandshakePreEstRxTrace.lt32_self_false]
  have hlim : limitedSent inc'.agreed (entries inc'.log) = 0 := by
    rw [hlog', limitedSent_snoc_received_old inc'.agreed tr0 rx more hno_ack, hlim0]
  have hdef0 : deferredRtoOrigin inc'.agreed tr0 = none := by
    have h := TcpLayerTopRowRecovery.append_reaction_of_snoc (deferredRtoOrigin inc'.agreed)
      (fun tr e hr => by
        rcases hr with hq | ⟨_, _, rfl⟩
        · exact TcpLayerTopRowRecovery.deferredRtoOrigin_snoc_quiet inc'.agreed tr e hq
        · unfold deferredRtoOrigin
          rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil])
      [] tr0 (fun e he => Or.inl (hquiet0 e he))
    rw [List.nil_append] at h; exact h
  have hdef : deferredRtoOrigin inc'.agreed (entries inc'.log) = none := by
    rw [hlog']
    exact deferredRtoOrigin_snoc_received_none inc'.agreed tr0 rx more
      (by rw [hpre_proj]; rfl) hdef0
  have hrtoEst : TcpLayerTopRowRecovery.RtoEst finalRow inc' := by
    intro _
    have hc_none : (RttProofs.tcp finalRow.rtt).estimate = none := by
      change (RttProofs.tcp row'.rtt).estimate = none
      simp [RttProofs.tcp, hrtt_none]
    have hl_none : (rtoAfter tcpEndpointConfig.rto inc'.agreed (entries inc'.log)).estimate = none := by
      have happ := rtoAfter_estimate_append tcpEndpointConfig.rto inc'.agreed [] (entries inc'.log)
        (fun e he => by
          rw [hlog', List.mem_append, List.mem_singleton] at he
          rcases he with hset | rfl
          · have hok := hent_ok e hset
            cases e with
            | rtt _ _ => simp [TcpLayerTopHandshakeListenSynTrace.ListenEntryOk] at hok
            | rttCleared _ => simp [TcpLayerTopHandshakeListenSynTrace.ListenEntryOk] at hok
            | _ => exact ⟨(fun _ _ h => by cases h), (fun _ h => by cases h)⟩
          · exact ⟨(fun _ _ h => by cases h), (fun _ h => by cases h)⟩)
      rw [List.nil_append] at happ; exact happ
    rw [hc_none, hl_none]; trivial
  have hlastSend : TcpLayerTopRowRecovery.LastSendLe finalRow inc' :=
    TcpLayerTopRowRecovery.lastSendLe_of_none (by
      unfold lastTextSendAt
      change ((txs inc'.proto).filter _).getLast?.map _ = none
      rw [hproto']; rfl)
  exact TcpLayerTopRowRecovery.RowRecovery.of_presyn
    (notEst := by
      have hf := sndState_synAcked_false_of_ourSyns_nil inc'.agreed inc'.proto (by rw [hproto']; rfl)
      unfold established; rw [hf]; simp)
    (by change row'.send.max.val ≤ row'.send.iss.val; rw [hmax, hiss])
    hlim
    (by change row'.send.max.val ≤ row'.send.una.val; rw [hmax, huna])
    hhandoff
    hdef
    (by rw [hproto']; exact Nat.zero_le 1)
    (TcpLayerTopRowRecovery.karnUnsampled_of_no_sends (by
      rw [hlog']
      intro e he z m' h'
      rcases List.mem_append.mp he with h | h
      · exact (hquiet0 e h).not_sent z m' h'
      · simp only [List.mem_singleton] at h
        subst h
        cases h'))
    hrtoEst
    hlastSend
    (TcpLayerTopRowRecovery.DeferredOriginRowInv.of_clear hhandoff
      (Or.inl (by change row'.timers.retransmit = seq.FAR; exact hret))
      (by
        intro pre hpre
        rw [hlog'] at hpre
        rcases TcpLayerTopRowRecovery.prefix_snoc_cases hpre with hp | rfl
        · obtain ⟨suf, hsuf⟩ := hp
          have h := TcpLayerTopRowRecovery.append_quiet_of_snoc (deferredRtoOrigin inc'.agreed)
            (TcpLayerTopRowRecovery.deferredRtoOrigin_snoc_quiet inc'.agreed) [] pre
            (fun e he => hquiet0 e (by
              change e ∈ entries inc.log
              rw [← hsuf]
              exact List.mem_append_left suf he))
          rw [List.nil_append] at h
          rw [h]
          simp [deferredRtoOrigin, prefixes, prefixesAux]
        · rw [← hlog']; exact hdef)
      (TcpLayerTopRowRecovery.IdleProbeFar.of_far hps_far))
    (TcpLayerTopRowRecovery.UnaSinceFar.of_disarmed
      (by change row'.timers.retransmit = seq.FAR; exact hret))
    (TcpLayerTopRowRecovery.ResentSync.of_fresh
      (by change row'.send.max.val ≤ row'.send.una.val; rw [hmax, huna])
      (by change row'.send_cold.timer_resent_end.val = 0; rw [hsc0]; simp [conn.SendCold.EMPTY_eq])
      (by rw [hlog']; exact TcpLayerTopRowRecovery.timerResentPosition_bit_quiet_received _ _ _ _ hquiet0 _)
      (by change row'.congestion.recovery ≠ .Timeout; rw [hrecov0]; exact fun h0 => nomatch h0))
    (TcpLayerTopRowRecovery.dupIdle_of_zero (by
      have hdup0 : dupAcks inc'.agreed tr0 = 0 := by
        have h := TcpLayerTopRowRecovery.append_reaction_of_snoc (dupAcks inc'.agreed)
          (TcpLayerTopRowRecovery.dupAcks_snoc_reaction inc'.agreed) [] tr0
          (fun e he => Or.inl (hquiet0 e he))
        rw [List.nil_append] at h
        rw [h]; rfl
      have hno_dup : isDuplicateAck inc'.agreed (proj tr0) rx = false := by
        unfold isDuplicateAck; rw [hpre_proj]
        simp [sndState, SndState.init, withPrefix, withPrefixAux]
      rw [hlog', TcpProtoSpec.dupAcks_snoc_received inc'.agreed tr0 rx more, hno_ack, hno_dup, hdup0]
      rfl))
    (TcpLayerTopRowRecovery.FastGate.of_not_fast
      (fun _ hne => absurd (by change row'.send.next = row'.send.max; rw [hnxt, hmax]) hne)
      (fun _ _ ho => hsackIff.mpr ho)
      (fun _ => TcpLayerTopRowRecovery.LimitedOk.of_zero (by
        change row'.send_cold.limited_credit = 0#u8; rw [hsc0]; simp [conn.SendCold.EMPTY_eq]))
      (by change row'.congestion.recovery ≠ .Fast; rw [hrecov0]; exact fun h0 => nomatch h0))
    (by
      intro _ _ _ fast
      change row'.congestion.recovery = .Fast at fast
      rw [hrecov0] at fast
      cases fast)
    (by
      have noIss := TcpLayerTopDataArriveRfcCore.sndState_iss_none_of_ourSyns_nil inc'.agreed inc'.proto
        (by rw [hproto']; rfl)
      unfold earliestOutstanding
      simp [noIss])

/-- `RowReads` for the accepted `SYN-RECEIVED` row. -/
theorem rowReads_accept_syn (laws : TcpStorageLaws mem) {row row' : conn.Conn Bf Rn}
    {mss : Option U16} {ws : Option U8} {sack_perm : fictionet_proto_tcp.segment.Permitted}
    {sg : arrive.Seg} {ends : conn.Ends} {eff : U64} {ts_off : U32}
    {rx : Rx} {inc' : Inc Msg}
    (hlis : row.state = .Listen)
    (hacc : user.Conn.accept_syn
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row mss ws sack_perm sg ends eff = ok row')
    (hmss0 : row'.agreed.send_mss ≠ 0#u64)
    (hhandoff : row'.retrans.first_handoff = conn.FirstHandoff.None)
    (hprobe_seen : row'.retrans.probe_seen = false)
    (hprobe_at : row'.retrans.probe_at = seq.FAR)
    (hproto' : inc'.proto = [.received rx])
    (hece_off : row'.agreed.ecn = conn.Ecn.Off → row'.ecn.ece_owed = false)
    (hchal_win : row'.challenge.window_ms.val ≤ row'.now.val)
    (hchal_cnt : row'.challenge.count = 0#u32)
    (hlogNone : lastReductionOffset inc'.agreed (entries inc'.log) = none)
    (hopened : row.opened = conn.Opened.Passive) :
    row'.state = .SynReceived ∧ RowReads
      { row' with incarnation.send_cold := { row'.send_cold with ts_offset := TcpLayerTopHandshakeConnSpecs.listenOffset row' ts_off } } inc' := by
  let finalRow : conn.Conn Bf Rn :=
    { row' with incarnation.send_cold := { row'.send_cold with ts_offset := TcpLayerTopHandshakeConnSpecs.listenOffset row' ts_off } }
  obtain ⟨actual, ⟨hrun, hst, _, _, _, _, _, _, _, _, hisnDue, _, _, hiss, hunaC, _, hmax, _, hsfin0, _, _, _, _, _, _, _, _, _, _, _, hfin0, _, _, _, _, _, hper0, _, hack0, _⟩, -, hcold, -⟩ :=
    TcpLayerTopHandshakeConnOps.accept_syn_full_spec mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst
      (bufLaw laws) row mss ws sack_perm sg ends eff
  rw [hacc] at hrun; obtain rfl := ok_inj hrun
  obtain ⟨acceptedFacts, _, _, _, earlyFar, hshiftOff, ⟨congMss, congRecovery, congWindow, congSs⟩, _⟩ :=
    TcpLayerTopHandshakeListenSynTrace.accept_syn_with_estimator_spec
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      (bufLaw laws) row row' mss ws sack_perm sg ends eff hlis hacc
  obtain ⟨_, _, _, _, _, accCongWf, _, _, _, _,
      _, _, _, _, _, _, _, _, hprb0,
      _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, hth0, hred0, _, _, _, _, _, _,
      _, _, _, _, hpa_no, _⟩ := acceptedFacts
  have noInitial : (ourSyns inc'.proto).any (·.isInitialSyn) = false := by
    rw [hproto']; simp [ourSyns, txs, Event.tx?]
  have notAwaited : finalRow.incarnation.send_cold.crossing ≠ .Awaited := by
    change row'.send_cold.crossing ≠ .Awaited
    rw [hcold]; simp [conn.SendCold.EMPTY_eq]
  obtain ⟨wnd, marker⟩ := TcpLayerTopRowsInvPlusAccept.unsent_of_tsOffset ts_off
    (TcpLayerTopRowsInvPlusAccept.accept_syn_unsent
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      (bufLaw laws) row row' mss ws sack_perm sg ends eff hacc)
  have hpos : 0 < row'.congestion.mss.val := by
    rw [congMss]
    rcases Nat.eq_zero_or_pos row'.agreed.send_mss.val with h0 | h0
    · exact absurd (UScalar.eq_of_val_eq (by rw [h0]; rfl)) hmss0
    · exact h0
  -- The accepted row is in SYN-RECEIVED.
  refine ⟨hst, RowReads.of_states [.SynReceived] (state_mem_single hst) ?_⟩
  states_rest
  case fin_past_iss =>
    exact finPastIss_of_not_sent (fun at' h => by
      change row'.send.fin = conn.Fin.Sent at' at h; rw [hsfin0] at h; cases h)
  case fast_recover_lt_ru =>
    exact fastRecoverLtRu_of_not_fast (by rw [congRecovery]; intro h; cases h)
  case fast_una_le =>
    exact fastUnaLe_of_not_fast (by rw [congRecovery]; intro h; cases h)
  case timer_resend_cursor =>
    exact timeoutResendCursor_of_not_timeout (by rw [congRecovery]; intro h; cases h)
  case cwnd_le_largest =>
    exact cwndLeLargest_of_iw (Nat.le_of_eq congWindow) accCongWf.1 (by rw [congSs]; decide)
  case cwnd_floor =>
    -- the accept opens ssthresh at the largest window and cwnd at the initial window
    intro _
    have hiw := TcpLayerTopRowReads.le_initialWindow finalRow.congestion.mss.val
    have hm := accCongWf.1
    refine ⟨by rw [congSs]; exact Nat.le_trans hm (by decide), fun _ => by rw [congWindow]; exact hiw, ?_⟩
    exact Or.inl hprobe_at
  case iss_guard =>
    exact TcpLayerTopRowReads.issGuard_of_iw (row := finalRow) hth0 hpos congWindow
  case mss_pos =>
    exact TcpLayerTopRowReads.mssPos_of_pos (row := finalRow) hpos
  case ka_off_probes =>
    exact kaOffProbes_of_zero hprb0
  case ecn_off_quiet =>
    exact fun _ hoff => hece_off hoff
  case ecn_may_mark =>
    exact fun _ _ ready _ => by
      have sent := ready hst
      change row'.send.iss.val < row'.send.max.val at sent
      rw [hiss, hmax] at sent
      exact (Nat.lt_irrefl _ sent).elim
  case challenge_sync =>
    exact challengeSync_of_zero hchal_win hchal_cnt
  case probe_sync =>
    exact fun _ => by
      change (row'.retrans.probe_seen = true ↔ _) ∧
        (row'.probe_answered = conn.Answered.Yes → row'.retrans.probe_seen = true)
      rw [hprobe_seen, hpa_no, hproto']
      exact ⟨by simp [withPrefix, withPrefixAux], fun h => by cases h⟩
  case crossing_taken =>
    exact crossingTaken_of_no_initialSyn noInitial
  case crossing_awaited =>
    exact crossingAwaited_of_not_awaited notAwaited
  case unsent_wnd =>
    exact wnd
  case unsent_crossing =>
    exact marker
  case awaited_syns =>
    exact awaitedSyns_of_not_awaited notAwaited
  case reopened_settled =>
    exact reopenedSettled_of_not_awaited notAwaited
  case fin_ack_owed =>
    exact finAckOwed_of_not_fin (by change row'.recv.fin = false; exact hfin0)
  case awaited_fresh =>
    exact awaitedFresh_of_not_awaited notAwaited
  case synrecv_max =>
    exact synRecvMaxLe_of_le (by change row'.send.max.val ≤ row'.send.iss.val + 1; rw [hmax, hiss]; omega)
  case awaited_open =>
    exact awaitedOpen_of_not_awaited notAwaited
  case awaited_quiet =>
    exact awaitedQuiet_of_not_awaited notAwaited
  case syn_unseen =>
    exact synUnseen_of_probe_false (by change row'.retrans.probe_seen = false; exact hprobe_seen)
  case synack_head =>
    exact synackHead_of_head (by
      unfold TcpLayerTopRowSynUnacked.SynAckOwedHead
      rw [hproto']
      exact TcpLayerTopRowSynUnacked.head_single_received _ _)
  case shift_off =>
    exact fun _ _ off => hshiftOff off
  case synack_ack =>
    exact synAckAck_of_max (by change row'.send.max = row'.send.iss; rw [hmax, hiss])
  case first_syn_ack =>
    exact firstSynAck_of_gone_unsent
      (by change row'.send_cold.first_syn_ack = .Gone; rw [hcold]; simp [conn.SendCold.EMPTY_eq])
      (Or.inr (by change row'.send.max = row'.send.iss; rw [hmax, hiss]))
  case seat_reads =>
    exact seatReads_of_zero (by change row'.ecn.reduced_until = 0#u64; exact hred0)
      (by change row'.retrans.first_handoff = .None; exact hhandoff)
      (by change row'.ecn.timer_hold = false; exact hth0) hlogNone
      (by have h := TcpLayerTopRowReads.lt_initialWindow hpos; rw [← congWindow] at h; exact h)
  case syn_recv_unheld =>
    exact synRecvUnheld_of_clear (by change row'.ecn.timer_hold = false; exact hth0)
  case syn_timers_quiet =>
    exact synTimersQuiet_of_vals (by change row'.timers.ack = seq.FAR; exact hack0)
      (by change row'.timers.persist = seq.FAR; exact hper0)
      (by change row'.probes_unanswered = 0#u8; exact hprb0)
  case isn_due_passive =>
    exact isnDuePassive_of_passive (by
      change row'.opened = conn.Opened.Passive
      rw [TcpLayerTopHandshakeConnOps.accept_syn_opened mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst (bufLaw laws) row row' mss ws sack_perm sg ends eff
        hacc]
      exact hopened)
  case syn_recv_fresh =>
    exact synRecvFresh_of_cong
      { mss_eq := congMss
        not_fast := by rw [congRecovery]; intro h; cases h
        prev_loss_zero := by change row'.send_cold.prev_loss_end = 0#u64; rw [hcold]; simp [conn.SendCold.EMPTY_eq]
        iw_cap := Nat.le_of_eq congWindow
        early_far := earlyFar
        recover_unsent := fun _ due => absurd hisnDue due }
  case rto_armed =>
    exact rtoArmed_of_una_eq_max
      (by change row'.send.una = row'.send.max; rw [hunaC, hmax])
  case syn_recv_lost =>
    exact synRecvLost_of_fresh (by rw [hproto']; rfl)
      (by rw [hproto']; exact synLost_single _) 

/-- `RowRecords` for the accepted `SYN-RECEIVED` row. -/
theorem rowRecords_accept_syn {row row' : conn.Conn Bf Rn}
    {mss : Option U16} {ws : Option U8} {sack_perm : fictionet_proto_tcp.segment.Permitted}
    {sg : arrive.Seg} {ends : conn.Ends} {eff : U64} {ts_off : U32}
    {bound : conn.Bound} {inc inc' : Inc Msg} {rx : Rx} {more : RecvMore}
    (hlis : row.state = .Listen)
    (hacc : user.Conn.accept_syn
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row mss ws sack_perm sg ends eff = ok row')
    (hmss0 : row'.agreed.send_mss ≠ 0#u64)
    (hhandoff : row'.retrans.first_handoff = conn.FirstHandoff.None)
    (hprobe_seen : row'.retrans.probe_seen = false)
    (hprobe_at : row'.retrans.probe_at = seq.FAR)
    (hent_ok : ∀ e ∈ entries inc.log, TcpLayerTopHandshakeListenSynTrace.ListenEntryOk bound e)
    (hproto0 : inc.proto = [])
    (hlog' : entries inc'.log = entries inc.log ++ [.received rx more])
    (hproto' : inc'.proto = [.received rx])
    (hece_off : row'.agreed.ecn = conn.Ecn.Off → row'.ecn.ece_owed = false)
    (hchal_win : row'.challenge.window_ms.val ≤ row'.now.val)
    (hchal_cnt : row'.challenge.count = 0#u32)
    (hopened : row.opened = conn.Opened.Passive) :
    row'.state = .SynReceived ∧ RowRecords (runsLaw laws)
      { row' with incarnation.send_cold := { row'.send_cold with ts_offset := TcpLayerTopHandshakeConnSpecs.listenOffset row' ts_off } } inc' := by
  obtain ⟨state, reads⟩ := rowReads_accept_syn laws (ts_off := ts_off) hlis hacc hmss0 hhandoff hprobe_seen hprobe_at hproto' hece_off hchal_win hchal_cnt
     (by
       -- the LISTEN log holds only calls (`ListenEntryOk`), then the SYN: no reduction
       rw [hlog']
       refine TcpLayerTopRowReads.lastReductionOffset_append_noRed _ _ _ ?_
         (TcpLayerTopRowReads.noRed_cons True.intro TcpLayerTopRowReads.noRed_nil)
       have h0 := TcpLayerTopRowReads.lastReductionOffset_append_noRed inc'.agreed [] (entries inc.log)
         rfl (fun e he => by
           have hok := hent_ok e he
           cases e with
           | wire w => exact False.elim hok
           | timerExpired _ => exact False.elim hok
           | lossDetected _ _ => exact False.elim hok
           | congestion _ _ => exact False.elim hok
           | _ => trivial)
       rw [List.nil_append] at h0
       exact h0) hopened
  exact ⟨state, rowRecovery_accept_syn laws hlis hacc hhandoff hent_ok hproto0 hlog' hproto', reads,
    rowPathCong_accept_syn laws hacc hproto', rowSackCong_accept_syn hacc hproto'⟩

/-- `LastRecords` for the accepted `SYN-RECEIVED` row against `init ++ [inc']`. -/
theorem lastRecords_accept_syn {row row' : conn.Conn Bf Rn}
    {mss : Option U16} {ws : Option U8} {sack_perm : fictionet_proto_tcp.segment.Permitted}
    {sg : arrive.Seg} {ends : conn.Ends} {eff : U64} {ts_off : U32}
    {bound : conn.Bound} {init : List (Inc Msg)} {inc inc' : Inc Msg} {rx : Rx} {more : RecvMore}
    (hlis : row.state = .Listen)
    (hftw : row.reopen.from_tw = false)
    (hacc : user.Conn.accept_syn
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row mss ws sack_perm sg ends eff = ok row')
    (hmss0 : row'.agreed.send_mss ≠ 0#u64)
    (hhandoff : row'.retrans.first_handoff = conn.FirstHandoff.None)
    (hprobe_seen : row'.retrans.probe_seen = false)
    (hprobe_at : row'.retrans.probe_at = seq.FAR)
    (hent_ok : ∀ e ∈ entries inc.log, TcpLayerTopHandshakeListenSynTrace.ListenEntryOk bound e)
    (hproto0 : inc.proto = [])
    (hlog' : entries inc'.log = entries inc.log ++ [.received rx more])
    (hproto' : inc'.proto = [.received rx])
    (hece_off : row'.agreed.ecn = conn.Ecn.Off → row'.ecn.ece_owed = false)
    (hchal_win : row'.challenge.window_ms.val ≤ row'.now.val)
    (hchal_cnt : row'.challenge.count = 0#u32)
    (hopened : row.opened = conn.Opened.Passive) :
    LastRecords (runsLaw laws)
      { row' with incarnation.send_cold := { row'.send_cold with ts_offset := TcpLayerTopHandshakeConnSpecs.listenOffset row' ts_off } }
      (init ++ [inc']) := by
  obtain ⟨acceptedFacts, _, _, _, _⟩ :=
    TcpLayerTopHandshakeListenSynTrace.accept_syn_with_estimator_spec
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      (bufLaw laws) row row' mss ws sack_perm sg ends eff hlis hacc
  obtain ⟨_, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _,
      _, hro_eq, _⟩ := acceptedFacts
  obtain ⟨state, records⟩ :=
    rowRecords_accept_syn (ts_off := ts_off) hlis hacc hmss0 hhandoff hprobe_seen hprobe_at hent_ok hproto0 hlog' hproto' hece_off
      hchal_win hchal_cnt hopened
  exact LastRecords.snoc records
    (SavedEst.of_not_from_tw (by
      change row'.reopen.from_tw = false
      rw [hro_eq]; exact hftw))
    (fun _ waiting => by
      change row'.state = .FinWait2 at waiting
      rw [state] at waiting
      cases waiting)

end

#print axioms tcpTopRel_replace_recv_buf_free_with
#print axioms arrive_closed_port_untaken_plus
#print axioms arrive_listen_reset_full_with
#print axioms arrive_listen_reset_full_plus
#print axioms rowRecovery_accept_syn
#print axioms rowReads_accept_syn
#print axioms rowRecords_accept_syn
#print axioms lastRecords_accept_syn
end TcpLayerTopRowsInvPlusArrive
