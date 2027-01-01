import TcpLayer.Lemmas.RowsInvPlus.Arrive.WaitRecords
import TcpLayer.Lemmas.RowsInvPlus.Arrive.WaitReceipt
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
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Arrive.Over
import TcpLayer.Lemmas.Data.Arrive.RfcCore.Endpoint
import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveTransportGroup
import TcpLayer.Lemmas.Handshake.Arrive.Dispatch.ArriveTransportUntakenWith
import TcpLayer.Lemmas.Handshake.Arrive.Dispatch.ObserveListenerIgnoredSegment
import TcpLayer.Lemmas.Handshake.Arrive.Dispatch.StepHostNonConnWithRec
import TcpLayer.Lemmas.Handshake.Arrive.ListenSyn.ZeroMss.ReplaceListenerAfterZeroMss
import TcpLayer.Lemmas.Handshake.Conn.Ops.AcceptSynFullSpec
import TcpLayer.Lemmas.Handshake.Conn.Ops.AcceptSynSpec
import TcpLayer.Lemmas.Handshake.Listen.Backpressure
import TcpLayer.Lemmas.Handshake.Listen.SynTrace.AcceptSynStamps
import TcpLayer.Lemmas.Handshake.Listen.SynTrace.EndpointTraceUntimedAndNoPendingSnocListenSyn
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.RowsInvPlus.Arrive.ArriveOblRecordsOfRowsSame
import TcpLayer.Lemmas.RowsInvPlus.Arrive.LastRecordsAcceptSyn
import TcpLayer.Lemmas.RowsInvPlus.Arrive.ReplaceListenRowNowWith
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Rto.Specs
import TcpLayer.Lemmas.Timers.Tick.Frame
import TcpLayer.Lemmas.Timers.Tick.Slot
import TcpLayer.Lemmas.Cookie.Tag
import TcpLayer.Step.Handshake.Arrive.Cookie.SeatsAt

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopHandshakeSpecs TcpLayerTopHandshakeRowSpecs TcpLayerTopHandshakeConnSpecs
open TcpLayerTopHandshakeHostSpecs TcpLayerTopHandshakeArriveBase
open TcpLayerTopHandshakeArriveDispatch
open TcpLayerTopHandshakeArriveListenSyn TcpLayerTopHandshakeListenBackpressure
open TcpLayerTopRowsInvPlus TcpLayerTopArriveOver TcpLayerTopRowReads
open TcpLayerTopRowRecovery TcpLayerTopRowPath TcpLayerTopRowSack
open TcpLayerScoreboard (ok_inj bind_ok_inv ok_of_spec)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopRowsInvPlusArrive

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

section

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize}

/-- A row whose receive buffer changed only outside the held octets keeps the relation and the witness `cs`. -/
theorem tcpTopRel_replace_recv_buf_free_with {s_a s_b : Tcp M Bf Rn Rw Ow}
    {l' : List (CallsEv Msg)} {h' : List LayerEv} {cs : Nat → List (Inc Msg)}
    (at_ : Usize) (row : conn.Conn Bf Rn) (r_buf : ring.Ring Bf)
    (hearly0 : row.early.len = 0#usize)
    (hbuf_len : r_buf.size = row.recv_buffer.size)
    (hbuf_view : ((bufLaw laws).view r_buf.storage).length = ((bufLaw laws).view row.recv_buffer.storage).length)
    (hbuf_st : r_buf.start = row.recv_buffer.start)
    (hbuf_rl : r_buf.len = row.recv_buffer.len)
    (hbyte_eq : ∀ k < row.recv_buffer.len.val,
      ringByteAt (bufLaw laws) r_buf k = ringByteAt (bufLaw laws) row.recv_buffer k)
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
    (hR : TcpTopRel mem laws config key cookieKey deviceMtu s_b l' h')
    (hreads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l') cs (tcpCookieTags cookieKey))
    (hrows : RowsInv mem laws config key cookieKey deviceMtu s_b cs l')
    (hnb : NotBeforeInv deviceMtu mem laws s_b cs l') (hdue : DueInv deviceMtu mem laws s_b cs l')
    (hs'_gen : s_a.generation = s_b.generation := by first | rfl | assumption)
    (hs'_ck : s_a.cookies = s_b.cookies := by first | rfl | assumption)
    (hs'_dev : s_a.device_mtu = s_b.device_mtu := by first | rfl | assumption) :
    TcpTopRel mem laws config key cookieKey deviceMtu s_a l' h' ∧ RowsInv mem laws config key cookieKey deviceMtu s_a cs l' ∧
      NotBeforeInv deviceMtu mem laws s_a cs l' ∧ DueInv deviceMtu mem laws s_a cs l' := by
  let row2 : conn.Conn Bf Rn := { row with recv_buffer := r_buf }
  have places : TcpLayerTopStart.placesOf laws row2 = TcpLayerTopStart.placesOf laws row := by
    have len : Slice.len ((bufLaw laws).view r_buf.storage) = Slice.len ((bufLaw laws).view row.recv_buffer.storage) :=
      UScalar.eq_of_val_eq (by rw [Slice.len_val, Slice.len_val, hbuf_view])
    simp only [TcpLayerTopStart.placesOf, row2, len]
  have hboard_nil : TcpLayerSackInv.boardOf ((runsLaw laws).view row.early.rows) row.early.len = [] := by
    rw [hearly0]; simp [TcpLayerSackInv.boardOf]
  have hrm_iff : ∀ inc,
      RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ row) row2 inc ↔
      RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ row) row inc := by
    intro inc
    constructor <;> intro hrm
    · exact
        { hrm with
          window_probe_sync := hrm.window_probe_sync.row_frame (fun four up => ⟨four, up⟩) rfl (TcpEffect.probing_frame rfl rfl)
          ack_allowance_sync := fun hf hns => by
            have h := hrm.ack_allowance_sync hf hns; dsimp only [row2, OfferOpens] at h ⊢
            rwa [hbuf_len, hbuf_rl] at h
          recv_buf_bytes := fun hf hns => by
            obtain ⟨h1, h2, h3, h4⟩ := hrm.recv_buf_bytes hf hns
            dsimp only [row2] at h1 h2 h3 h4; rw [hbuf_rl] at h1 h4
            exact ⟨h1, h2, h3, fun held k hk => by rw [← hbyte_eq k hk]; exact h4 held k hk⟩
          recv_early_bytes := fun _ _ r hr => by rw [hboard_nil] at hr; cases hr
          syn_sent_syns := fun hs o ho => by
            have h := hrm.syn_sent_syns hs o ho; dsimp only [row2] at h; rwa [hbuf_len] at h }
    · exact
        { hrm with
          window_probe_sync := hrm.window_probe_sync.row_frame (fun four up => ⟨four, up⟩) rfl (TcpEffect.probing_frame rfl rfl)
          ack_allowance_sync := fun hf hns => by
            have h := hrm.ack_allowance_sync hf hns; dsimp only [row2, OfferOpens] at h ⊢
            rwa [hbuf_len, hbuf_rl]
          recv_buf_bytes := fun hf hns => by
            obtain ⟨h1, h2, h3, h4⟩ := hrm.recv_buf_bytes hf hns
            dsimp only [row2]; rw [hbuf_rl]
            exact ⟨h1, h2, h3, fun held k hk => by rw [hbyte_eq k hk]; exact h4 held k hk⟩
          recv_early_bytes := fun _ _ r hr => by
            dsimp only [row2] at hr; rw [hboard_nil] at hr; cases hr
          syn_sent_syns := fun hs o ho => by
            have h := hrm.syn_sent_syns hs o ho; dsimp only [row2]; rwa [hbuf_len] }
  have hact_iff : ∀ inc,
      TcpLayerTopTimersTickSlot.ActiveAt deviceMtu laws cs l' at_ row2 inc ↔
      TcpLayerTopTimersTickSlot.ActiveAt deviceMtu laws cs l' at_ row inc := fun inc =>
    ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h2, (hrm_iff inc).mp h3⟩,
     fun ⟨h1, h2, h3⟩ => ⟨h1, h2, (hrm_iff inc).mpr h3⟩⟩
  refine TcpLayerTopTimersTickFrame.rel_of_slot_update_with_records hR hreads hrows hnb hdue hslot_b
    { clock := h_clk, owed := h_o, owed_start := h_os, owed_len := h_ol, key_eq := h_k, turn := h_t,
      deferred_mask := h_dm, deferred_at := h_da, count := hcnt_ab, other := h_rne, at_row := h_rat_a }
    (fun h => h_rep.trans h) (fun h => h_adv.trans h) rfl rfl rfl rfl rfl rfl rfl rfl
    (fun inc hrm => (hrm_iff inc).mpr hrm) (hplaces := places) (fun hinv => ?_)
  rw [h_clk, h_rep, h_adv]
  exact
    { hinv with
      rx_shift_eq := by dsimp only [row2]; rw [hbuf_len]; exact hinv.rx_shift_eq
      pre_sync_clean := by dsimp only [row2]; rw [hbuf_rl]; exact hinv.pre_sync_clean
      slot_wf := by
        have hwf := hinv.slot_wf
        refine { hwf with
            recv_ring := by dsimp only [row2]; unfold RingSized; rw [hbuf_len, hbuf_st, hbuf_rl]; exact hwf.recv_ring
            stored := hwf.stored.kept places id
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
        dsimp only [row2]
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
      window_waits := fun inc ha => (hinv.window_waits inc ((hact_iff inc).mp ha)).of_frame id
      fin_queued_progress := fun inc ha => hinv.fin_queued_progress inc ((hact_iff inc).mp ha)
      fin_queued_ready := fun inc ha => hinv.fin_queued_ready inc ((hact_iff inc).mp ha)
      text_kept := fun inc ha => (hinv.text_kept inc ((hact_iff inc).mp ha)).of_frame id
      resend_kept := fun inc ha => (hinv.resend_kept inc ((hact_iff inc).mp ha)).of_frame id
      unsent_progress := fun inc ha => hinv.unsent_progress inc ((hact_iff inc).mp ha)
      pending_report_pullable := fun inc ha => hinv.pending_report_pullable inc ((hact_iff inc).mp ha) }

theorem arrive_closed_port_untaken_waits {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv}
    (now : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (srcA dstA : fictionet_core.addresses.Address)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) (syns : Syns) (traffic : U8)
    (segIn : TcpProtoSpec.SegmentIn)
    (decoded : fictionet_proto_tcp.segment.Decoded) (seg : TcpProtoSpec.Segment)
    (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (hprep : 0 < s.owed_len.val → OwesReply mem s now)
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
      Tcp.take mem s net bytes syns traffic now s.device_mtu = ok (r, s') →
      Tcp.arrive_ready mem s now (.Upward (.Transport proto dg)) = ok (.Done, s'))
    (hans : TcpLayerCookieCongr.OverflowUntaken mem laws s now net decoded bytes deviceMtu) :
    TcpLayerTopJoin.ArriveWithWaits mem laws config key cookieKey deviceMtu s l h now
      (.Upward (.Transport proto dg)) :=
  TcpLayerTopJoin.arrive_with_waits_of_rows_same H fun _ =>
    arrive_transport_untaken_with now proto dg srcA dstA net bytes syns traffic segIn decoded seg
      H.toRel hprep hnet_of hdec hign hfull hfind hrec_raw hseg_hdr hbytes_eq hbelow_eq htake_arr
      (hans := hans)

/-- A segment that owes a reset, with the reply queue full: not taken, and the witness `cs` stays. -/
theorem arrive_listen_reset_full_with {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv}
    (now : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (srcA dstA : fictionet_core.addresses.Address)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) (syns : Syns) (traffic : U8)
    (segIn : TcpProtoSpec.SegmentIn) (decoded : fictionet_proto_tcp.segment.Decoded)
    (at_ : Usize) (row : conn.Conn Bf Rn)
    (hRel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (hprep : 0 < s.owed_len.val → OwesReply mem s now)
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
    (addresses : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (srcA, dstA))
    (data : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (synsRead : syns_of dg = ok syns)
    (unicast : ((match dg.delivery with | .Unicast => false | _ => true) ||
      (netSwap (netOf net)).localGroup) = false)
    (hbytes_eq : segIn.bytes = tcpOcts bytes.val)
    (hbelow_eq : tcpReading.below (downs h) (.record (.Upward (.Transport proto dg))) =
      .host (.segment (tcpToAddr srcA) (tcpToAddr dstA) segIn))
    (htake_arr : ∀ (r : Arrived) (s' : Tcp M Bf Rn Rw Ow),
      Tcp.take mem s net bytes syns traffic now s.device_mtu = ok (r, s') →
      Tcp.arrive_ready mem s now (.Upward (.Transport proto dg)) = ok (.Done, s'))
    {cs : Nat → List (Inc Msg)}
    (hreads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hrows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hnb : NotBeforeInv deviceMtu mem laws s cs l) (hdue : DueInv deviceMtu mem laws s cs l)
    (v6ev : TcpLayerCookieListenSplit.SeatsAt mem s now proto dg net bytes decoded deviceMtu →
      TcpEffect.V6Device net deviceMtu)
    (free : FreeToTick mem s (TcpLayerStepClock.effNow s now) (.Upward (.Transport proto dg)) := by assumption) :
    ArriveOblOver mem config key cookieKey deviceMtu
      (TcpLayerTopJoin.WaitRecords mem laws config key cookieKey deviceMtu s cs l)
      s l h now (.Upward (.Transport proto dg)) :=
  arrive_listen_reset_full_of_guard_with (v6ev := v6ev) now proto dg srcA dstA net bytes syns traffic segIn decoded
    at_ row hRel hprep hnet_of hdec hign hfind hslot hlis hfull hbytes_eq hbelow_eq
    (Or.inl ⟨hrst, hack, addresses, data, synsRead, unicast, free⟩)
    htake_arr hreads hrows hnb hdue

theorem arrive_listen_reset_full_plus {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv}
    (now : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (srcA dstA : fictionet_core.addresses.Address)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) (syns : Syns) (traffic : U8)
    (segIn : TcpProtoSpec.SegmentIn) (decoded : fictionet_proto_tcp.segment.Decoded)
    (at_ : Usize) (row : conn.Conn Bf Rn)
    (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (hprep : 0 < s.owed_len.val → OwesReply mem s now)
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
    (addresses : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (srcA, dstA))
    (data : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (synsRead : syns_of dg = ok syns)
    (unicast : ((match dg.delivery with | .Unicast => false | _ => true) ||
      (netSwap (netOf net)).localGroup) = false)
    (hbytes_eq : segIn.bytes = tcpOcts bytes.val)
    (hbelow_eq : tcpReading.below (downs h) (.record (.Upward (.Transport proto dg))) =
      .host (.segment (tcpToAddr srcA) (tcpToAddr dstA) segIn))
    (htake_arr : ∀ (r : Arrived) (s' : Tcp M Bf Rn Rw Ow),
      Tcp.take mem s net bytes syns traffic now s.device_mtu = ok (r, s') →
      Tcp.arrive_ready mem s now (.Upward (.Transport proto dg)) = ok (.Done, s'))
    (v6ev : TcpLayerCookieListenSplit.SeatsAt mem s now proto dg net bytes decoded deviceMtu →
      TcpEffect.V6Device net deviceMtu)
    (free : FreeToTick mem s (TcpLayerStepClock.effNow s now) (.Upward (.Transport proto dg)) := by assumption) :
    TcpLayerTopJoin.ArriveWithWaits mem laws config key cookieKey deviceMtu s l h now (.Upward (.Transport proto dg)) :=
  TcpLayerTopJoin.arrive_with_waits_of_records H fun _ =>
    arrive_listen_reset_full_with (v6ev := v6ev) now proto dg srcA dstA net bytes syns traffic segIn decoded
      at_ row H.toRel hprep hnet_of hdec hign hfind hslot hlis hfull hrst hack addresses data synsRead
      unicast hbytes_eq hbelow_eq htake_arr


/-! ## A segment that does not decode -/

theorem arrive_transport_discarded_same_records {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv}
    (now eff : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (srcA dstA : fictionet_core.addresses.Address)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8)
    (segIn : TcpProtoSpec.SegmentIn) (decErr : fictionet_proto_tcp.segment.DecodeError)
    (hRel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (heff : eff.val = max s.clock.val (callTime now))
    (hhost_le : ∀ a ∈ toHostLog l, ∀ ta, a.time = some ta →
      ta ≤ (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
    (harr : Tcp.arrive_ready mem s now (.Upward (.Transport proto dg)) = ok (.Done, { s with clock := eff }))
    (hbytes_eq : segIn.bytes = tcpOcts bytes.val)
    (hloc_eq : segIn.ip.localAddress = tcpToAddr dstA)
    (hnet_pair : ∀ sp dp : UInt16,
      HostForm.network ⟨⟨tcpToAddr dstA, dp⟩, ⟨tcpToAddr srcA, sp⟩⟩ =
        some (netSwap (netOf net)))
    (hbelow_eq : tcpReading.below (downs h) (.record (.Upward (.Transport proto dg))) =
      .host (.segment (tcpToAddr srcA) (tcpToAddr dstA) segIn))
    (hrec_raw : TcpProtoSpec.Received (netOf net) (tcpOcts bytes.val)
      (.drop (decodeErrorOf decErr)))
    {cs : Nat → List (Inc Msg)}
    (hreads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hrows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hnb : NotBeforeInv deviceMtu mem laws s cs l) (hdue : DueInv deviceMtu mem laws s cs l) :
    TakenOver mem config key cookieKey deviceMtu
      (fun s' l' h' => TcpTopRel mem laws config key cookieKey deviceMtu s' l' h' ∧
        RecordsStep mem laws config key cookieKey deviceMtu s cs s' l') s l h now (.Upward (.Transport proto dg)) :=
  (TcpLayerTopHandshakeArriveBase.arrive_transport_discarded_same_with now eff proto dg srcA dstA
      net bytes segIn decErr hRel heff hhost_le harr hbytes_eq hloc_eq hnet_pair hbelow_eq hrec_raw
      hreads hrows hnb hdue).mono
    fun _ _ _ kept => kept.records

theorem arrive_transport_discarded_same_plus {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv}
    (now eff : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (srcA dstA : fictionet_core.addresses.Address)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8)
    (segIn : TcpProtoSpec.SegmentIn) (decErr : fictionet_proto_tcp.segment.DecodeError)
    (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (heff : eff.val = max s.clock.val (callTime now))
    (hhost_le : ∀ a ∈ toHostLog l, ∀ ta, a.time = some ta →
      ta ≤ (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
    (harr : Tcp.arrive_ready mem s now (.Upward (.Transport proto dg)) = ok (.Done, { s with clock := eff }))
    (hbytes_eq : segIn.bytes = tcpOcts bytes.val)
    (hloc_eq : segIn.ip.localAddress = tcpToAddr dstA)
    (hnet_pair : ∀ sp dp : UInt16,
      HostForm.network ⟨⟨tcpToAddr dstA, dp⟩, ⟨tcpToAddr srcA, sp⟩⟩ =
        some (netSwap (netOf net)))
    (hbelow_eq : tcpReading.below (downs h) (.record (.Upward (.Transport proto dg))) =
      .host (.segment (tcpToAddr srcA) (tcpToAddr dstA) segIn))
    (hrec_raw : TcpProtoSpec.Received (netOf net) (tcpOcts bytes.val)
      (.drop (decodeErrorOf decErr))) :
    TakenOver mem config key cookieKey deviceMtu (TcpTopInvPlus mem laws config key cookieKey deviceMtu) s l h now
      (.Upward (.Transport proto dg)) :=
  .plus H fun _ reads rows notBefore due =>
    arrive_transport_discarded_same_records now eff proto dg srcA dstA net bytes segIn decErr H.toRel
      heff hhost_le harr hbytes_eq hloc_eq hnet_pair hbelow_eq hrec_raw reads rows notBefore due

/-! ## A decoded group arrival -/

theorem arrive_transport_group_records {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv}
    (now eff : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (src dst : fictionet_core.addresses.Address)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8)
    (input : TcpProtoSpec.SegmentIn) (seg : TcpProtoSpec.Segment)
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (effVal : eff.val = max s.clock.val (callTime now))
    (hostTime : ∀ e ∈ toHostLog l, ∀ t, e.time = some t →
      t ≤ (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
    (arrived : Tcp.arrive_ready mem s now (.Upward (.Transport proto dg)) =
      ok (.Done, { s with clock := eff }))
    (group : input.facts.broadcastDestination = true)
    (inputBytes : input.bytes = tcpOcts bytes.val)
    (localAddress : input.ip.localAddress = tcpToAddr dst)
    (pairNet : ∀ sp dp : UInt16,
      HostForm.network ⟨⟨tcpToAddr dst, dp⟩, ⟨tcpToAddr src, sp⟩⟩ =
        some (netSwap (netOf net)))
    (below : tcpReading.below (downs h) (.record (.Upward (.Transport proto dg))) =
      .host (.segment (tcpToAddr src) (tcpToAddr dst) input))
    (wire : TcpProtoSpec.Received (netOf net) (tcpOcts bytes.val) (.accept seg))
    {cs : Nat → List (Inc Msg)}
    (hreads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hrows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hnb : NotBeforeInv deviceMtu mem laws s cs l) (hdue : DueInv deviceMtu mem laws s cs l) :
    TakenOver mem config key cookieKey deviceMtu
      (fun s' l' h' => TcpTopRel mem laws config key cookieKey deviceMtu s' l' h' ∧
        RecordsStep mem laws config key cookieKey deviceMtu s cs s' l') s l h now (.Upward (.Transport proto dg)) :=
  (TcpLayerTopHandshakeArriveBase.arrive_transport_group_with now eff proto dg src dst net bytes
      input seg rel effVal hostTime arrived group inputBytes localAddress pairNet below wire
      hreads hrows hnb hdue).mono fun _ _ _ kept => kept.records

theorem arrive_transport_group_plus {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv}
    (now eff : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (src dst : fictionet_core.addresses.Address)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8)
    (input : TcpProtoSpec.SegmentIn) (seg : TcpProtoSpec.Segment)
    (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (effVal : eff.val = max s.clock.val (callTime now))
    (hostTime : ∀ e ∈ toHostLog l, ∀ t, e.time = some t →
      t ≤ (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
    (arrived : Tcp.arrive_ready mem s now (.Upward (.Transport proto dg)) =
      ok (.Done, { s with clock := eff }))
    (group : input.facts.broadcastDestination = true)
    (inputBytes : input.bytes = tcpOcts bytes.val)
    (localAddress : input.ip.localAddress = tcpToAddr dst)
    (pairNet : ∀ sp dp : UInt16,
      HostForm.network ⟨⟨tcpToAddr dst, dp⟩, ⟨tcpToAddr src, sp⟩⟩ =
        some (netSwap (netOf net)))
    (below : tcpReading.below (downs h) (.record (.Upward (.Transport proto dg))) =
      .host (.segment (tcpToAddr src) (tcpToAddr dst) input))
    (wire : TcpProtoSpec.Received (netOf net) (tcpOcts bytes.val) (.accept seg)) :
    TakenOver mem config key cookieKey deviceMtu (TcpTopInvPlus mem laws config key cookieKey deviceMtu) s l h now
      (.Upward (.Transport proto dg)) :=
  .plus H fun _ reads rows notBefore due =>
    arrive_transport_group_records now eff proto dg src dst net bytes input seg H.toRel effVal
      hostTime arrived group inputBytes localAddress pairNet below wire reads rows notBefore due

/-- `step_host_reply_owe` at a named witness `cs`. -/
theorem step_host_reply_owe_with {s s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h xs : List LayerEv} (now eff : U64) (ev : CallsEv Msg) (he : HostEv Msg)
    (arr : HostForm.Arriving) {diffserv : Nat} (r_seg : TcpProtoSpec.Segment) (bs : TcpProtoSpec.Bytes)
    (item : Owed)
    (hRel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (heff : eff.val = max s.clock.val (callTime now))
    (hthl_ev : toHostLog [ev] = [he])
    (hnc : ∀ nm x, he ≠ .conn nm x)
    (htime_ev : ev.time = some ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now))
    (htime_he : he.time = some ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now))
    (howed_ev : ∀ st, HostCalls.owedStep st ev = some { st with replies := st.replies ++ [.reply arr diffserv r_seg bs] })
    (hrep_ev : ∀ prs, HostCalls.reportsStep prs ev = some prs)
    (hne_def : ∀ td nm, ev ≠ .deferred td nm)
    (hevok : ∀ cs,
      HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey) →
      RowsInv mem laws config key cookieKey deviceMtu s cs l →
      EvOk (tcpNamedConfigOf config.receive_bytes deviceMtu key).host.mmsSAtOpen cs (toHostLog l) he (tcpNamedConfigOf config.receive_bytes deviceMtu key).host.dropListenSynFin
        ((tcpCookieTags cookieKey).map fun tag => ⟨tag, (tcpNamedConfigOf config.receive_bytes deviceMtu key).host.mmsR,
            tcpEndpointConfig.diffserv⟩))
    (hnot_ref : ∀ t0 aw la, he ≠ .refused t0 aw la .portInUse)
    (hbelow : ev.below = tookBelow tcpReading h xs)
    (habove : ev.above = tookAbove tcpReading h xs)
    (hup : List.Forall₂ tcpReading.up (ups xs) ev.up)
    (hdown : List.Forall₂ tcpReading.down (downs xs) ev.down)
    (hs'_rows : s'.rows = s.rows) (hs'_key : s'.key = s.key) (hs'_turn : s'.turn = s.turn)
    (hs'_rep : s'.reports_owed = s.reports_owed) (hs'_adv : s'.advice_owed = s.advice_owed)
    (hs'_dmask : s'.deferred_mask = s.deferred_mask) (hs'_dat : s'.deferred_at = s.deferred_at)
    (hs'_clk : s'.clock = eff)
    (hs'_start : s'.owed_start = s.owed_start)
    (hs'_cap : ((owedLaw laws).view s'.owed).length = ((owedLaw laws).view s.owed).length)
    (hs'_len : s'.owed_len.val = s.owed_len.val + 1)
    (hs'_lt : s.owed_len.val < ((owedLaw laws).view s.owed).length)
    (hs'_old : ∀ k, k < s.owed_len.val →
      ((owedLaw laws).view s'.owed).val[(s.owed_start.val + k) % ((owedLaw laws).view s.owed).length]? =
        ((owedLaw laws).view s.owed).val[(s.owed_start.val + k) % ((owedLaw laws).view s.owed).length]?)
    (hs'_new : ((owedLaw laws).view s'.owed).val[(s.owed_start.val + s.owed_len.val) % ((owedLaw laws).view s.owed).length]? = some item)
    (hmatch : OwedItemMatches item (.reply arr diffserv r_seg bs))
    {cs : Nat → List (Inc Msg)}
    (hreads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hrows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hnb : NotBeforeInv deviceMtu mem laws s cs l) (hdue : DueInv deviceMtu mem laws s cs l)
    (owes : LogOwes l → LogOwes (l ++ [ev]) := by log_owes_kept)
    (hs'_gen : s'.generation = s.generation := by first | rfl | assumption)
    (hs'_ck : s'.cookies = s.cookies := by first | rfl | assumption)
    (hs'_dev : s'.device_mtu = s.device_mtu := by first | rfl | assumption) :
    TcpTopRel mem laws config key cookieKey deviceMtu s' (l ++ [ev]) (h ++ xs) ∧
    (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) [ev] ∧
    OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l [ev]
      ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
      ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) ∧
    HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (l ++ [ev])) cs (tcpCookieTags cookieKey) ∧
    RowsInv mem laws config key cookieKey deviceMtu s' cs (l ++ [ev]) ∧
    NotBeforeInv deviceMtu mem laws s' cs (l ++ [ev]) ∧
    DueInv deviceMtu mem laws s' cs (l ++ [ev]) := by
  obtain ⟨hRel', hAt, hOT⟩ := step_host_reply_owe (hs'_ck := hs'_ck) (hs'_dev := hs'_dev) now eff ev he arr r_seg bs item hRel heff
    hthl_ev hnc htime_ev htime_he howed_ev hrep_ev hne_def hevok hnot_ref hbelow habove hup hdown
    hs'_rows hs'_key hs'_turn hs'_rep hs'_adv hs'_dmask hs'_dat hs'_clk hs'_start hs'_cap hs'_len
    hs'_lt hs'_old hs'_new hmatch owes
  obtain ⟨hreads', hrows1, hnb1, hdue1⟩ := witness_of_non_conn_ev now eff ev he hRel heff
    hthl_ev hnc htime_ev htime_he hnot_ref hreads hrows hnb hdue (hevok cs hreads hrows)
  obtain ⟨hrows', hnb', hdue'⟩ := witness_of_rows_clock_rep (s := { s with clock := eff }) hs'_rep hs'_clk
    (by rw [hs'_rows]) (fun _ => by rw [hs'_rows]) hrows1 hnb1 hdue1
  exact ⟨hRel', hAt, hOT, hreads', hrows', hnb', hdue'⟩

/-- `step_host_non_conn_with_rec` at a named witness `cs`. -/
theorem step_host_non_conn_with_rec_with {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h xs : List LayerEv} (now eff : U64) (he : HostEv Msg)
    (hRel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (heff : eff.val = max s.clock.val (callTime now))
    (hnc : ∀ nm x, he ≠ .conn nm x)
    (hnorep : noDeferredReply he = true)
    (htime : he.time = some ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now))
    (hevok : ∀ cs,
      HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey) →
      RowsInv mem laws config key cookieKey deviceMtu s cs l →
      EvOk (tcpNamedConfigOf config.receive_bytes deviceMtu key).host.mmsSAtOpen cs (toHostLog l) he (tcpNamedConfigOf config.receive_bytes deviceMtu key).host.dropListenSynFin
        ((tcpCookieTags cookieKey).map fun tag => ⟨tag, (tcpNamedConfigOf config.receive_bytes deviceMtu key).host.mmsR,
            tcpEndpointConfig.diffserv⟩))
    (hnot_ref : ∀ t0 aw la, he ≠ .refused t0 aw la .portInUse)
    (hbelow : (CallsEv.host he).below = tookBelow tcpReading h xs)
    (habove : (CallsEv.host he).above = tookAbove tcpReading h xs)
    (hup : List.Forall₂ tcpReading.up (ups xs) (CallsEv.host he).up)
    (hdown : List.Forall₂ tcpReading.down (downs xs) (CallsEv.host he).down)
    {cs : Nat → List (Inc Msg)}
    (hreads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hrows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hnb : NotBeforeInv deviceMtu mem laws s cs l) (hdue : DueInv deviceMtu mem laws s cs l) :
    TcpTopRel mem laws config key cookieKey deviceMtu { s with clock := eff } (l ++ [.host he]) (h ++ xs) ∧
    (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) [.host he] ∧
    OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l [.host he]
      ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
      ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) ∧
    HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (l ++ [.host he])) cs (tcpCookieTags cookieKey) ∧
    RowsInv mem laws config key cookieKey deviceMtu { s with clock := eff } cs (l ++ [.host he]) ∧
    NotBeforeInv deviceMtu mem laws { s with clock := eff } cs (l ++ [.host he]) ∧
    DueInv deviceMtu mem laws { s with clock := eff } cs (l ++ [.host he]) := by
  obtain ⟨hRel1, hAt, hOT⟩ := step_host_non_conn_with_rec now eff he hRel heff hnc hnorep htime
    hevok hnot_ref hbelow habove hup hdown
  obtain ⟨hreads', hrows1, hnb1, hdue1⟩ := witness_of_non_conn_ev now eff (.host he) he hRel heff
    rfl hnc (by simpa [CallsEv.time] using htime) htime hnot_ref hreads hrows hnb hdue
    (hevok cs hreads hrows)
  exact ⟨hRel1, hAt, hOT, hreads', hrows1, hnb1, hdue1⟩

/-- `observe_closed_port_reset` at a named witness `cs`: the reset recorded at the unmatched
port keeps the row table of `s` and the witness `cs` (`RowsSameAt`). It reads the event and
its check from `observe_closed_port_reset`'s last conjunct. -/
theorem observe_closed_port_reset_with {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv}
    {owed : Ow} (clock : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    {src dst : fictionet_core.addresses.Address} {net : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {decoded : fictionet_proto_tcp.segment.Decoded} {seg : TcpProtoSpec.Segment}
    {input : TcpProtoSpec.SegmentIn}
    (related : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (atClock : s.clock = clock) (view : (owedLaw laws).view owed = (owedLaw laws).view s.owed)
    (networkEq : network_of src dst = ok (some net))
    (selected : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port = ok none)
    (wire : Received (netOf net) (tcpOcts bytes.val) (.accept seg))
    (sourcePort : seg.header.srcPort = UInt16.ofNat decoded.fields.source_port.val)
    (destinationPort : seg.header.dstPort = UInt16.ofNat decoded.fields.destination_port.val)
    (reset : seg.header.flags.rst = true)
    (inputBytes : input.bytes = tcpOcts bytes.val) (inputLocal : input.ip.localAddress = tcpToAddr dst)
    (unicast : input.facts.broadcastDestination = false)
    (networkPair : ∀ sp dp : UInt16, HostForm.network ⟨⟨tcpToAddr dst, dp⟩, ⟨tcpToAddr src, sp⟩⟩ =
      some (netSwap (netOf net)))
    (below : tcpReading.below (downs h) (.record (.Upward (.Transport proto dg))) =
      .host (.segment (tcpToAddr src) (tcpToAddr dst) input))
    {cs : Nat → List (Inc Msg)}
    (hreads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hrows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hnb : NotBeforeInv deviceMtu mem laws s cs l) (hdue : DueInv deviceMtu mem laws s cs l) :
    let form := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
    ∃ es, RowsSameAt mem laws config key cookieKey deviceMtu s cs { s with owed := owed } (l ++ es)
        (h ++ [.below (.Upward (.Transport proto dg))]) ∧
      form.At clock.val es ∧ OnTime form l es clock.val clock.val := by
  obtain ⟨es, rel', atTime, onTime, events, evOk⟩ :=
    observe_closed_port_reset clock proto dg related atClock view networkEq selected wire
      sourcePort destinationPort reset inputBytes inputLocal unicast networkPair below
  let he : HostEv Msg := .closed ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l clock)
    ⟨tcpToAddr src, tcpToAddr dst, input, seg⟩ none
  have effective : clock.val = max s.clock.val (callTime clock) := by
    rw [atClock]; exact (Nat.max_eq_left (TcpLayerStepClock.callTime_le clock)).symm
  obtain ⟨reads', rows1, nb1, due1⟩ := witness_of_non_conn_ev clock clock (.host he) he related
    effective rfl (fun _ _ bad => by unfold he at bad; cases bad) rfl rfl
    (fun _ _ _ bad => by unfold he at bad; cases bad) hreads hrows hnb hdue (evOk cs hreads hrows)
  obtain ⟨rows2, nb2, due2⟩ := witness_of_rows_clock_rep (s0 := { s with owed := owed })
    (s := { s with clock := clock }) rfl atClock rfl (fun _ => rfl) rows1 nb1 due1
  subst events
  exact ⟨[.host he], ⟨rel', rfl, fun _ => rfl, reads', rows2, nb2, due2⟩, atTime, onTime⟩

/-- `observe_listener_ignored_segment` at a named witness `cs`: the listener that ignores
the segment keeps the witness `cs`, and its row only moves its clock, so the records step
keeps every record (`recordsInv_gone` at the listener's slot, which has no four-tuple). It
reads the event, the relation before the row write and the event's check from
`observe_listener_ignored_segment`'s last conjunct. -/
theorem observe_listener_ignored_segment_with {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv}
    {index : Usize} {row : conn.Conn Bf Rn} {back : Option (conn.Conn Bf Rn) → Rw}
    (clock : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    {src dst : fictionet_core.addresses.Address} {net : fictionet_proto_tcp.segment.Network}
    {decoded : fictionet_proto_tcp.segment.Decoded} {arr : HostForm.Arriving}
    (related : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (atClock : s.clock = clock)
    (selected : SlotSome mem s index row) (listens : row.state = .Listen)
    (mutate : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows index = ok (some row, back))
    (networkEq : network_of src dst = ok (some net))
    (takes : TcpLayerTopHandshakeSpecs.ListenerTakes mem s row net decoded.fields.source_port
      decoded.fields.destination_port)
    (pair : arr.pair = ⟨⟨tcpToAddr dst, UInt16.ofNat decoded.fields.destination_port.val⟩,
      ⟨tcpToAddr src, UInt16.ofNat decoded.fields.source_port.val⟩⟩)
    (localAddress : arr.s.ip.localAddress = arr.destination)
    (accepted : arr.Accepted)
    (eligible : (discardsBroadcast arr.arrival || discardsSyn arr.arrival) = false)
    (ignored : ∀ mmsS offer, TcpProtoSpec.ListenOk mmsS offer arr.arrival .ignore true)
    (below : tcpReading.below (downs h) (.record (.Upward (.Transport proto dg))) =
      .host (.segment arr.source arr.destination arr.s))
    {cs : Nat → List (Inc Msg)}
    (hreads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hrows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hnb : NotBeforeInv deviceMtu mem laws s cs l) (hdue : DueInv deviceMtu mem laws s cs l) :
    let form := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
    let final := { s with
      rows := back (some { row with now := clock })
      reports_owed := row.reports.pending || s.reports_owed }
    ∃ es, TcpTopRel mem laws config key cookieKey deviceMtu final (l ++ es) (h ++ [.below (.Upward (.Transport proto dg))]) ∧
      form.At clock.val es ∧ OnTime form l es clock.val clock.val ∧
      RecordsStep mem laws config key cookieKey deviceMtu s cs final (l ++ es) := by
  obtain ⟨es, rel', atTime, onTime, events, mid, evOk⟩ :=
    observe_listener_ignored_segment clock proto dg related atClock selected listens mutate
      networkEq takes pair localAddress accepted eligible ignored below
  let he : HostEv Msg := .listen ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l clock)
    (slotRecordId index row) arr none
  have effective : clock.val = max s.clock.val (callTime clock) := by
    rw [atClock]; exact (Nat.max_eq_left (TcpLayerStepClock.callTime_le clock)).symm
  obtain ⟨reads1, rows1, nb1, due1⟩ := witness_of_non_conn_ev clock clock (.host he) he related
    effective rfl (fun _ _ bad => by unfold he at bad; cases bad) rfl rfl
    (fun _ _ _ bad => by unfold he at bad; cases bad) hreads hrows hnb hdue (evOk cs hreads hrows)
  obtain ⟨rows2, nb2, due2⟩ := witness_of_rows_clock_rep (s0 := s) (s := { s with clock := clock })
    rfl atClock rfl (fun _ => rfl) rows1 nb1 due1
  subst events
  have reports : (row.reports.pending || s.reports_owed) = s.reports_owed := by
    cases hostReports : s.reports_owed
    · rw [related.host_queue.reports_owed_sound hostReports index row selected]
      rfl
    · exact Bool.or_true _
  obtain ⟨sameCount, rowsRead⟩ := laws.rows.2.1 s.rows index row back mutate { row with now := clock }
  have other : ∀ j, j ≠ index → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row
      (back (some { row with now := clock })) j = mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j :=
    fun j ne => by rw [rowsRead j, ite_eq_right ne]
  have atRow : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back (some { row with now := clock })) index =
      ok (some { row with now := clock }) := by
    rw [rowsRead index, ite_eq_left rfl]
  obtain ⟨-, rows3, nb3, due3⟩ := replace_listen_row_now_with (s := s) (s_b := s)
    (s_a := { s with
      rows := back (some { row with now := clock })
      reports_owed := row.reports.pending || s.reports_owed })
    index clock row listens rfl rfl rfl rfl rfl reports rfl rfl rfl atClock atClock sameCount rfl
    other atRow selected mid reads1 rows2 nb2 due2
  refine ⟨[.host he], rel', atTime, onTime, cs, reads1, rows3, nb3, due3, fun hold => ?_⟩
  exact recordsInv_gone hold sameCount other selected atRow
    (by change ¬ HasFourTuple row.state; rw [listens]; exact id) (fun _ _ => rfl)

/-- The listener put back after a `<SYN>` whose MSS leaves no room keeps the witness `cs`. -/
theorem replace_listener_after_zero_mss_with
    {host next : Tcp M Bf Rn Rw Ow} {log : List (CallsEv Msg)} {events : List LayerEv}
    {slot : Usize} {row accepted restored listener : conn.Conn Bf Rn}
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg} {ends : conn.Ends}
    {eff : U64} {offset : U32} {mask : U8} {cs : Nat → List (Inc Msg)}
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu host log events)
    (reads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog log) cs (tcpCookieTags cookieKey))
    (rows : RowsInv mem laws config key cookieKey deviceMtu host cs log)
    (notBefore : NotBeforeInv deviceMtu mem laws host cs log) (due : DueInv deviceMtu mem laws host cs log)
    (selected : SlotSome mem host slot row) (listening : row.state = .Listen)
    (port : ends.local_port = row.ends.local_port) (clock : host.clock = eff)
    (accepts : user.Conn.accept_syn_with_mtu
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      { row with now := eff } decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted
      sg ends eff deviceMtu = ok accepted)
    (restore : arrive.Conn.listen_again
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      { accepted with incarnation.send_cold := { accepted.send_cold with ts_offset := TcpLayerTopHandshakeConnSpecs.listenOffset accepted offset } } = ok restored)
    (shape : listener = { restored with incarnation.cold_mask := mask, changed := true })
    (cold : ColdMaskSound listener) (clear : (mask.val &&& conn.COLD_DEFERRED.val) = 0)
    (update : TcpLayerTopTimersTickFrame.SlotUpdate mem host next slot listener)
    (reports : next.reports_owed = host.reports_owed) (advice : next.advice_owed = host.advice_owed) :
    TcpTopRel mem laws config key cookieKey deviceMtu next log events ∧ RowsInv mem laws config key cookieKey deviceMtu next cs log ∧
      NotBeforeInv deviceMtu mem laws next cs log ∧ DueInv deviceMtu mem laws next cs log := by
  let bR := mem.coreconvertAsRefSelf_BufferSliceU8Inst
  let bM := mem.coreconvertAsMutSelf_BufferSliceU8Inst
  let eR := mem.coreconvertAsRefSelf_RunsSliceRunInst
  let eM := mem.coreconvertAsMutSelf_RunsSliceRunInst
  have slotFacts := TcpLayerTopTimersTickSlot.slotInv_of_invs rel.clock_inv rel.host_queue
    rows notBefore due selected
  have newFacts := listener_slot_inv_after_zero_mss rows notBefore selected listening port clock
    accepts restore shape cold slotFacts
  obtain ⟨actual, actualRun, _, generation, endpoints, bound, _, _, _, _, _, _, reset, report, _⟩ :=
    TcpLayerTopHandshakeConnOps.accept_syn_with_mtu_spec bR bM eR eM (bufLaw laws) { row with now := eff }
      decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted sg ends eff deviceMtu
  rw [accepts] at actualRun; obtain rfl := ok_inj actualRun
  obtain ⟨initial, _, settings, _⟩ := TcpLayerTopHandshakeListenSynTrace.accept_syn_with_mtu_estimator_spec
    bR bM eR eM (bufLaw laws) { row with now := eff } accepted decoded.options.mss
      decoded.options.window_scale decoded.options.sack_permitted sg ends eff deviceMtu listening accepts
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, opened, _⟩ := initial
  obtain ⟨_, actual, _, actualRestore, layout, _, _, noFloor, _⟩ :=
    TcpLayerTopTimersTickRto.listen_again_spec bR bM eR eM
      { accepted with incarnation.send_cold := { accepted.send_cold with ts_offset := TcpLayerTopHandshakeConnSpecs.listenOffset accepted offset } }
  rw [restore] at actualRestore; obtain rfl := ok_inj actualRestore
  have state : listener.state = .Listen := by rw [shape, layout]
  have newGen : listener.generation = row.generation := by rw [shape, layout]; exact generation
  have newBound : listener.bound = row.bound := by rw [shape, layout]; exact bound
  have newPort : listener.ends.local_port = row.ends.local_port := by
    rw [shape, layout]; exact (congrArg conn.Ends.local_port endpoints).trans port
  have newReset : listener.reset = row.reset := by rw [shape, layout]; exact reset
  have newReports : listener.reports = row.reports := by rw [shape, layout]; exact report
  have newPending : rowPendingReports listener = rowPendingReports row := by
    unfold rowPendingReports; rw [newReports]
  have noTuple : ¬ HasFourTuple listener.state := by rw [state]; exact id
  have sameId : slotRecordId slot listener = slotRecordId slot row := TcpLayerTopCloseRowEnd.recordId_same newGen
  refine TcpLayerTopTimersTickFrame.rel_of_slot_update_observed_unreopened
    (hplaces := (sameId ▸ newFacts.slot_wf.stored.held (LetGo.not_of_state state)).trans
      (slotFacts.slot_wf.stored.held (LetGo.not_of_state listening)).symm)
    (hdtw := fun _ _ _ put => by
      change (listener.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0 at put
      rw [shape] at put
      exact (put clear).elim)
    rel reads rows notBefore due selected update (fun h => reports.trans h) (fun h => advice.trans h)
    newGen (fun h => (noTuple h).elim) (fun _ => newPort) newBound
    (state.trans listening.symm) newReset (congrArg conn.Reports.pending newReports)
    newPending (fun h => ?_) (fun inc _ matched => ?_) (fun _ => ?_)
    (Or.inr ⟨by rw [shape, layout]; exact noFloor, by rw [listening]; exact conn.State.noConfusion⟩)
  · change (listener.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0 at h
    rw [shape] at h; exact (h clear).elim
  · exact rowMatchesInc_listener_replacement
      (unended := fun quiet => listener_unended quiet accepts restore shape)
      (sameListener := listener_keeps_port accepts restore shape) matched listening state newBound newPort
      (by rw [shape, layout]; exact settings) (by rw [shape, layout]; exact opened)
  · rw [← congrArg config.places sameId]
    simpa only [update.clock, reports, advice] using newFacts


end

#print axioms arrive_transport_discarded_same_records
#print axioms arrive_transport_discarded_same_plus
#print axioms arrive_transport_group_records
#print axioms arrive_transport_group_plus
#print axioms step_host_reply_owe_with
#print axioms step_host_non_conn_with_rec_with
#print axioms replace_listener_after_zero_mss_with
end TcpLayerTopRowsInvPlusArrive
