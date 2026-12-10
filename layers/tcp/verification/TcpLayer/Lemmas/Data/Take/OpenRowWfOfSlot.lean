import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import TcpProtoSpec.SendStream
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.IngestSackBlocksTotalSpec
import TcpLayer.Lemmas.Data.Arrive.Core.ArriveNoteUrgentSpec
import TcpLayer.Lemmas.Data.Arrive.Text.ArriveResetSyncRttSpec
import TcpLayer.Lemmas.Data.Cong.EpisodeSpanOfSavedFlight
import TcpLayer.Lemmas.Data.Ring.RingReadAtSpec
import TcpLayer.Lemmas.Data.Tick.AliveIdleDueSpec
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Arrive.Has
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopDataRing TcpLayerTopDataUser
open TcpLayerTopDataArriveCore TcpLayerTopDataArriveText TcpLayerTopDataArriveAck
open TcpLayerTopDataTick TcpLayerTopDataCong TcpLayerTopAssembly

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataTake

variable {cookieKey : Option TcpCookieKey}

/-- `omega` after reading the row-field abbreviations of `TcpLayerScoreboard`
(`c.recv` for `c.incarnation.recv`, ...) as the fields they name. -/
local macro "omega_c" : tactic =>
  `(tactic| ((try simp only [conn.Conn.state, conn.Conn.ack_owed, conn.Conn.idle, conn.Conn.resend, conn.Conn.keep_alive_owed, conn.Conn.ts_recent, conn.Conn.cold_mask, conn.Conn.has_rx_ack_window, conn.Conn.last_rx_ack_window, conn.Conn.last_ack_sent, conn.Conn.last_send, conn.Conn.ends, conn.Conn.tx_base_sum, conn.Conn.tx_max_len, conn.Conn.agreed, conn.Conn.timers, conn.Conn.send, conn.Conn.recv, conn.Conn.congestion, conn.Conn.rtt, conn.Conn.rtt_config, conn.Conn.opened, conn.Conn.isn, conn.Conn.probes_unanswered, conn.Conn.probe_answered, conn.Conn.last_heard, conn.Conn.keep_alive_from, conn.Conn.outstanding_since, conn.Conn.keep_alive_at, conn.Conn.user_timeout_at, conn.Conn.soft_error, conn.Conn.retrans, conn.Conn.karn, conn.Conn.challenge, conn.Conn.ecn, conn.Conn.send_cold, conn.Conn.recv_cold, conn.Conn.cc, conn.Conn.tw_at_far, conn.Conn.nagle, conn.Conn.user_timeout_ms, conn.Conn.keep_alive_ms, conn.Conn.tos, conn.Conn.hop_limit, conn.Conn.offer_timestamps, conn.Conn.ack_delay_ms] at *) <;> omega))

open TcpLayerArrive (ok_inj bind_ok_inv add_ok sub_ok cast_usize_u64)
open TcpLayerAcceptable (ok_of_spec sub0_spec lift_seq_spec acceptable_spec)
open TcpLayerSackInv (RunsInv SackBoardInv)

/-! # Per-function `*_spec` lemmas for synchronized arrival on an open data row

Total, named-projection `*_spec` lemmas for rows in an open data state
(`IsOpenDataState`: ESTABLISHED, FIN-WAIT-1, FIN-WAIT-2, CLOSE-WAIT), stated over
`OpenRowWf`, the per-slot structural clauses of `RowsInv`:
* Decode/segment/host helpers: `decode_ok_bounds`, `decode_received_ok_bounds`,
  `arrive_seg_of_spec`, `arrive_segment_length_spec`, `arrive_reset_for_spec`,
  `ends_of_spec`, `conn_tx_tos_spec`, `tcp_owe_with_ts_spec`,
  `find_for_congr`
* Open-row text with no FIN kept ahead of RCV.NXT, SACK ingest, and the tick:
  `arrive_text_nofin_open_spec`, `arrive_ingest_sack_sync_spec`, `output_tick_open_spec`
* The row tick that `Tcp.take` runs first: `tcp_tick_row_for_take_open_spec`
* `arrive.Conn.arrive_ack_with` on an open data row: `arrive_ack_with_open_spec`, read
  from the shared synchronized ACK proof
  (`TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_detail_spec`)
* `openRowWf_of_slot`: `OpenRowWf` of a reachable slot

The general synchronized receive route is proved in `TcpLayerTopCloseArriveTotal`,
and header prediction in the `TcpLayerTopDataGeneralPredicted*` modules.
-/

/-! ## Structural bundle `OpenRowWf` and decode/segment/host helpers -/

/-- Structural well-formedness bundle for an open data-bearing row
(`Established` / `FinWait1` / `FinWait2` / `CloseWait`) matching the per-slot
structural clauses of `RowsInv` plus `SackColdSync`. -/
structure OpenRowWf {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful bR bM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) : Prop where
  open_state    : IsOpenDataState c.incarnation.state
  wf_tx         : RingWf lwB c.send_buffer
  wf_rx         : RingWf lwB c.recv_buffer
  sack_inv      : SackBoardInv lwE c
  sack_sync     : SackColdSync c
  early_inv     : RunsInv lwE c.early c.incarnation.recv.next.val
                    (min c.incarnation.recv.edge.val
                      (c.incarnation.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)))
  send_cycle    : seq.CYCLE.val ≤ c.incarnation.send.iss.val
  send_iss_una  : c.incarnation.send.iss.val ≤ c.incarnation.send.una.val
  send_una_nxt  : c.incarnation.send.una.val ≤ c.incarnation.send.next.val
  send_nxt_max  : c.incarnation.send.next.val ≤ c.incarnation.send.max.val
  send_max_lim  : c.incarnation.send.max.val < seq.LIMIT.val
  send_span     : c.incarnation.send.max.val - c.incarnation.send.una.val ≤ 1073741826
  send_win      : c.incarnation.send.window.val ≤ 1073741824
  send_max_win  : c.incarnation.send.max_window.val ≤ 1073725440
  send_shift    : c.incarnation.agreed.send_shift.val ≤ 14
  recv_shift    : c.incarnation.agreed.receive_shift.val ≤ 14
  recv_cycle    : seq.CYCLE.val ≤ c.incarnation.recv.irs.val
  recv_irs_nxt  : c.incarnation.recv.irs.val ≤ c.incarnation.recv.next.val
  recv_nxt_edge : c.incarnation.recv.next.val ≤ c.incarnation.recv.edge.val
  recv_win      : c.incarnation.recv.edge.val - c.incarnation.recv.next.val ≤ 1073741824
  recv_nxt_lim  : c.incarnation.recv.next.val < seq.LIMIT.val
  rtt_cfg       : (RttProofs.config c.incarnation.rtt_config).Valid
  rtt_b         : (RttProofs.tcp c.incarnation.rtt).Bounded
  cong_wf       : CongestionWf c.incarnation.congestion c.incarnation.cc.cubic
  tx_cache      : TxChecksumAndMtuOk c
  /-- The flight table (`RowSlotWfWith.flight`). -/
  flight        : FlightSlotWf lwE c.flight c.send.iss c.send.una c.send.max c.send_buffer.len := by
    flight_kept

theorem open_ne_synr {s : conn.State} (h : IsOpenDataState s) : s ≠ .SynReceived := by
  cases s <;> simp [IsOpenDataState] at h ⊢

theorem open_ne_tw {s : conn.State} (h : IsOpenDataState s) : s ≠ .TimeWait := by
  cases s <;> simp [IsOpenDataState] at h ⊢

theorem open_ne_closed {s : conn.State} (h : IsOpenDataState s) : s ≠ .Closed := by
  cases s <;> simp [IsOpenDataState] at h ⊢

theorem open_has_four_tuple {s : conn.State} (h : IsOpenDataState s) : HasFourTuple s := by
  cases s <;> simp [IsOpenDataState, HasFourTuple] at h ⊢

theorem open_hi_u64 {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {c : conn.Conn B E} (hwf : OpenRowWf lwB lwE c) :
    c.incarnation.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val) ≤ U64.max := by
  have hlim : seq.LIMIT.val = 4611686018427387904 := seq.LIMIT_val
  have hcap : (lwB.view c.recv_buffer.storage).length ≤ Usize.max / 2 := hwf.wf_rx.1
  have hu : Usize.max ≤ U64.max := usize_max_le_u64_max
  have h64 : U64.max = 2 ^ 64 - 1 := u64_max_val
  have hlt := hwf.recv_nxt_lim
  omega

theorem openRowWf_with_meta {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {c c' : conn.Conn B E} (hwf : OpenRowWf lwB lwE c)
    (hst : c'.incarnation.state = c.incarnation.state) (hsnd : c'.incarnation.send = c.incarnation.send) (hrcv : c'.incarnation.recv = c.incarnation.recv)
    (hsack : c'.sacked = c.sacked) (hcm : c'.incarnation.cold_mask = c.incarnation.cold_mask)
    (hag : c'.incarnation.agreed = c.incarnation.agreed) (hrttc : c'.incarnation.rtt_config = c.incarnation.rtt_config) (hrtt : c'.incarnation.rtt = c.incarnation.rtt)
    (hcong : c'.incarnation.congestion = c.incarnation.congestion) (hcc : c'.incarnation.cc = c.incarnation.cc)
    (hends : c'.incarnation.ends = c.incarnation.ends) (hbs : c'.incarnation.tx_base_sum = c.incarnation.tx_base_sum) (hml : c'.incarnation.tx_max_len = c.incarnation.tx_max_len)
    (hsb : c'.send_buffer = c.send_buffer) (hrb : c'.recv_buffer = c.recv_buffer) (hel : c'.early = c.early)
    (hfl : c'.flight = c.flight) :
    OpenRowWf lwB lwE c' :=
  { open_state := by rw [hst]; exact hwf.open_state
    wf_tx := by rw [hsb]; exact hwf.wf_tx
    flight := by
      have hs : c'.send = c.send := hsnd
      rw [hsb, hfl, hs]; exact hwf.flight
    wf_rx := by rw [hrb]; exact hwf.wf_rx
    sack_inv := by unfold SackBoardInv; rw [hsack, hsnd]; exact hwf.sack_inv
    sack_sync := by intro hz; rw [hcm] at hz; rw [hsack]; exact hwf.sack_sync hz
    early_inv := by rw [hrcv, hrb, hel]; exact hwf.early_inv
    send_cycle := by rw [hsnd]; exact hwf.send_cycle
    send_iss_una := by rw [hsnd]; exact hwf.send_iss_una
    send_una_nxt := by rw [hsnd]; exact hwf.send_una_nxt
    send_nxt_max := by rw [hsnd]; exact hwf.send_nxt_max
    send_max_lim := by rw [hsnd]; exact hwf.send_max_lim
    send_span := by rw [hsnd]; exact hwf.send_span
    send_win := by rw [hsnd]; exact hwf.send_win
    send_max_win := by rw [hsnd]; exact hwf.send_max_win
    send_shift := by rw [hag]; exact hwf.send_shift
    recv_shift := by rw [hag]; exact hwf.recv_shift
    recv_cycle := by rw [hrcv]; exact hwf.recv_cycle
    recv_irs_nxt := by rw [hrcv]; exact hwf.recv_irs_nxt
    recv_nxt_edge := by rw [hrcv]; exact hwf.recv_nxt_edge
    recv_win := by rw [hrcv]; exact hwf.recv_win
    recv_nxt_lim := by rw [hrcv]; exact hwf.recv_nxt_lim
    rtt_cfg := by rw [hrttc]; exact hwf.rtt_cfg
    rtt_b := by rw [hrtt]; exact hwf.rtt_b
    cong_wf := by rw [hcong, hcc]; exact hwf.cong_wf
    tx_cache := by
      have h := hwf.tx_cache
      unfold TxChecksumAndMtuOk at h ⊢
      simp only [conn.Conn.ends, conn.Conn.tx_base_sum, conn.Conn.tx_max_len] at h ⊢
      rw [hends, hbs, hml]; exact h }

/-- Extract concrete length, data-offset, and port bounds from a successful `segment.decode`. -/
theorem decode_ok_bounds (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8)
    (decoded : fictionet_proto_tcp.segment.Decoded)
    (hdec : fictionet_proto_tcp.segment.decode net bytes = ok (.Ok decoded)) :
    20 ≤ bytes.length ∧
    bytes.length ≤ 65535 ∧
    5 ≤ decoded.fields.data_offset.val ∧
    4 * decoded.fields.data_offset.val ≤ bytes.length ∧
    (∀ w0 i1, be32 bytes 0#usize = ok w0 → w0 >>> 16#i32 = ok i1 →
      UScalar.cast .U16 i1 = decoded.fields.source_port ∧
      UScalar.cast .U16 (w0 &&& 65535#u32) = decoded.fields.destination_port) := by
  obtain ⟨r, hr, hmatch⟩ := TcpSegmentRfc.decode_rfc net bytes
  rw [hdec] at hr
  obtain rfl := ok_inj hr
  have hspec_ok : ∃ seg,
      TcpProtoSpec.decode (TcpSegmentRfc.netOf net) (bytes.val.map (fun b => UInt8.ofNat b.val)) = .ok seg ∧
      seg.header =
        { srcPort := UInt16.ofNat decoded.fields.source_port.val
          dstPort := UInt16.ofNat decoded.fields.destination_port.val
          seq := UInt32.ofNat decoded.fields.sequence.val
          ack := UInt32.ofNat decoded.fields.acknowledgment.val
          dataOffset := decoded.fields.data_offset.val
          reserved := decoded.fields.reserved.val
          flags := TcpProtoSpec.Flags.ofNat decoded.fields.flags.val
          window := UInt16.ofNat decoded.fields.window.val
          checksum := UInt16.ofNat decoded.fields.checksum.val
          urgent := UInt16.ofNat decoded.fields.urgent.val } := by
    cases net <;>
      (dsimp only [TcpSegmentRfc.netOf] at hmatch ⊢;
       cases hspec : TcpProtoSpec.decode _ (bytes.val.map (fun b => UInt8.ofNat b.val)) with
       | error e => rw [hspec] at hmatch; exact False.elim hmatch
       | ok seg => rw [hspec] at hmatch; exact ⟨seg, rfl, hmatch.1⟩)
  rcases hspec_ok with ⟨seg, hspec, hhdr⟩
  · unfold TcpProtoSpec.decode at hspec
    set bs : List UInt8 := bytes.val.map (fun b : U8 => UInt8.ofNat b.val)
    have hbounds : 20 ≤ bytes.length ∧ bytes.length ≤ 65535 ∧
        5 ≤ decoded.fields.data_offset.val ∧ 4 * decoded.fields.data_offset.val ≤ bytes.length ∧
        TcpProtoSpec.parseHeader bs = seg.header := by
      have hmax_le : TcpProtoSpec.maxSegmentLen (TcpSegmentRfc.netOf net) ≤ 65535 := by
        cases net <;> simp [TcpSegmentRfc.netOf, TcpProtoSpec.maxSegmentLen]
      have hfix : TcpProtoSpec.fixedHeaderLen = 20 := rfl
      have hml : bs.length = bytes.length := by simp [bs, Slice.length]
      by_cases h1 : bs.length < TcpProtoSpec.fixedHeaderLen
      · simp only [h1, ↓reduceIte] at hspec; cases hspec
      simp only [h1, ↓reduceIte] at hspec
      by_cases h2 : TcpProtoSpec.maxSegmentLen (TcpSegmentRfc.netOf net) < bs.length
      · simp only [h2, ↓reduceIte] at hspec; cases hspec
      simp only [h2, ↓reduceIte] at hspec
      by_cases h3 : (TcpProtoSpec.parseHeader bs).dataOffset < 5
      · simp only [h3, ↓reduceIte] at hspec; cases hspec
      simp only [h3, ↓reduceIte] at hspec
      by_cases h4 : bs.length < 4 * (TcpProtoSpec.parseHeader bs).dataOffset
      · simp only [h4, ↓reduceIte] at hspec; cases hspec
      simp only [h4, ↓reduceIte] at hspec
      by_cases h5 : (!TcpProtoSpec.checksumOk (TcpSegmentRfc.netOf net) bs) = true
      · simp only [h5, ↓reduceIte] at hspec; cases hspec
      simp only [h5, Bool.false_eq_true, ↓reduceIte] at hspec
      cases ho : TcpProtoSpec.parseOptions (TcpProtoSpec.optionArea bs) with
      | error e => rw [ho] at hspec; cases hspec
      | ok os =>
        rw [ho] at hspec
        have hseg := Except.ok.inj hspec
        have hpe : TcpProtoSpec.parseHeader bs = seg.header := by rw [← hseg]
        have hdo_eq : (TcpProtoSpec.parseHeader bs).dataOffset =
            decoded.fields.data_offset.val := by rw [hpe, hhdr]
        exact ⟨by omega, by omega, by omega, by omega, hpe⟩
    obtain ⟨h20, h65, hdo5, h4do, hparse_eq⟩ := hbounds
    refine ⟨h20, h65, hdo5, h4do, fun w0 i1 hw0 hi1 => ?_⟩
    have hbe_eq : be32 bytes 0#usize = fictionet_proto_tcp.segment.be32 bytes 0#usize := rfl
    rw [hbe_eq] at hw0
    obtain ⟨w0', hw0', hw0v⟩ := ok_of_spec (TcpSegmentRfc.be32_spec bytes 0#usize (by
      have h0 : (0#usize).val = 0 := rfl; omega))
    rw [hw0] at hw0'
    obtain rfl := ok_inj hw0'
    obtain ⟨i1', hi1', hi1v, -⟩ := ok_of_spec
      (UScalar.ShiftRight_IScalar_spec (x := w0) (y := 16#i32) (by decide) (by simp only [UScalarTy.numBits]; decide))
    rw [hi1] at hi1'
    obtain rfl := ok_inj hi1'
    have h0v : (0#usize).val = 0 := rfl
    simp only [h0v, Nat.zero_add] at hw0v
    have hb0 : bytes.val[0]!.val < 256 := by have := bytes.val[0]!.hBounds; simpa using this
    have hb1 : bytes.val[1]!.val < 256 := by have := bytes.val[1]!.hBounds; simpa using this
    have hb2 : bytes.val[2]!.val < 256 := by have := bytes.val[2]!.hBounds; simpa using this
    have hb3 : bytes.val[3]!.val < 256 := by have := bytes.val[3]!.hBounds; simpa using this
    have hsp_eq := congrArg (fun h => h.srcPort.toNat) (hparse_eq.trans hhdr)
    have hdp_eq := congrArg (fun h => h.dstPort.toNat) (hparse_eq.trans hhdr)
    have hsp_lt : decoded.fields.source_port.val < 65536 := by
      have := decoded.fields.source_port.hBounds; simpa using this
    have hdp_lt : decoded.fields.destination_port.val < 65536 := by
      have := decoded.fields.destination_port.hBounds; simpa using this
    have hget : ∀ k, k < bytes.length → (bs.getD k 0).toNat = bytes.val[k]!.val := by
      intro k hk
      have hlt' : k < bytes.val.length := hk
      have hltm : k < bs.length := by simpa [bs] using hlt'
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hltm, Option.getD_some]
      dsimp only [bs]
      rw [List.getElem_map, getElem!_pos _ k hlt']
      have hb : bytes.val[k].val < 256 := by have := bytes.val[k].hBounds; simpa using this
      simp [UInt8.toNat_ofNat, Nat.mod_eq_of_lt hb]
    have hsp_nat : decoded.fields.source_port.val = bytes.val[0]!.val * 256 + bytes.val[1]!.val := by
      simp only [TcpProtoSpec.parseHeader, TcpProtoSpec.be16At, TcpProtoSpec.byteAt] at hsp_eq
      rw [hget 0 (by omega), hget (0 + 1) (by omega)] at hsp_eq
      simp only [Nat.reduceAdd, UInt16.toNat, UInt16.ofNat, BitVec.toNat_ofNat, Nat.reducePow] at hsp_eq
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hsp_eq
      exact hsp_eq.symm
    have hdp_nat : decoded.fields.destination_port.val = bytes.val[2]!.val * 256 + bytes.val[3]!.val := by
      simp only [TcpProtoSpec.parseHeader, TcpProtoSpec.be16At, TcpProtoSpec.byteAt] at hdp_eq
      rw [hget 2 (by omega), hget (2 + 1) (by omega)] at hdp_eq
      simp only [Nat.reduceAdd, UInt16.toNat, UInt16.ofNat, BitVec.toNat_ofNat, Nat.reducePow] at hdp_eq
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hdp_eq
      exact hdp_eq.symm
    constructor
    · apply UScalar.eq_of_val_eq
      rw [UScalar.cast_val_eq, hi1v, Nat.shiftRight_eq_div_pow, hw0v, hsp_nat]
      have h16 : UScalarTy.U16.numBits = 16 := rfl
      have h16i : (16#i32).toNat = 16 := by decide
      rw [h16, h16i]; omega
    · apply UScalar.eq_of_val_eq
      rw [UScalar.cast_val_eq, UScalar.val_and, hw0v, hdp_nat]
      have h16 : UScalarTy.U16.numBits = 16 := rfl
      have h65535 : (65535#u32).val = 2 ^ 16 - 1 := rfl
      rw [h16, h65535, Nat.and_two_pow_sub_one_eq_mod]
      omega

theorem arrive_seg_of_spec (decoded : fictionet_proto_tcp.segment.Decoded) (bytes : Slice U8)
    (h4do : 4 * decoded.fields.data_offset.val ≤ bytes.length)
    (_hlen65 : bytes.length ≤ 65535) :
    ∃ seg, arrive.seg_of decoded (Slice.len bytes) = ok seg ∧
      seg.seq = decoded.fields.sequence ∧
      seg.ack = decoded.fields.acknowledgment ∧
      seg.flags = decoded.fields.flags ∧
      seg.window = decoded.fields.window ∧
      seg.urgent = decoded.fields.urgent ∧
      seg.at.val = 4 * decoded.fields.data_offset.val ∧
      seg.text.val = bytes.length - 4 * decoded.fields.data_offset.val ∧
      seg.at.val + seg.text.val = bytes.length := by
  unfold arrive.seg_of
  simp only [lift, bind_ok]
  have hdo_lt : decoded.fields.data_offset.val < 256 := by
    have := decoded.fields.data_offset.hBounds; simpa using this
  have hcast : (UScalar.cast .Usize decoded.fields.data_offset).val = decoded.fields.data_offset.val := by
    rw [UScalar.cast_val_eq]
    have hge := usize_max_ge; rw [Usize.max_def] at hge
    rcases System.Platform.numBits_eq with h | h <;>
      simp only [UScalarTy.numBits, Usize.numBits, h] at hge ⊢ <;>
      exact Nat.mod_eq_of_lt (by omega)
  have h4 : (4#usize).val = 4 := rfl
  have hus := usize_max_ge
  obtain ⟨at_, hat_, hatv⟩ := ok_of_spec
    (UScalar.mul_spec (x := 4#usize) (y := UScalar.cast .Usize decoded.fields.data_offset)
      (by rw [usize_max_eq, h4, hcast]; omega))
  have hlv : (Slice.len bytes).val = bytes.length := Slice.len_val _
  obtain ⟨txt, htxt, htxtv, -⟩ := ok_of_spec
    (UScalar.sub_spec (x := Slice.len bytes) (y := at_) (by rw [hlv, hatv, h4, hcast]; omega))
  cases decoded.options.timestamps <;>
    (rw [hat_, bind_ok, bind_ok, htxt, bind_ok];
     exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, by rw [hatv, h4, hcast], by rw [htxtv, hlv, hatv, h4, hcast],
       by rw [htxtv, hatv, hlv, h4, hcast]; omega⟩)

theorem arrive_segment_length_spec (seg : arrive.Seg) (htxt : seg.text.val ≤ 65535) :
    ∃ len : U64, arrive.segment_length seg = ok len ∧
      len.val = seg.text.val +
        (if (seg.flags &&& arrive.SYN) != 0#u8 then 1 else 0) +
        (if (seg.flags &&& arrive.FIN) != 0#u8 then 1 else 0) ∧
      len.val ≤ 65537 := by
  unfold arrive.segment_length
  rw [TcpLayerHas.has_eq, bind_ok]
  set syn : U64 := if (seg.flags &&& arrive.SYN) != 0#u8 then 1#u64 else 0#u64
  have hsyn : (if ((seg.flags &&& arrive.SYN) != 0#u8) = true then ok 1#u64 else ok 0#u64) = ok syn := by
    by_cases h : ((seg.flags &&& arrive.SYN) != 0#u8) = true <;>
      simp only [h, Bool.false_eq_true, ↓reduceIte, syn]
  have hsynv : syn.val = if (seg.flags &&& arrive.SYN) != 0#u8 then 1 else 0 := by
    dsimp only [syn]; split <;> rfl
  rw [hsyn, bind_ok, TcpLayerHas.has_eq, bind_ok]
  set fin : U64 := if (seg.flags &&& arrive.FIN) != 0#u8 then 1#u64 else 0#u64
  have hfin : (if ((seg.flags &&& arrive.FIN) != 0#u8) = true then ok 1#u64 else ok 0#u64) = ok fin := by
    by_cases h : ((seg.flags &&& arrive.FIN) != 0#u8) = true <;>
      simp only [h, Bool.false_eq_true, ↓reduceIte, fin]
  have hfinv : fin.val = if (seg.flags &&& arrive.FIN) != 0#u8 then 1 else 0 := by
    dsimp only [fin]; split <;> rfl
  rw [hfin, bind_ok, lift, bind_ok]
  have htc : (UScalar.cast .U64 seg.text).val = seg.text.val := cast_usize_u64 _
  obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec
    (UScalar.add_spec (x := UScalar.cast .U64 seg.text) (y := syn)
      (by rw [u64_scalar_max_val, htc, hsynv]; split <;> omega))
  obtain ⟨i2, hi2, hi2v⟩ := ok_of_spec
    (UScalar.add_spec (x := i1) (y := fin)
      (by rw [u64_scalar_max_val, hi1v, htc, hsynv, hfinv]; split <;> split <;> omega))
  rw [hi1, bind_ok, hi2]
  refine ⟨i2, rfl, by rw [hi2v, hi1v, htc, hsynv, hfinv], ?_⟩
  rw [hi2v, hi1v, htc, hsynv, hfinv]; split <;> split <;> omega

theorem arrive_reset_for_spec (seg : arrive.Seg) (htxt : seg.text.val ≤ 65535) :
    ∃ r : arrive.Reply, arrive.reset_for seg = ok r ∧
      (((seg.flags &&& arrive.RST) != 0#u8) = true → r = .None) := by
  unfold arrive.reset_for
  rw [TcpLayerHas.has_eq, bind_ok]
  by_cases hrst : ((seg.flags &&& arrive.RST) != 0#u8) = true
  · simp only [hrst, ↓reduceIte]; exact ⟨.None, rfl, fun _ => rfl⟩
  · simp only [hrst, Bool.false_eq_true, ↓reduceIte, TcpLayerHas.has_eq, bind_ok]
    by_cases hack : ((seg.flags &&& arrive.ACK) != 0#u8) = true
    · simp only [hack, ↓reduceIte]; exact ⟨.Reset seg.ack, rfl, fun h => False.elim h⟩
    · simp only [hack, Bool.false_eq_true, ↓reduceIte, lift, bind_ok]
      obtain ⟨len, hlen, -, hlen_le⟩ := arrive_segment_length_spec seg htxt
      have hsc : (UScalar.cast .U64 seg.seq).val = seg.seq.val := by
        rw [UScalar.cast_val_eq]; have := seg.seq.hBounds
        simp only [UScalarTy.numBits] at this ⊢; exact Nat.mod_eq_of_lt (by omega)
      have hsl : seg.seq.val < 2 ^ 32 := seg.seq.bv.isLt
      obtain ⟨i2, hi2, -⟩ := ok_of_spec
        (UScalar.add_spec (x := UScalar.cast .U64 seg.seq) (y := len)
          (by rw [u64_scalar_max_val, hsc]; omega))
      obtain ⟨w, hw, -⟩ := TcpLayerArrive.wire_val i2
      rw [hlen, bind_ok, hi2, bind_ok, hw, bind_ok]
      exact ⟨.ResetAck w, rfl, fun h => False.elim h⟩

theorem pseudo_const_lt {net : fictionet_proto_tcp.segment.Network} {pc : U64}
    (h : fictionet_proto_tcp.segment.pseudo_const net = ok pc) : pc.val < 2 ^ 37 := by
  have hproto : (UScalar.cast .U64 fictionet_proto_tcp.segment.PROTOCOL).val = 6 := by
    unfold fictionet_proto_tcp.segment.PROTOCOL; decide
  have h32_64 : ∀ x : U32, (UScalar.cast .U64 x).val < 2 ^ 32 := fun x => by
    have hx : x.val < 2 ^ 32 := x.bv.isLt
    rw [UScalar.cast_val_eq]
    have h64 : UScalarTy.U64.numBits = 64 := rfl
    rw [h64, Nat.mod_eq_of_lt (by omega)]; exact hx
  cases net with
  | V4 s d =>
    unfold fictionet_proto_tcp.segment.pseudo_const at h
    simp only [lift, bind_ok] at h
    obtain ⟨i2, hi2, h⟩ := bind_ok_inv h
    have hi2v := add_ok _ _ _ hi2
    have hpcv := add_ok _ _ _ h
    have hs := h32_64 s
    have hd := h32_64 d
    omega
  | V6 s d =>
    have hq_lt : ∀ (a : U128) (q : U64),
        fictionet_proto_tcp.segment.quads a = ok q → q.val < 2 ^ 35 := by
      intro a q hq
      unfold fictionet_proto_tcp.segment.quads at hq
      obtain ⟨i, _, hq⟩ := bind_ok_inv hq
      simp only [lift, bind_ok] at hq
      obtain ⟨i3, _, hq⟩ := bind_ok_inv hq
      obtain ⟨i6, hi6, hq⟩ := bind_ok_inv hq
      obtain ⟨i7, _, hq⟩ := bind_ok_inv hq
      obtain ⟨i10, hi10, hq⟩ := bind_ok_inv hq
      have hv1 := add_ok _ _ _ hi6
      have hv2 := add_ok _ _ _ hi10
      have hv3 := add_ok _ _ _ hq
      have := h32_64 (UScalar.cast .U32 i)
      have := h32_64 (UScalar.cast .U32 i3)
      have := h32_64 (UScalar.cast .U32 i7)
      have := h32_64 (UScalar.cast .U32 a)
      omega
    unfold fictionet_proto_tcp.segment.pseudo_const at h
    obtain ⟨qs, hqs, h⟩ := bind_ok_inv h
    obtain ⟨qd, hqd, h⟩ := bind_ok_inv h
    obtain ⟨i2, hi2, h⟩ := bind_ok_inv h
    simp only [lift, bind_ok] at h
    have hi2v := add_ok _ _ _ hi2
    have hpcv := add_ok _ _ _ h
    have := hq_lt s qs hqs
    have := hq_lt d qd hqd
    omega

/-! ## Open-row postcondition & tight `arrive_text` / `ingest_sack` / `tick` helpers -/

/-- Postcondition shared by `arrive_open_general`, `arrive_open`, `arrive_open_with`,
and `arrive_row_with` for Phase 2 open data rows with `hasFin = false`. -/
def OpenArrivePost {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful bR bM) (lwE : PoolProofs.Lawful eR eM)
    (c c' : conn.Conn B E) : Prop :=
  RingWf lwB c'.send_buffer ∧
  RingWf lwB c'.recv_buffer ∧
  (lwB.view c'.send_buffer.storage).length = (lwB.view c.send_buffer.storage).length ∧
  (lwB.view c'.recv_buffer.storage).length = (lwB.view c.recv_buffer.storage).length ∧
  (lwE.view c'.early.rows).length = (lwE.view c.early.rows).length ∧
  (lwE.view c'.sacked.rows).length = (lwE.view c.sacked.rows).length ∧
  SackColdSync c' ∧
  (RttProofs.config c'.incarnation.rtt_config).Valid ∧
  (RttProofs.tcp c'.incarnation.rtt).Bounded ∧
  c'.generation = c.generation ∧
  c'.incarnation.ends = c.incarnation.ends ∧
  (c.reports.pending = true → c'.reports.pending = true) ∧
  (c'.incarnation.state = .Closed ∨
    (OpenRowWf lwB lwE c' ∧
     (c'.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) =
       (c.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
     (c.incarnation.ack_owed = true → c'.incarnation.ack_owed = true) ∧
     (c'.incarnation.timers.wake.val =
       min c'.incarnation.timers.retransmit.val
         (min c'.incarnation.timers.ack.val
           (min c'.incarnation.timers.time_wait.val (min c'.incarnation.timers.persist.val c'.incarnation.timers.idle.val))) ∨
      c'.incarnation.timers = c.incarnation.timers)))

theorem arrive_reset_sync_full_spec {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful bR bM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (hne : c.incarnation.state ≠ .SynReceived)
    (hwf_tx : RingWf lwB c.send_buffer) (hwf_rx : RingWf lwB c.recv_buffer) :
    ∃ c', arrive.Conn.reset bR bM eR eM c = ok c' ∧
      c'.incarnation.state = .Closed ∧ c'.incarnation.ack_owed = false ∧ c'.sacked.len = 0#usize ∧
      c'.reports.pending = true ∧
      RingWf lwB c'.send_buffer ∧ RingWf lwB c'.recv_buffer ∧
      c'.send_buffer.storage = c.send_buffer.storage ∧
      c'.recv_buffer.storage = c.recv_buffer.storage ∧
      c'.early.rows = c.early.rows ∧
      c'.sacked.rows = c.sacked.rows ∧
      c'.incarnation.rtt_config = c.incarnation.rtt_config ∧ c'.incarnation.rtt = c.incarnation.rtt ∧
      c'.generation = c.generation ∧ c'.incarnation.ends = c.incarnation.ends ∧ c'.now = c.now :=
  arrive_reset_sync_rtt_spec lwB lwE c hne hwf_tx hwf_rx

theorem arrive_note_urgent_sync_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (seg : arrive.Seg) (base : U64)
    (hcap : c.recv_buffer.len.val ≤ Usize.max / 2) (hbase : base.val < 2 ^ 62) :
    ∃ c', arrive.Conn.note_urgent bR bM eR eM c seg base = ok c' ∧
      c' = { c with
        incarnation.recv := { c.incarnation.recv with urgent := c'.incarnation.recv.urgent }
        reports := c'.reports, incarnation.recv_cold := c'.incarnation.recv_cold, incarnation.cold_mask := c'.incarnation.cold_mask } ∧
      (c'.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = (c.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      (SackColdSync c → SackColdSync c') ∧
      (c.reports.pending = true → c'.reports.pending = true) ∧
      c'.incarnation.recv_cold.early_fin = c.incarnation.recv_cold.early_fin := by
  obtain ⟨c', hc', hc'eq, hdef, hrep⟩ := arrive_note_urgent_spec bR bM eR eM c seg base hcap hbase
  have hboth : (SackColdSync c → SackColdSync c') ∧
      c'.incarnation.recv_cold.early_fin = c.incarnation.recv_cold.early_fin := by
    unfold arrive.Conn.note_urgent at hc'
    simp only [lift, bind_ok] at hc'
    obtain ⟨_, _, hc'⟩ := bind_ok_inv hc'
    obtain ⟨_, _, hc'⟩ := bind_ok_inv hc'
    obtain ⟨_, _, hc'⟩ := bind_ok_inv hc'
    obtain ⟨_, _, hc'⟩ := bind_ok_inv hc'
    split at hc'
    · split at hc'
      · obtain ⟨_, _, hc'⟩ := bind_ok_inv hc'
        obtain ⟨c1, hc1, hc1eq, -, hsync1⟩ := refresh_cold_mask_sack_sync_spec bR bM eR eM _
        rw [hc1] at hc'; obtain rfl := ok_inj hc'
        exact ⟨fun _ => hsync1, by rw [hc1eq]⟩
      · obtain rfl := ok_inj hc'; exact ⟨fun h => h, rfl⟩
    · obtain rfl := ok_inj hc'; exact ⟨fun h => h, rfl⟩
  exact ⟨c', hc', hc'eq, hdef, hboth.1, hrep, hboth.2⟩

/-- Tight `arrive_join_early_held` preserving `RunsInv ... c'.incarnation.recv.next.val hi` and `SackColdSync`. -/
theorem arrive_join_early_held_tight_spec {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful bR bM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (lo hi : Nat)
    (hwf_buf : RingWf lwB c.recv_buffer)
    (hinv_early : RunsInv lwE c.early lo hi)
    (hnext_le : c.incarnation.recv.next.val ≤ hi)
    (hhi_room : hi - c.incarnation.recv.next.val ≤ (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (hnk : ¬ TcpLayerArrive.KeptFin c) :
    ∃ c', arrive.Conn.join_early_held bR bM eR eM c = ok c' ∧
      c' = { c with
        incarnation.ack_owed := true, incarnation.cold_mask := c'.incarnation.cold_mask,
        incarnation.recv := { c.incarnation.recv with next := c'.incarnation.recv.next}, recv_buffer := c'.recv_buffer, early := c'.early } ∧
      RingWf lwB c'.recv_buffer ∧
      c'.recv_buffer.storage = c.recv_buffer.storage ∧
      RunsInv lwE c'.early c'.incarnation.recv.next.val hi ∧
      (lwE.view c'.early.rows).length = (lwE.view c.early.rows).length ∧
      c.incarnation.recv.next.val ≤ c'.incarnation.recv.next.val ∧
      c'.incarnation.recv.next.val ≤ hi ∧
      c'.recv_buffer.len.val = c.recv_buffer.len.val + (c'.incarnation.recv.next.val - c.incarnation.recv.next.val) ∧
      (c'.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = (c.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      (SackColdSync c → SackColdSync c') := by
  unfold arrive.Conn.join_early_held
  obtain ⟨end_, r, hreach, hcap_r, hle_next, hle_hi, -, hinv_tight⟩ :=
    assemble_runs_reached_spec lwE c.early c.incarnation.recv.next lo hi hinv_early hnext_le
  simp only [hreach, bind_ok, uncurry_apply_pair]
  by_cases hgt : end_ > c.incarnation.recv.next
  · have hgtv : c.incarnation.recv.next.val < end_.val := hgt
    simp only [hgt, ↓reduceIte]
    obtain ⟨diff, hdiff, hdiffv, -⟩ := ok_of_spec
      (UScalar.sub_spec (x := end_) (y := c.incarnation.recv.next) (by omega))
    have hdiff_us : diff.val ≤ Usize.max := by have := hwf_buf.1; omega
    have hcast : (UScalar.cast .Usize diff).val = diff.val := cast_u64_usize diff hdiff_us
    obtain ⟨r1, hr1, hr1_st, -, hr1_wf, hr1_len⟩ :=
      ring_extend_spec lwB c.recv_buffer (UScalar.cast .Usize diff) hwf_buf
    set c1 := { c with incarnation.ack_owed := true, incarnation.recv := { c.incarnation.recv with next := end_}, recv_buffer := r1, early := r }
    obtain ⟨c', hc', hc'eq, hdef, hsync'⟩ := refresh_cold_mask_sack_sync_spec bR bM eR eM c1
    dsimp only [c1] at hc'
    simp only [hdiff, lift, hr1, hc', bind_ok]
    rw [TcpLayerArrive.join_kept_cond c c' end_ _ _ (by rw [hc'eq]) (by rw [hc'eq]) (by rw [hc'eq]),
      TcpLayerArrive.join_nokept_ite c c' _ _ (by rw [hc'eq]; exact Nat.le_of_lt hgtv) hnk]
    refine ⟨c', rfl, by rw [hc'eq], by rw [hc'eq]; exact hr1_wf, by rw [hc'eq]; exact hr1_st,
      by rw [hc'eq]; exact hinv_tight, by rw [hc'eq]; exact hcap_r, by rw [hc'eq]; exact hle_next,
      by rw [hc'eq]; exact hle_hi,
      by rw [hc'eq]; show r1.len.val = c.recv_buffer.len.val + (end_.val - c.incarnation.recv.next.val); omega,
      hdef, fun _ => hsync'⟩
  · simp only [hgt, ↓reduceIte]
    have heq : end_.val = c.incarnation.recv.next.val := by have : ¬ c.incarnation.recv.next.val < end_.val := hgt; omega
    rw [heq] at hinv_tight
    have heq' : c.incarnation.recv.next = end_ := UScalar.eq_of_val_eq heq.symm
    rw [bind_ok, TcpLayerArrive.join_kept_cond c { c with incarnation.ack_owed := true, early := r } end_ _ _ rfl rfl heq',
      TcpLayerArrive.join_nokept_ite c _ _ _ (Nat.le_refl _) hnk]
    exact ⟨{ c with incarnation.ack_owed := true, early := r }, rfl, rfl,
      hwf_buf, rfl, hinv_tight, hcap_r, Nat.le_refl _, hnext_le, by simp, rfl, fun h => h⟩

theorem sackColdSync_of_coldMaskSound {B E : Type} {c : conn.Conn B E}
    (hcm : ColdMaskSound c) : SackColdSync c := by
  intro hz
  by_cases h0 : c.sacked.len.val = 0
  · exact UScalar.eq_of_val_eq h0
  · exfalso
    have hpos : 0 < c.sacked.len.val := Nat.pos_of_ne_zero h0
    have hrx : coldRx c = true := by unfold coldRx; simp [hpos]
    have hval0 : (c.incarnation.cold_mask.val &&& conn.COLD_RX.val) = 0 := by
      have h0u8 : (0#u8).val = 0 := rfl
      have := congrArg UScalar.val hz; simpa only [UScalar.val_and, h0u8] using this
    exact hcm.2 hrx hval0

/-- `arrive.Conn.ingest_sack_blocks` preserving `SackBoardInv`, `COLD_DEFERRED`, and `SackColdSync`. -/
theorem arrive_ingest_sack_sync_spec {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sack_len : U8)
    (inspect : Bool)
    (hinv : SackBoardInv lwE c)
    (huna_lt : c.incarnation.send.una.val < 2 ^ 62) :
    ∃ (learned : Bool) (c' : conn.Conn B E),
      arrive.Conn.ingest_sack_blocks bR bM eR eM c sack sack_len inspect = ok (learned, c') ∧
      c' = { c with
              sacked := c'.sacked,
              incarnation.send_cold.ep_seg_sent := c'.incarnation.send_cold.ep_seg_sent,
              incarnation.cold_mask := c'.incarnation.cold_mask } ∧
      SackBoardInv lwE c' ∧
      (lwE.view c'.sacked.rows).length = (lwE.view c.sacked.rows).length ∧
      (c'.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = (c.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      ColdMaskSound c' ∧
      SackColdSync c' := by
  have limit : seq.LIMIT.val = 2 ^ 62 := seq.LIMIT_val
  obtain ⟨learned, sk, segments, mask, run, inv, size, deferred, sound⟩ :=
    TcpLayerTopCloseArriveAckSpec.ingest_sack_blocks_total_spec bR bM eR eM lwE c
      sack sack_len inspect hinv (by rw [limit]; exact huna_lt)
  exact ⟨learned, _, run, rfl, inv, size, deferred, sound, sackColdSync_of_coldMaskSound sound⟩

theorem take_bind_cont {α β : Type} {m : Result α} {f : α → Result β}
    {P : α → Prop} {Q : β → Prop}
    (hm : ∃ a, m = ok a ∧ P a) (hf : ∀ a, P a → ∃ b, f a = ok b ∧ Q b) :
    ∃ b, Std.bind m f = ok b ∧ Q b := by
  obtain ⟨a, ha, hpa⟩ := hm; rw [ha, bind_ok]; exact hf a hpa

theorem take_bind_exists_cont {α β : Type} {m : Result α} {f : α → Result β}
    {Q : β → Prop} (hm : ∃ a, m = ok a) (hf : ∀ a, ∃ b, f a = ok b ∧ Q b) :
    ∃ b, Std.bind m f = ok b ∧ Q b := by
  obtain ⟨a, ha⟩ := hm; rw [ha, bind_ok]; exact hf a

/-! ## The row tick that `Tcp.take` runs first -/

/-- Writing a row's own state back into it leaves the row unchanged. -/
theorem conn_with_state_self {B E : Type} (row : conn.Conn B E) (st : conn.State)
    (h : row.incarnation.state = st) : ({ row with incarnation.state := st } : conn.Conn B E) = row := by
  subst h; rfl

/-- Writing a row's own state back while setting `now` only sets `now`. -/
theorem conn_with_state_now {B E : Type} (row : conn.Conn B E) (st : conn.State) (n : U64)
    (h : row.incarnation.state = st) :
    ({ row with incarnation.state := st, now := n } : conn.Conn B E) = { row with now := n } := by
  subst h; rfl

/-! ## `arrive.Conn.arrive_ack` (for `IsOpenDataState` rows) -/

def ArriveAckOpenPost {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful bR bM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (st : arrive.Step) (c' : conn.Conn B E) : Prop :=
  (st = .Go ∨ st = .Drop) ∧
  OpenRowWf lwB lwE c' ∧
  (lwB.view c'.send_buffer.storage).length = (lwB.view c.send_buffer.storage).length ∧
  (lwB.view c'.recv_buffer.storage).length = (lwB.view c.recv_buffer.storage).length ∧
  (lwE.view c'.early.rows).length = (lwE.view c.early.rows).length ∧
  (lwE.view c'.sacked.rows).length = (lwE.view c.sacked.rows).length ∧
  c'.incarnation.recv = c.incarnation.recv ∧
  c'.incarnation.agreed = c.incarnation.agreed ∧
  c'.reset = c.reset ∧
  (c.owes = true → c'.owes = true) ∧
  c'.generation = c.generation ∧
  c'.incarnation.ends = c.incarnation.ends ∧
  c'.now = c.now ∧
  c'.reports = c.reports ∧
  c'.incarnation.ts_recent = c.incarnation.ts_recent ∧
  c'.incarnation.last_ack_sent = c.incarnation.last_ack_sent ∧
  (c'.incarnation.state = c.incarnation.state ∨ (c.incarnation.state = .FinWait1 ∧ c'.incarnation.state = .FinWait2)) ∧
  (c.incarnation.ack_owed = true → c'.incarnation.ack_owed = true) ∧
  (c'.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) =
    (c.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
  c'.incarnation.timers.ack = c.incarnation.timers.ack ∧
  ((c.state ≠ .FinWait1 ∨ c'.state ≠ .FinWait2 ∨ c'.orphaned = false) →
    c'.incarnation.timers.time_wait = c.incarnation.timers.time_wait) ∧
  (c'.incarnation.timers.persist = c.incarnation.timers.persist ∨
    (c.incarnation.state ≠ .Established ∧ c'.incarnation.timers.persist = seq.FAR)) ∧
  (c'.incarnation.timers.wake.val =
    min c'.incarnation.timers.retransmit.val
      (min c'.incarnation.timers.ack.val
        (min c'.incarnation.timers.time_wait.val (min c'.incarnation.timers.persist.val c'.incarnation.timers.idle.val))) ∨
   c'.incarnation.timers = c.incarnation.timers)

theorem ack_send_bounds (iss una next mx ack : Nat) (h1 : iss ≤ una) (h2 : una ≤ next)
    (h3 : next ≤ mx) (h5 : mx - una ≤ 1073741826) (hack : ack ≤ mx) :
    iss ≤ max una ack ∧
    max una ack ≤ (if una < ack then max next ack else next) ∧
    (if una < ack then max next ack else next) ≤ mx ∧
    mx - max una ack ≤ 1073741826 := by
  refine ⟨by omega, ?_, ?_, by omega⟩ <;> split <;> omega

theorem bool_cases_or {b : Bool} {P Q : Prop} (h0 : b = false → P) (h1 : b = true → Q) : P ∨ Q := by
  cases b
  · exact Or.inl (h0 rfl)
  · exact Or.inr (h1 rfl)

variable {M Bf Rn Rw Ow : Type}

/-- The data receive row facts follow from the selected slot and its open state. -/
theorem openRowWf_of_slot
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (TcpProtoSpec.HostForm.Inc Msg)}
    {l : List (TcpProtoSpec.HostCalls.CallsEv Msg)} {i : Usize} {row : conn.Conn Bf Rn}
    (rows : RowsInv mem laws config key cookieKey s cs l) (slot : SlotSome mem s i row)
    (state : IsOpenDataState row.incarnation.state) : OpenRowWf (bufLaw laws) (runsLaw laws) row := by
  have recvRing := (rows.slot_wf i row slot).recv_ring
  have sendRing := (rows.slot_wf i row slot).send_ring
  have sack := (rows.slot_wf i row slot).sack_board
  have early := (rows.slot_wf i row slot).early_runs
  have live := (rows.slot_wf i row slot).connected
  obtain ⟨sendCycle, issUna, unaNext, nextMax, maxLimit, sendSpan, sendWindow, maxWindow,
    sendShift, recvShift, recvCycle, irsNext, nextEdge, recvWindow, -, edgeLimit, rttConfig,
    rttBound, -, -, -, -, -, -, checksum, congestion, -⟩ := live (open_has_four_tuple state)
  exact
    { open_state := state
      wf_tx := sendRing
      flight := (rows.slot_wf i row slot).flight
      wf_rx := recvRing
      sack_inv := sack
      sack_sync := sackColdSync_of_coldMaskSound (rows.cold_mask_sound i row slot)
      early_inv := early
      send_cycle := sendCycle
      send_iss_una := issUna
      send_una_nxt := unaNext
      send_nxt_max := nextMax
      send_max_lim := maxLimit
      send_span := span_of_room sendSpan
      send_win := sendWindow
      send_max_win := maxWindow
      send_shift := sendShift
      recv_shift := recvShift
      recv_cycle := recvCycle
      recv_irs_nxt := irsNext
      recv_nxt_edge := nextEdge
      recv_win := recvWindow
      recv_nxt_lim := by omega_c
      rtt_cfg := rttConfig
      rtt_b := rttBound
      cong_wf := congestion
      tx_cache := checksum }

#print axioms open_ne_synr
#print axioms open_ne_tw
#print axioms open_ne_closed
#print axioms open_has_four_tuple
#print axioms open_hi_u64
#print axioms decode_ok_bounds
#print axioms arrive_seg_of_spec
#print axioms arrive_segment_length_spec
#print axioms arrive_reset_for_spec
#print axioms pseudo_const_lt
#print axioms sackColdSync_of_coldMaskSound
#print axioms arrive_ingest_sack_sync_spec
#print axioms openRowWf_of_slot

end TcpLayerTopDataTake
