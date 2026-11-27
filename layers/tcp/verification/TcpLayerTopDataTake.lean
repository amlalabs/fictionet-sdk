import TcpLayerTopDataCong
import TcpLayerArrive
import TcpLayerTopCloseArriveAckOfSynSpec
import TcpLayerTopCloseArriveAckSpec
import TcpLayerTopCloseArriveAckSyncSpec

/-! # Per-function `*_spec` lemmas for Phase 2 synchronized arrival (`arrive_ack`, `arrive_open*`, `arrive_row_with`, `Tcp.take*`)

Clean, total, named-projection `*_spec` lemmas for Phase 2 (`IsPhase2Arrival`:
`IsOpenDataState row.incarnation.state`, `hasFin = false`, `HasFourTuple row.incarnation.state`) preserving
all `RowsInv` / `NotBeforeInv` / `DueInv` structural fields and characterizing each
branch cleanly for `TcpLayerTopDataArrive.lean`:
* Decode/segment/host helpers: `decode_ok_bounds`, `arrive_seg_of_spec`,
  `arrive_segment_length_spec`, `arrive_reset_for_spec`, `ends_of_spec`,
  `tcp_step_clock_spec`, `conn_tx_tos_spec`, `tcp_owe_with_spec`, `find_for_congr`
* Open-row text, SACK ingest, and tick wrappers: `arrive_text_nofin_open_spec`,
  `arrive_ingest_sack_sync_spec`, `output_tick_open_spec`
* `arrive.Conn.arrive_ack` (open data rows)
* `arrive.Conn.arrive_open_general`, `arrive.Conn.arrive_open`, `arrive.Conn.arrive_open_with`
  (open data rows, `hasFin = false`)
* `arrive_row_with` (open data rows, `hasFin = false`: `tick` + `heard` + `arrive_open_with` / `reset_for`)
* `Tcp.take_general`, `Tcp.take`, `Tcp.take_with_ce` under Phase 2 arrival hypotheses
  (covering `Arrived.Untaken`, fast RX data path, fast RX pure-ACK path, and slow `take_general` path)

All proofs use named field projections (`s.field`, `{ s with ... }`) and never unfold
`arrive.Conn.update_window_scaled` (calling `arrive_update_window_scaled_spec` /
`arrive_update_window_spec` from `TcpLayerTopDataArriveCore` instead).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopDataRing TcpLayerTopDataUser TcpLayerTopDataRuns
open TcpLayerTopDataArriveCore TcpLayerTopDataArriveText TcpLayerTopDataArriveAck
open TcpLayerTopDataTick TcpLayerTopDataFast TcpLayerTopDataCong TcpLayerTopAssembly

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataTake

/-- `omega` after reading the row-field abbreviations of `TcpLayerScoreboard`
(`c.recv` for `c.incarnation.recv`, ...) as the fields they name. -/
local macro "omega_c" : tactic =>
  `(tactic| ((try simp only [conn.Conn.state, conn.Conn.ack_owed, conn.Conn.idle, conn.Conn.resend, conn.Conn.keep_alive_owed, conn.Conn.ts_recent, conn.Conn.cold_mask, conn.Conn.has_rx_ack_window, conn.Conn.last_rx_ack_window, conn.Conn.last_ack_sent, conn.Conn.last_send, conn.Conn.ends, conn.Conn.tx_base_sum, conn.Conn.tx_max_len, conn.Conn.agreed, conn.Conn.timers, conn.Conn.send, conn.Conn.recv, conn.Conn.congestion, conn.Conn.rtt, conn.Conn.rtt_config, conn.Conn.opened, conn.Conn.isn, conn.Conn.probes_unanswered, conn.Conn.probe_answered, conn.Conn.last_heard, conn.Conn.keep_alive_from, conn.Conn.outstanding_since, conn.Conn.keep_alive_at, conn.Conn.user_timeout_at, conn.Conn.soft_error, conn.Conn.retrans, conn.Conn.karn, conn.Conn.challenge, conn.Conn.ecn, conn.Conn.send_cold, conn.Conn.recv_cold, conn.Conn.cc, conn.Conn.tw_at_far, conn.Conn.nagle, conn.Conn.user_timeout_ms, conn.Conn.keep_alive_ms, conn.Conn.tos, conn.Conn.hop_limit, conn.Conn.offer_timestamps, conn.Conn.ack_delay_ms] at *) <;> omega))

open TcpLayerArrive (ok_inj bind_ok_inv add_ok sub_ok cast_usize_u64)
open TcpLayerAcceptable (ok_of_spec sub0_spec lift_seq_spec acceptable_spec)
open TcpLayerSackInv (RunsInv SackBoardInv)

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
  have hlim : seq.LIMIT.val = 4611686018427387904 := by unfold seq.LIMIT; decide
  have hcap : (lwB.view c.recv_buffer.storage).length ≤ Usize.max / 2 := hwf.wf_rx.1
  have hu : Usize.max ≤ U64.max := usize_max_le_u64_max
  have h64 : U64.max = 2 ^ 64 - 1 := u64_max_val
  have hlt := hwf.recv_nxt_lim
  omega

private theorem openRowWf_with_meta {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {c c' : conn.Conn B E} (hwf : OpenRowWf lwB lwE c)
    (hst : c'.incarnation.state = c.incarnation.state) (hsnd : c'.incarnation.send = c.incarnation.send) (hrcv : c'.incarnation.recv = c.incarnation.recv)
    (hsack : c'.sacked = c.sacked) (hcm : c'.incarnation.cold_mask = c.incarnation.cold_mask)
    (hag : c'.incarnation.agreed = c.incarnation.agreed) (hrttc : c'.incarnation.rtt_config = c.incarnation.rtt_config) (hrtt : c'.incarnation.rtt = c.incarnation.rtt)
    (hcong : c'.incarnation.congestion = c.incarnation.congestion) (hcc : c'.incarnation.cc = c.incarnation.cc)
    (hends : c'.incarnation.ends = c.incarnation.ends) (hbs : c'.incarnation.tx_base_sum = c.incarnation.tx_base_sum) (hml : c'.incarnation.tx_max_len = c.incarnation.tx_max_len)
    (hsb : c'.send_buffer = c.send_buffer) (hrb : c'.recv_buffer = c.recv_buffer) (hel : c'.early = c.early) :
    OpenRowWf lwB lwE c' :=
  { open_state := by rw [hst]; exact hwf.open_state
    wf_tx := by rw [hsb]; exact hwf.wf_tx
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

theorem decode_received_ok_bounds (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8)
    (decoded : fictionet_proto_tcp.segment.Decoded)
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded)) :
    20 ≤ bytes.length ∧
    bytes.length ≤ 65535 ∧
    5 ≤ decoded.fields.data_offset.val ∧
    4 * decoded.fields.data_offset.val ≤ bytes.length ∧
    (∀ w0 i1, be32 bytes 0#usize = ok w0 → w0 >>> 16#i32 = ok i1 →
      UScalar.cast .U16 i1 = decoded.fields.source_port ∧
      UScalar.cast .U16 (w0 &&& 65535#u32) = decoded.fields.destination_port) := by
  unfold fictionet_proto_tcp.segment.decode_received at hdec
  have hfix : fictionet_proto_tcp.segment.FIXED_LEN.val = 20 := by
    unfold fictionet_proto_tcp.segment.FIXED_LEN; decide
  have hlenv : (Slice.len bytes).val = bytes.length := Slice.len_val _
  by_cases h1 : Slice.len bytes < fictionet_proto_tcp.segment.FIXED_LEN
  · simp only [h1, ↓reduceIte] at hdec; cases ok_inj hdec
  have h20 : 20 ≤ bytes.length := by
    have : ¬ (Slice.len bytes).val < fictionet_proto_tcp.segment.FIXED_LEN.val := h1; omega
  simp only [h1, ↓reduceIte] at hdec
  obtain ⟨ml, hml, hdec⟩ := bind_ok_inv hdec
  have hml_le : ml.val ≤ 65535 := by
    unfold fictionet_proto_tcp.segment.max_segment_len at hml
    cases net <;> (obtain rfl := ok_inj hml; decide)
  by_cases h2 : ml < Slice.len bytes
  · simp only [h2, ↓reduceIte] at hdec; cases ok_inj hdec
  have h65 : bytes.length ≤ 65535 := by
    have : ¬ ml.val < (Slice.len bytes).val := h2; omega
  simp only [h2, ↓reduceIte] at hdec
  obtain ⟨b12, hb12, hdec⟩ := bind_ok_inv hdec
  obtain ⟨do8, hdo8, hdec⟩ := bind_ok_inv hdec
  by_cases h3 : do8 < 5#u8
  · simp only [h3, ↓reduceIte] at hdec; cases ok_inj hdec
  have hdo5_raw : 5 ≤ do8.val := by
    have : ¬ do8.val < (5#u8).val := h3
    have h5 : (5#u8).val = 5 := rfl; omega
  simp only [h3, ↓reduceIte, lift, bind_ok] at hdec
  obtain ⟨hdr_len, hhdr_len, hdec⟩ := bind_ok_inv hdec
  by_cases h4 : Slice.len bytes < hdr_len
  · simp only [h4, ↓reduceIte] at hdec; cases ok_inj hdec
  simp only [h4, ↓reduceIte] at hdec
  obtain ⟨chk_ok, -, hdec⟩ := bind_ok_inv hdec
  cases chk_ok with
  | false => simp only [Bool.false_eq_true, ↓reduceIte] at hdec; cases ok_inj hdec
  | true =>
    simp only [↓reduceIte] at hdec
    obtain ⟨flds, hflds, hdec⟩ := bind_ok_inv hdec
    obtain ⟨_, _, hdec⟩ := bind_ok_inv hdec
    obtain ⟨opts, _, hdec⟩ := bind_ok_inv hdec
    have hdec_eq := core.result.Result.Ok.inj (ok_inj hdec)
    have hf_eq : decoded.fields = flds := by rw [← hdec_eq]
    obtain ⟨flds', hflds', hfok⟩ := ok_of_spec (TcpSegmentRfc.fields_spec bytes h20)
    rw [hflds] at hflds'
    obtain rfl := ok_inj hflds'
    have hblen : bytes.val.length = bytes.length := rfl
    have hdo_eq : flds.data_offset.val = do8.val := by
      have hb12' : b12 = bytes.val[12]! := by
        have h12 : (12#usize).val = 12 := rfl
        obtain ⟨b12', hb12', hb12v⟩ := ok_of_spec
          (Slice.index_usize_spec bytes 12#usize (by omega))
        rw [hb12] at hb12'; obtain rfl := ok_inj hb12'
        rw [hb12v, ← getElem!_pos _ (12#usize).val (by omega), h12]
      obtain ⟨do8', hdo8', hdo8v, -⟩ := ok_of_spec
        (UScalar.ShiftRight_IScalar_spec (x := b12) (y := 4#i32) (by decide) (by simp only [UScalarTy.numBits]; decide))
      rw [hdo8] at hdo8'; obtain rfl := ok_inj hdo8'
      have h4i : (4#i32).toNat = 4 := by decide
      rw [hfok.off, TcpSegmentRfc.byteAt_tb bytes.val 12 (by omega), hdo8v,
        Nat.shiftRight_eq_div_pow, h4i, hb12']
    have h4do : 4 * flds.data_offset.val ≤ bytes.length := by
      have hcast : (UScalar.cast .Usize do8).val = do8.val := by
        rw [UScalar.cast_val_eq]
        have hlt : do8.val < 256 := by have := do8.hBounds; simpa using this
        have hge := usize_max_ge; rw [Usize.max_def] at hge
        rcases System.Platform.numBits_eq with h | h <;>
          simp only [UScalarTy.numBits, Usize.numBits, h] at hge ⊢ <;>
          exact Nat.mod_eq_of_lt (by omega)
      have h4u : (4#usize).val = 4 := rfl
      have hdo8_lt : do8.val < 256 := by have := do8.hBounds; simpa using this
      obtain ⟨hl', hhl', hhlv⟩ := ok_of_spec
        (UScalar.mul_spec (x := 4#usize) (y := UScalar.cast .Usize do8)
          (by rw [usize_max_eq, h4u, hcast]; have := usize_max_ge; omega))
      rw [hhdr_len] at hhl'; obtain rfl := ok_inj hhl'
      rw [h4u, hcast] at hhlv
      have : ¬ (Slice.len bytes).val < hdr_len.val := h4
      rw [hdo_eq]; omega
    rw [hf_eq]
    refine ⟨h20, h65, by omega, h4do, fun w0 i1 hw0 hi1 => ?_⟩
    have hbe_eq : be32 bytes 0#usize = fictionet_proto_tcp.segment.be32 bytes 0#usize := rfl
    rw [hbe_eq] at hw0
    obtain ⟨w0', hw0', hw0v⟩ := ok_of_spec (TcpSegmentRfc.be32_spec bytes 0#usize (by
      have h0 : (0#usize).val = 0 := rfl; omega))
    rw [hw0] at hw0'; obtain rfl := ok_inj hw0'
    obtain ⟨i1', hi1', hi1v, -⟩ := ok_of_spec
      (UScalar.ShiftRight_IScalar_spec (x := w0) (y := 16#i32) (by decide) (by simp only [UScalarTy.numBits]; decide))
    rw [hi1] at hi1'; obtain rfl := ok_inj hi1'
    have h0v : (0#usize).val = 0 := rfl
    simp only [h0v, Nat.zero_add] at hw0v
    have hb0 : bytes.val[0]!.val < 256 := by have := bytes.val[0]!.hBounds; simpa using this
    have hb1 : bytes.val[1]!.val < 256 := by have := bytes.val[1]!.hBounds; simpa using this
    have hb2 : bytes.val[2]!.val < 256 := by have := bytes.val[2]!.hBounds; simpa using this
    have hb3 : bytes.val[3]!.val < 256 := by have := bytes.val[3]!.hBounds; simpa using this
    have hsp_nat : flds.source_port.val = bytes.val[0]!.val * 256 + bytes.val[1]!.val := by
      rw [hfok.src, TcpSegmentRfc.be16At_tb bytes.val 0 (by omega)]
    have hdp_nat : flds.destination_port.val = bytes.val[2]!.val * 256 + bytes.val[3]!.val := by
      rw [hfok.dst, TcpSegmentRfc.be16At_tb bytes.val 2 (by omega)]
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
  rw [arrive_has_spec, bind_ok]
  set syn : U64 := if (seg.flags &&& arrive.SYN) != 0#u8 then 1#u64 else 0#u64
  have hsyn : (if ((seg.flags &&& arrive.SYN) != 0#u8) = true then ok 1#u64 else ok 0#u64) = ok syn := by
    by_cases h : ((seg.flags &&& arrive.SYN) != 0#u8) = true <;>
      simp only [h, Bool.false_eq_true, ↓reduceIte, syn]
  have hsynv : syn.val = if (seg.flags &&& arrive.SYN) != 0#u8 then 1 else 0 := by
    dsimp only [syn]; split <;> rfl
  rw [hsyn, bind_ok, arrive_has_spec, bind_ok]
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
  rw [arrive_has_spec, bind_ok]
  by_cases hrst : ((seg.flags &&& arrive.RST) != 0#u8) = true
  · simp only [hrst, ↓reduceIte]; exact ⟨.None, rfl, fun _ => rfl⟩
  · simp only [hrst, Bool.false_eq_true, ↓reduceIte, arrive_has_spec, bind_ok]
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

theorem ends_of_spec (net : fictionet_proto_tcp.segment.Network) (sp dp : U16) :
    ∃ e : conn.Ends, ends_of net sp dp = ok e ∧ e.local_port = dp ∧ e.remote_port = sp := by
  unfold ends_of
  cases net <;> exact ⟨_, rfl, rfl, rfl⟩

theorem tcp_step_clock_spec {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow) (now : U64) :
    Tcp.step_clock mem s now =
      ok (if now > s.clock then now else s.clock,
          if now > s.clock then { s with clock := now } else s) := by
  unfold Tcp.step_clock
  by_cases h : now > s.clock <;> simp only [h, ↓reduceIte]

theorem conn_tx_tos_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (seqNo text : U64) (flags : U8) :
    ∃ tos : U8, conn.Conn.tx_tos bR bM eR eM c seqNo text flags = ok tos := by
  unfold conn.Conn.tx_tos
  cases c.incarnation.agreed.ecn with
  | Off => simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]; exact ⟨c.settings.tos &&& 252#u8, rfl⟩
  | On =>
    simp only [lift, bind_ok, ↓reduceIte]
    split <;> exact ⟨_, rfl⟩

theorem tcp_owe_with_ts_spec {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (s : Tcp M Bf Rn Rw Ow) (ends : conn.Ends) (reply : arrive.Reply)
    (tos : U8) (hop : Option U8) (ts_present : Bool) (ts_val ts_ecr : U32)
    (_hcap_pos : 0 < ((owedLaw laws).view s.owed).length)
    (hcap_ok : ((owedLaw laws).view s.owed).length ≤ Usize.max / 2)
    (hlen_le : s.owed_len.val ≤ ((owedLaw laws).view s.owed).length)
    (hstart_lt : s.owed_start.val < ((owedLaw laws).view s.owed).length) :
    ∃ s', Tcp.owe_with_ts mem s ends reply tos hop ts_present ts_val ts_ecr = ok s' ∧
      s' = { s with owed := s'.owed, owed_len := s'.owed_len } ∧
      ((owedLaw laws).view s'.owed).length = ((owedLaw laws).view s.owed).length ∧
      s'.owed_len.val ≤ ((owedLaw laws).view s'.owed).length ∧
      (reply = .None → s'.owed_len = s.owed_len ∧ (owedLaw laws).view s'.owed = (owedLaw laws).view s.owed) ∧
      (s.owed_len.val < ((owedLaw laws).view s.owed).length → reply ≠ .None →
        s'.owed_len.val = s.owed_len.val + 1) := by
  unfold Tcp.owe_with_ts
  obtain ⟨back, hmut, hback⟩ := (owedLaw laws).as_mut s.owed
  simp only [hmut, bind_ok, uncurry_apply_pair]
  set places := (owedLaw laws).view s.owed
  set size := Slice.len places
  have hszv : size.val = places.length := Slice.len_val _
  by_cases hfull : s.owed_len >= size
  · have hfv : places.length ≤ s.owed_len.val := by rw [← hszv]; exact hfull
    simp only [hfull, ↓reduceIte]
    have hv := hback places rfl
    exact ⟨_, rfl, rfl, by rw [hv], by rw [hv]; exact hlen_le, fun _ => ⟨rfl, hv⟩, fun hlt _ => by omega⟩
  · have hltv : s.owed_len.val < places.length := by
      have : ¬ size.val ≤ s.owed_len.val := hfull; omega
    simp only [hfull, ↓reduceIte]
    cases reply with
    | None =>
      have hv := hback places rfl
      exact ⟨_, rfl, rfl, by rw [hv], by rw [hv]; exact hlen_le, fun _ => ⟨rfl, hv⟩, fun _ hne => absurd rfl hne⟩
    | Reset seqNo =>
      obtain ⟨at_, hat_, hatv⟩ := ok_of_spec
        (UScalar.add_spec (x := s.owed_start) (y := s.owed_len) (by rw [usize_max_eq]; omega))
      have hat1 : ∃ at1 : Usize, (if at_ >= size then at_ - size else ok at_) = ok at1 ∧ at1.val < places.length := by
        by_cases hge : at_ >= size
        · have hgev : size.val ≤ at_.val := hge
          simp only [hge, ↓reduceIte]
          obtain ⟨a1, ha1, ha1v, -⟩ := ok_of_spec (UScalar.sub_spec (x := at_) (y := size) hgev)
          exact ⟨a1, ha1, by omega⟩
        · have : ¬ size.val ≤ at_.val := hge
          simp only [hge, ↓reduceIte]
          exact ⟨at_, rfl, by omega⟩
      obtain ⟨at1, hat1_eq, hat1_lt⟩ := hat1
      obtain ⟨pl1, hpl1, hpl1_eq⟩ := ok_of_spec
        (Slice.update_spec places at1
          { ends, seq := seqNo, ack := 0#u32, flags := arrive.RST, tos, hop_limit := hop,
            ts_present, ts_val, ts_ecr } hat1_lt)
      have hpl1_len : pl1.length = places.length := by
        rw [hpl1_eq]; show (places.set at1 _).val.length = places.val.length
        rw [Slice.set_val_eq, List.length_set]
      have h1s : (1#usize).val = 1 := rfl
      obtain ⟨len1, hlen1, hlen1v⟩ := ok_of_spec
        (UScalar.add_spec (x := s.owed_len) (y := 1#usize) (by rw [usize_max_eq]; omega))
      simp only [hat_, hat1_eq, hpl1, hlen1, bind_ok]
      have hv := hback pl1 hpl1_len
      exact ⟨_, rfl, rfl, by rw [hv]; exact hpl1_len, by dsimp only; rw [hv, hpl1_len]; omega,
        (fun h => nomatch h), fun _ _ => by dsimp only; omega⟩
    | ResetAck ackNo =>
      simp only [lift, bind_ok]
      obtain ⟨at_, hat_, hatv⟩ := ok_of_spec
        (UScalar.add_spec (x := s.owed_start) (y := s.owed_len) (by rw [usize_max_eq]; omega))
      have hat1 : ∃ at1 : Usize, (if at_ >= size then at_ - size else ok at_) = ok at1 ∧ at1.val < places.length := by
        by_cases hge : at_ >= size
        · have hgev : size.val ≤ at_.val := hge
          simp only [hge, ↓reduceIte]
          obtain ⟨a1, ha1, ha1v, -⟩ := ok_of_spec (UScalar.sub_spec (x := at_) (y := size) hgev)
          exact ⟨a1, ha1, by omega⟩
        · have : ¬ size.val ≤ at_.val := hge
          simp only [hge, ↓reduceIte]
          exact ⟨at_, rfl, by omega⟩
      obtain ⟨at1, hat1_eq, hat1_lt⟩ := hat1
      obtain ⟨pl1, hpl1, hpl1_eq⟩ := ok_of_spec
        (Slice.update_spec places at1
          { ends, seq := 0#u32, ack := ackNo, flags := arrive.RST ||| arrive.ACK, tos, hop_limit := hop,
            ts_present, ts_val, ts_ecr } hat1_lt)
      have hpl1_len : pl1.length = places.length := by
        rw [hpl1_eq]; show (places.set at1 _).val.length = places.val.length
        rw [Slice.set_val_eq, List.length_set]
      have h1s : (1#usize).val = 1 := rfl
      obtain ⟨len1, hlen1, hlen1v⟩ := ok_of_spec
        (UScalar.add_spec (x := s.owed_len) (y := 1#usize) (by rw [usize_max_eq]; omega))
      simp only [hat_, hat1_eq, hpl1, hlen1, bind_ok]
      have hv := hback pl1 hpl1_len
      exact ⟨_, rfl, rfl, by rw [hv]; exact hpl1_len, by dsimp only; rw [hv, hpl1_len]; omega,
        (fun h => nomatch h), fun _ _ => by dsimp only; omega⟩

theorem find_for_congr {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow)
    (s1 s2 : Tcp M Bf Rn Rw Ow) (net : fictionet_proto_tcp.segment.Network) (sp dp : U16)
    (hcnt : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s2.rows =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s1.rows)
    (hrow : ∀ j, mem.fictionet_corelayerRowsSelf_RowsConnInst.row s2.rows j =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s1.rows j)
    (r : Option Usize)
    (h1 : Tcp.find_for mem s1 net sp dp = ok r) :
    Tcp.find_for mem s2 net sp dp = ok r := by
  have hloop : ∀ (count listener at_ : Usize) (res : Option Usize),
      Tcp.find_for_loop mem s1.rows net sp dp count listener at_ = ok res →
      Tcp.find_for_loop mem s2.rows net sp dp count listener at_ = ok res := by
    intro count
    suffices ∀ (fuel : Nat) (listener at_ : Usize) (res : Option Usize),
        count.val - at_.val ≤ fuel →
        Tcp.find_for_loop mem s1.rows net sp dp count listener at_ = ok res →
        Tcp.find_for_loop mem s2.rows net sp dp count listener at_ = ok res by
      intro listener at_ res h; exact this (count.val - at_.val) listener at_ res (Nat.le_refl _) h
    intro fuel
    induction fuel with
    | zero =>
      intro listener at_ res hfuel h
      unfold Tcp.find_for_loop at h ⊢
      have hge : ¬ (at_ < count) := fun hlt => by have : at_.val < count.val := hlt; omega
      simp only [hge, ↓reduceIte] at h ⊢; exact h
    | succ fuel ih =>
      intro listener at_ res hfuel h
      unfold Tcp.find_for_loop at h ⊢
      by_cases hlt : at_ < count
      · have hltv : at_.val < count.val := hlt
        simp only [hlt, ↓reduceIte] at h ⊢
        rw [hrow at_]
        obtain ⟨o, ho, h⟩ := bind_ok_inv h
        rw [ho, bind_ok]
        cases o with
        | none =>
          dsimp only at h ⊢
          obtain ⟨at1, hat1, h⟩ := bind_ok_inv h
          rw [hat1, bind_ok]
          have hat1v := add_ok _ _ _ hat1
          exact ih listener at1 res (by have : (1#usize).val = 1 := rfl; omega) h
        | some row =>
          dsimp only at h ⊢
          obtain ⟨m, hm, h⟩ := bind_ok_inv h
          rw [hm, bind_ok]
          cases m with
          | Connection => exact h
          | Listener =>
            dsimp only at h ⊢
            obtain ⟨l1, hl1, h⟩ := bind_ok_inv h
            rw [hl1, bind_ok]
            obtain ⟨at1, hat1, h⟩ := bind_ok_inv h
            rw [hat1, bind_ok]
            have hat1v := add_ok _ _ _ hat1
            exact ih l1 at1 res (by have : (1#usize).val = 1 := rfl; omega) h
          | No =>
            dsimp only at h ⊢
            obtain ⟨at1, hat1, h⟩ := bind_ok_inv h
            rw [hat1, bind_ok]
            have hat1v := add_ok _ _ _ hat1
            exact ih listener at1 res (by have : (1#usize).val = 1 := rfl; omega) h
      · simp only [hlt, ↓reduceIte] at h ⊢; exact h
  unfold Tcp.find_for at h1 ⊢
  obtain ⟨count, hcount, h1⟩ := bind_ok_inv h1
  rw [hcnt, hcount, bind_ok]
  exact hloop count count 0#usize r h1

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

private theorem openArrivePost_with_owes {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {c c' : conn.Conn B E} (hp : OpenArrivePost lwB lwE c c') (ow : Bool) :
    OpenArrivePost lwB lwE c { c' with owes := ow } := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := hp
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, ?_⟩
  rcases h13 with hcl | ⟨hwf, hdef, hack, htm⟩
  · exact Or.inl hcl
  · exact Or.inr ⟨openRowWf_with_meta hwf rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,
      hdef, hack, htm⟩

private theorem close_row_sack_sync {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {c c' : conn.Conn B E}
    (h : arrive.Conn.close_row bR bM eR eM c = ok c')
    (hsync : SackColdSync c) : SackColdSync c' := by
  unfold arrive.Conn.close_row at h
  simp only [lift, bind_ok] at h
  have hcm : (c.incarnation.cold_mask &&& ~~~(conn.COLD_DEFERRED ||| conn.COLD_IW)) &&& conn.COLD_RX =
      c.incarnation.cold_mask &&& conn.COLD_RX := by
    apply UScalar.eq_of_val_eq
    have hnot : (~~~(conn.COLD_DEFERRED ||| conn.COLD_IW)).val = 243 := by
      unfold conn.COLD_DEFERRED conn.COLD_IW; decide
    have hrx : conn.COLD_RX.val = 2 := by unfold conn.COLD_RX; decide
    have h243_2 : 243 &&& 2 = 2 := by decide
    rw [UScalar.val_and, UScalar.val_and, UScalar.val_and, hnot, hrx, Nat.and_assoc, h243_2]
  cases hr : c.reset <;> simp only [hr, lift, bind_ok, uncurry_apply_pair] at h <;>
    (obtain rfl := ok_inj h; intro hz; exact hsync (by rw [← hcm]; exact hz))

private theorem arrive_hold_early_min_sync_spec {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful bR bM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (at_ text : Usize) (bytes : Slice U8) (position : U64) (lo hi : Nat)
    (hwf_buf : RingWf lwB c.recv_buffer)
    (hinv_early : RunsInv lwE c.early lo hi)
    (hsync : SackColdSync c)
    (hpos_ge : c.incarnation.recv.next.val ≤ position.val)
    (hlo : lo ≤ position.val)
    (hseg : at_.val + text.val ≤ bytes.length)
    (hhi_fit : min c.incarnation.recv.edge.val
      (c.incarnation.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)) ≤ hi)
    (hhi_u64 : hi ≤ U64.max) :
    ∃ c', arrive.Conn.hold_early bR bM eR eM c at_ text bytes position = ok c' ∧
      c' = { c with
        incarnation.ack_owed := true
        incarnation.cold_mask := c'.incarnation.cold_mask
        incarnation.recv_cold := c'.incarnation.recv_cold
        recv_buffer := c'.recv_buffer, early := c'.early } ∧
      RingWf lwB c'.recv_buffer ∧
      (lwB.view c'.recv_buffer.storage).length = (lwB.view c.recv_buffer.storage).length ∧
      c'.recv_buffer.len = c.recv_buffer.len ∧
      RunsInv lwE c'.early lo hi ∧
      (lwE.view c'.early.rows).length = (lwE.view c.early.rows).length ∧
      (c'.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = (c.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      SackColdSync c' := by
  obtain ⟨c', hc', hc'eq, hwf', hcap', -, hlen', -, hinv', hcapE', hdef', hsync'⟩ :=
    arrive_hold_early_min_spec lwB lwE c at_ text bytes position lo hi hwf_buf hinv_early
      hpos_ge hlo hseg hhi_fit hhi_u64
  exact ⟨c', hc', hc'eq, hwf', hcap', hlen', hinv', hcapE', hdef', hsync' hsync⟩

private theorem arrive_reset_sync_full_spec {B E : Type}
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

private theorem arrive_note_urgent_sync_spec {B E : Type}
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
private theorem arrive_join_early_held_tight_spec {B E : Type}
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

/-- Tight `arrive_text` specification for open rows with `hasFin = false`: preserves the
exact `RowsInv` `RunsInv` bound `[recv.next, min recv.edge (recv.next + room)]`,
`recv.next ≤ recv.edge`, and `SackColdSync`. -/
private theorem take_text_in_order_min_spec {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful bR bM) (lwE : PoolProofs.Lawful eR eM)
    (c1 : conn.Conn B E) (seg : arrive.Seg) (bytes : Slice U8) (from_ count offered : Usize)
    (hwf1 : OpenRowWf lwB lwE c1)
    (hno_fin : (seg.flags &&& arrive.FIN) = 0#u8)
    (hcnt_le_rm : count.val ≤ (lwB.view c1.recv_buffer.storage).length - c1.recv_buffer.len.val)
    (hcnt_le_win : count.val ≤ c1.incarnation.recv.edge.val - c1.incarnation.recv.next.val)
    (hfit : from_.val + count.val ≤ bytes.length)
    (hnk : ¬ TcpLayerArrive.KeptFin c1) :
    ∃ (c_m : conn.Conn B E) (taken : Usize),
      (if c1.early.len = 0#usize then do
         let i5' ← from_ + count
         let s ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) bytes { start := from_, «end» := i5' }
         let (n, r) ← ring.Ring.write bR bM c1.recv_buffer s
         let i6 ← lift (UScalar.cast .U64 n)
         let i7 ← c1.incarnation.recv.next + i6
         ok ({ c1 with incarnation.recv := { c1.incarnation.recv with next := i7}, recv_buffer := r }, n)
       else do
         let i5 ← lift (UScalar.cast .U64 count)
         let i6 ← arrive.Conn.fin_room bR bM eR eM c1
         let i7 ← seq.min64 i5 i6
         let count1 ← lift (UScalar.cast .Usize i7)
         let i8 ← from_ + count1
         let s ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) bytes { start := from_, «end» := i8 }
         let self2 ← arrive.Conn.write_uncovered bR bM eR eM c1 c1.incarnation.recv.next s
         let r ← ring.Ring.extend bR bM self2.recv_buffer count1
         let i9 ← lift (UScalar.cast .U64 count1)
         let i10 ← self2.incarnation.recv.next + i9
         let b ← arrive.has seg.flags arrive.FIN
         let self3 ←
           if (b && (count1 = offered)) && (i10 < self2.incarnation.recv.edge) then
             ok { self2 with incarnation.recv := { self2.incarnation.recv with next := i10}, recv_buffer := r }
           else
             arrive.Conn.join_early_held bR bM eR eM
               { self2 with incarnation.recv := { self2.incarnation.recv with next := i10}, recv_buffer := r }
         ok (self3, count1)) = ok (c_m, taken) ∧
      c_m = { c1 with
        incarnation.ack_owed := c_m.incarnation.ack_owed, incarnation.cold_mask := c_m.incarnation.cold_mask,
        incarnation.recv := { c1.incarnation.recv with next := c_m.incarnation.recv.next}, recv_buffer := c_m.recv_buffer, early := c_m.early } ∧
      RingWf lwB c_m.recv_buffer ∧
      (lwB.view c_m.recv_buffer.storage).length = (lwB.view c1.recv_buffer.storage).length ∧
      (lwE.view c_m.early.rows).length = (lwE.view c1.early.rows).length ∧
      c1.incarnation.recv.next.val ≤ c_m.incarnation.recv.next.val ∧
      c_m.incarnation.recv.next.val ≤ c1.incarnation.recv.edge.val ∧
      RunsInv lwE c_m.early c_m.incarnation.recv.next.val
        (min c_m.incarnation.recv.edge.val (c_m.incarnation.recv.next.val + ((lwB.view c_m.recv_buffer.storage).length - c_m.recv_buffer.len.val))) ∧
      (c_m.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = (c1.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      SackColdSync c_m ∧
      (c1.incarnation.ack_owed = true → c_m.incarnation.ack_owed = true) := by
  let hi1 := min c1.incarnation.recv.edge.val
    (c1.incarnation.recv.next.val + ((lwB.view c1.recv_buffer.storage).length - c1.recv_buffer.len.val))
  have hhi_le_edge : hi1 ≤ c1.incarnation.recv.edge.val := Nat.min_le_left _ _
  have hlen_le_us : bytes.length ≤ Usize.max := by
    have := (Slice.len bytes).hBounds; rw [Slice.len_val] at this
    rw [Usize.max_def]; simp only [Usize.numBits] at *; omega
  obtain ⟨i5, hi5, hi5v⟩ := ok_of_spec
    (UScalar.add_spec (x := from_) (y := count) (by rw [usize_max_eq]; omega))
  obtain ⟨sl, hsl, -, hsl_len⟩ := ok_of_spec
    (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
      { start := from_, «end» := i5 } bytes
      (by change from_.val ≤ i5.val; omega)
      (by change i5.val ≤ bytes.length; omega))
  dsimp only at hsl_len
  have hsl_len' : sl.length = count.val := by rw [hsl_len]; omega
  by_cases he0 : c1.early.len = 0#usize
  · simp only [he0, ↓reduceIte, hi5, Slice.index_SliceIndexRangeUsizeSliceInst, hsl, bind_ok]
    obtain ⟨n, r, hwr, hwf_r, hcap_r, hnv, -, hlen_r, -⟩ := ring_write_spec lwB c1.recv_buffer sl hwf1.wf_rx
    have hnv_eq : n.val = count.val := by rw [hnv, hsl_len']; omega
    obtain ⟨i7, hi7, hi7v⟩ := ok_of_spec
      (UScalar.add_spec (x := c1.incarnation.recv.next) (y := UScalar.cast .U64 n)
        (by rw [u64_scalar_max_val, cast_usize_u64]; have := open_hi_u64 hwf1; rw [u64_max_val] at this; omega))
    simp only [hwr, lift, hi7, bind_ok, uncurry_apply_pair]
    have hinv_e : RunsInv lwE c1.early i7.val
        (min c1.incarnation.recv.edge.val (i7.val + ((lwB.view r.storage).length - r.len.val))) := by
      have hclr := runsInv_clear lwE c1.early i7.val
        (min c1.incarnation.recv.edge.val (i7.val + ((lwB.view r.storage).length - r.len.val)))
      have heq_e : ({ c1.early with len := 0#usize } : assemble.Runs E) = c1.early := by rw [← he0]
      rwa [heq_e] at hclr
    exact ⟨_, n, rfl, rfl, hwf_r, hcap_r, rfl, by rw [hi7v, cast_usize_u64]; omega,
      by rw [hi7v, cast_usize_u64]; have := hwf1.recv_nxt_edge; omega,
      hinv_e, rfl, hwf1.sack_sync, fun h => h⟩
  · obtain ⟨fr, hfr, hfrv⟩ := TcpLayerArrive.fin_room_spec bR bM eR eM c1
    have hfr_ge : count.val ≤ fr.val := by
      have := TcpLayerArrive.usize_lt count
      rw [hfrv]; unfold TcpLayerArrive.KeptFin at hnk; split <;> omega
    obtain ⟨m, hm⟩ : ∃ m, seq.min64 (UScalar.cast .U64 count) fr = ok m := by
      unfold seq.min64; split <;> exact ⟨_, rfl⟩
    have hmv := TcpLayerArrive.min64_val _ _ _ hm
    have hmc : UScalar.cast .Usize m = count := by
      apply UScalar.eq_of_val_eq
      rw [UScalar.cast_val_eq, hmv, cast_usize_u64, Nat.min_eq_left hfr_ge]
      exact Nat.mod_eq_of_lt (by simpa using count.hBounds)
    simp only [he0, ↓reduceIte, lift, bind_ok, hfr, hm, hmc, hi5, Slice.index_SliceIndexRangeUsizeSliceInst, hsl]
    obtain ⟨s2, hs2, hs2eq, hwf_s2, hcap_s2, -, hlen_s2, -⟩ :=
      arrive_write_uncovered_spec lwB lwE c1 c1.incarnation.recv.next sl c1.incarnation.recv.next.val hi1
        hwf1.wf_rx hwf1.early_inv (Nat.le_refl _) (by omega_c)
        (by have := open_hi_u64 hwf1; omega_c)
    have hs2_nxt : s2.incarnation.recv.next = c1.incarnation.recv.next := by rw [hs2eq]
    have hs2_edge : s2.incarnation.recv.edge = c1.incarnation.recv.edge := by rw [hs2eq]
    have hs2_early : s2.early = c1.early := by rw [hs2eq]
    have hs2_cm : s2.incarnation.cold_mask = c1.incarnation.cold_mask := by rw [hs2eq]
    have hs2_sack : s2.sacked = c1.sacked := by rw [hs2eq]
    obtain ⟨r, hr, hr_st, -, hr_wf, hr_len⟩ := ring_extend_spec lwB s2.recv_buffer count hwf_s2
    obtain ⟨i7, hi7, hi7v⟩ := ok_of_spec
      (UScalar.add_spec (x := s2.incarnation.recv.next) (y := UScalar.cast .U64 count)
        (by rw [u64_scalar_max_val, cast_usize_u64, hs2_nxt]; have := open_hi_u64 hwf1; rw [u64_max_val] at this; omega))
    have hi7v' : i7.val = c1.incarnation.recv.next.val + count.val := by rw [hi7v, cast_usize_u64, hs2_nxt]
    have hcap_r : (lwB.view r.storage).length = (lwB.view c1.recv_buffer.storage).length := by
      rw [hr_st, hcap_s2]
    have hlen_r' : r.len.val = c1.recv_buffer.len.val + count.val := by
      rw [hr_len, hlen_s2]; omega
    have hs2'_hi : i7.val + ((lwB.view r.storage).length - r.len.val) =
        c1.incarnation.recv.next.val + ((lwB.view c1.recv_buffer.storage).length - c1.recv_buffer.len.val) := by
      have := hwf1.wf_rx.2.1; omega
    have hs2'_le_hi : i7.val ≤ hi1 := by
      dsimp only [hi1]; have := hwf1.recv_nxt_edge; omega
    have hhi_rm' : hi1 - i7.val ≤ (lwB.view r.storage).length - r.len.val := by omega
    let s2' : conn.Conn B E := { s2 with incarnation.recv := { s2.incarnation.recv with next := i7}, recv_buffer := r }
    obtain ⟨s3, hs3, hs3eq, hwf_s3, hst_s3, hinv_s3, hcapE_s3, hge_s3, hle_s3, hlen_s3, hdef_s3, hsync_s3⟩ :=
      arrive_join_early_held_tight_spec lwB lwE s2' c1.incarnation.recv.next.val hi1
        hr_wf (by show RunsInv lwE s2.early _ _; rw [hs2_early]; exact hwf1.early_inv)
        hs2'_le_hi hhi_rm'
        (by
          intro hk; apply hnk
          unfold TcpLayerArrive.KeptFin at hk ⊢
          have he : s2'.incarnation.recv.edge = c1.incarnation.recv.edge := hs2_edge
          have hf : s2'.incarnation.recv_cold.early_fin = c1.incarnation.recv_cold.early_fin := by
            show s2.incarnation.recv_cold.early_fin = _; rw [hs2eq]
          have hn : s2'.incarnation.recv.next.val = c1.incarnation.recv.next.val + count.val := hi7v'
          rw [he, hf, hn] at hk; omega)
    rw [hs2, bind_ok, hr, bind_ok, hi7, bind_ok, arrive_has_spec, bind_ok]
    simp only [hno_fin, bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    rw [hs3, bind_ok]
    have hs3_cap : (lwB.view s3.recv_buffer.storage).length = (lwB.view c1.recv_buffer.storage).length := by
      rw [hst_s3, hcap_r]
    have hs3_edge : s3.incarnation.recv.edge = c1.incarnation.recv.edge := by rw [hs3eq]; exact hs2_edge
    have hs3_hi : min s3.incarnation.recv.edge.val (s3.incarnation.recv.next.val + ((lwB.view s3.recv_buffer.storage).length - s3.recv_buffer.len.val)) = hi1 := by
      have hs3_len_le : s3.recv_buffer.len.val ≤ (lwB.view s3.recv_buffer.storage).length := hwf_s3.2.1
      have hr_le : r.len.val ≤ (lwB.view r.storage).length := hr_wf.2.1
      have hge' : i7.val ≤ s3.incarnation.recv.next.val := hge_s3
      have hlen' : s3.recv_buffer.len.val = r.len.val + (s3.incarnation.recv.next.val - i7.val) := hlen_s3
      rw [hs3_cap] at hs3_len_le ⊢
      rw [hs3_edge]
      have h2 : s3.incarnation.recv.next.val + ((lwB.view c1.recv_buffer.storage).length - s3.recv_buffer.len.val) =
          i7.val + ((lwB.view r.storage).length - r.len.val) := by omega
      rw [h2, hs2'_hi]
    refine ⟨s3, count, rfl, ?_, hwf_s3, hs3_cap, by rw [hcapE_s3]; show (lwE.view s2.early.rows).length = _; rw [hs2_early],
      by have : i7.val ≤ s3.incarnation.recv.next.val := hge_s3; omega,
      Nat.le_trans hle_s3 hhi_le_edge, by rw [hs3_hi]; exact hinv_s3,
      by rw [hdef_s3]; show (s2.incarnation.cold_mask.val &&& _) = _; rw [hs2_cm],
      hsync_s3 (by intro hz; show s2.sacked.len = 0#usize; rw [hs2_sack]; exact hwf1.sack_sync (by rw [← hs2_cm]; exact hz)),
      fun _ => by rw [hs3eq]⟩
    rw [hs3eq]; dsimp only [s2']; rw [hs2eq]

theorem arrive_text_nofin_open_spec {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful bR bM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (seg : arrive.Seg) (bytes : Slice U8)
    (hwf : OpenRowWf lwB lwE c)
    (hno_fin : (seg.flags &&& arrive.FIN) = 0#u8)
    (hseg : seg.at.val + seg.text.val ≤ bytes.length)
    (hnk : ¬ TcpLayerArrive.KeptFin c) :
    ∃ c', arrive.Conn.arrive_text bR bM eR eM c seg bytes = ok c' ∧
      OpenArrivePost lwB lwE c c' ∧
      c'.now = c.now := by
  unfold arrive.Conn.arrive_text
  have hlim : seq.LIMIT.val = 4611686018427387904 := by unfold seq.LIMIT; decide
  have hnext_lt : c.incarnation.recv.next.val < 2 ^ 62 := by have := hwf.recv_nxt_lim; omega
  obtain ⟨pos, hpos, hposv⟩ := ok_of_spec (lift_seq_spec c.incarnation.recv.next seg.seq hnext_lt)
  have hskip_bound : c.incarnation.recv.next.val - pos.val ≤ Usize.max := by
    have h231 : 2 ^ 31 ≤ Usize.max := by have := usize_max_ge; omega
    unfold TcpLayerAcceptable.lifted TcpLayerAcceptable.dist at hposv
    split at hposv <;> omega
  have hpos_lt : pos.val < 2 ^ 63 := by
    unfold TcpLayerAcceptable.lifted TcpLayerAcceptable.dist at hposv
    split at hposv <;> omega
  set syn_inc : U64 := core.convert.num.FromU64Bool.from ((seg.flags &&& arrive.SYN) != 0#u8)
  have hsyn_le : syn_inc.val ≤ 1 := by
    dsimp only [syn_inc]; cases ((seg.flags &&& arrive.SYN) != 0#u8) <;> decide
  obtain ⟨text_pos, htext_pos, htext_posv⟩ := ok_of_spec
    (UScalar.add_spec (x := pos) (y := syn_inc) (by rw [u64_scalar_max_val]; omega))
  have hskip_bound' : c.incarnation.recv.next.val - text_pos.val ≤ Usize.max := by omega
  have hbody : ∀ (s : conn.State) (takes : Bool), s = c.incarnation.state →
      ∃ c' : conn.Conn B E,
        (do
          let position ← seq.lift_seq c.incarnation.recv.next seg.seq
          let b_syn ← arrive.has seg.flags arrive.SYN
          let i_syn ← lift (core.convert.num.FromU64Bool.from b_syn)
          let text_pos_ ← position + i_syn
          let b ← arrive.has seg.flags arrive.URG
          let self1 ←
            if (b && takes) && (¬ c.incarnation.recv.fin) then
              arrive.Conn.note_urgent bR bM eR eM { c with incarnation.state := s } seg c.incarnation.recv.next
            else ok { c with incarnation.state := s }
          let (self2, whole) ←
            if takes && (seg.text > 0#usize) then do
              let i1 ← conn.Conn.receive_window bR bM eR eM self1
              if i1 > 0#u64 then do
                let (whole1, self3) ← arrive.Conn.take_text bR bM eR eM self1 seg bytes text_pos_
                ok (self3, whole1)
              else ok (self1, false)
            else if takes then do
              let (b1, b2) ←
                if text_pos_ = self1.incarnation.recv.next then ok (self1.incarnation.ack_owed, true)
                else do
                  let b3 ← arrive.has seg.flags arrive.FIN
                  let b4 ← if b3 && (text_pos_ > self1.incarnation.recv.next) then ok true else ok self1.incarnation.ack_owed
                  ok (b4, false)
              ok ({ self1 with incarnation.ack_owed := b1 }, b2)
            else ok (self1, true)
          let b1 ← arrive.has seg.flags arrive.FIN
          let self3 ←
            if b1 && whole then
              if self2.incarnation.recv.fin || (self2.incarnation.recv.next < self2.incarnation.recv.edge) then
                arrive.Conn.arrive_fin bR bM eR eM self2
              else ok { self2 with incarnation.ack_owed := true }
            else if b1 && takes then do
              let i1 ← lift (UScalar.cast .U64 seg.text)
              let i2 ← text_pos_ + i1
              arrive.Conn.hold_fin bR bM eR eM self2 i2
            else ok self2
          if self3.incarnation.recv.next >= seq.LIMIT then arrive.Conn.reset bR bM eR eM self3
          else ok self3) = ok c' ∧
        OpenArrivePost lwB lwE c c' ∧
        c'.now = c.now := by
    intro s takes hs
    have heta : ({ c with incarnation.state := s } : conn.Conn B E) = c := by rw [hs]
    rw [heta, hpos, bind_ok, arrive_has_spec, bind_ok, lift, bind_ok, htext_pos, bind_ok, arrive_has_spec, bind_ok]
    have hurg : ∃ c1,
        (if (((seg.flags &&& arrive.URG) != 0#u8) && takes) && decide (¬ c.incarnation.recv.fin = true) then
           arrive.Conn.note_urgent bR bM eR eM c seg c.incarnation.recv.next
         else ok c) = ok c1 ∧
        c1 = { c with incarnation.recv := { c.incarnation.recv with urgent := c1.incarnation.recv.urgent },
                      reports := c1.reports, incarnation.recv_cold := c1.incarnation.recv_cold, incarnation.cold_mask := c1.incarnation.cold_mask } ∧
        (c1.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = (c.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
        SackColdSync c1 ∧
        (c.reports.pending = true → c1.reports.pending = true) ∧
        c1.incarnation.recv_cold.early_fin = c.incarnation.recv_cold.early_fin := by
      by_cases hu : ((((seg.flags &&& arrive.URG) != 0#u8) && takes) && decide (¬ c.incarnation.recv.fin = true)) = true
      · simp only [hu, ↓reduceIte]
        obtain ⟨c1, hc1, hc1eq, hdef1, hsync1, hrep1, hfin1⟩ :=
          arrive_note_urgent_sync_spec bR bM eR eM c seg c.incarnation.recv.next
            (by have := hwf.wf_rx.1; have := hwf.wf_rx.2.1; omega) hnext_lt
        exact ⟨c1, hc1, hc1eq, hdef1, hsync1 hwf.sack_sync, hrep1, hfin1⟩
      · simp only [hu, Bool.false_eq_true, ↓reduceIte]
        exact ⟨c, rfl, rfl, rfl, hwf.sack_sync, fun h => h, rfl⟩
    obtain ⟨c1, hc1, hc1eq, hdef1, hsync1, hrep1, hfin1⟩ := hurg
    rw [hc1, bind_ok]
    have hwf1 : OpenRowWf lwB lwE c1 :=
      { hwf with
        open_state := by rw [hc1eq]; exact hwf.open_state
        wf_tx := by rw [hc1eq]; exact hwf.wf_tx
        wf_rx := by rw [hc1eq]; exact hwf.wf_rx
        sack_inv := by unfold SackBoardInv; rw [hc1eq]; exact hwf.sack_inv
        sack_sync := hsync1
        early_inv := by rw [hc1eq]; exact hwf.early_inv
        send_cycle := by rw [hc1eq]; exact hwf.send_cycle
        send_iss_una := by rw [hc1eq]; exact hwf.send_iss_una
        send_una_nxt := by rw [hc1eq]; exact hwf.send_una_nxt
        send_nxt_max := by rw [hc1eq]; exact hwf.send_nxt_max
        send_max_lim := by rw [hc1eq]; exact hwf.send_max_lim
        send_span := by rw [hc1eq]; exact hwf.send_span
        send_win := by rw [hc1eq]; exact hwf.send_win
        send_max_win := by rw [hc1eq]; exact hwf.send_max_win
        send_shift := by rw [hc1eq]; exact hwf.send_shift
        recv_shift := by rw [hc1eq]; exact hwf.recv_shift
        recv_cycle := by rw [hc1eq]; exact hwf.recv_cycle
        recv_irs_nxt := by rw [hc1eq]; exact hwf.recv_irs_nxt
        recv_nxt_edge := by rw [hc1eq]; exact hwf.recv_nxt_edge
        recv_win := by rw [hc1eq]; exact hwf.recv_win
        recv_nxt_lim := by rw [hc1eq]; exact hwf.recv_nxt_lim
        rtt_cfg := by rw [hc1eq]; exact hwf.rtt_cfg
        rtt_b := by rw [hc1eq]; exact hwf.rtt_b
        cong_wf := by rw [hc1eq]; exact hwf.cong_wf
        tx_cache := by rw [hc1eq]; exact hwf.tx_cache }
    set hi1 := min c1.incarnation.recv.edge.val
      (c1.incarnation.recv.next.val + ((lwB.view c1.recv_buffer.storage).length - c1.recv_buffer.len.val))
    have hhi_le_edge : hi1 ≤ c1.incarnation.recv.edge.val := Nat.min_le_left _ _
    have hhi_le_rm : hi1 ≤ c1.incarnation.recv.next.val + ((lwB.view c1.recv_buffer.storage).length - c1.recv_buffer.len.val) :=
      Nat.min_le_right _ _
    have hhi_u64' : hi1 ≤ U64.max := Nat.le_trans hhi_le_rm (open_hi_u64 hwf1)
    have htxt_step : ∃ c2 whole,
        (if takes && (seg.text > 0#usize) then do
           let i1 ← conn.Conn.receive_window bR bM eR eM c1
           if i1 > 0#u64 then do
             let (whole1, self3) ← arrive.Conn.take_text bR bM eR eM c1 seg bytes text_pos
             ok (self3, whole1)
           else ok (c1, false)
         else if takes then do
           let (b1, b2) ←
             if text_pos = c1.incarnation.recv.next then ok (c1.incarnation.ack_owed, true)
             else do
               let b3 ← arrive.has seg.flags arrive.FIN
               let b4 ← if b3 && (text_pos > c1.incarnation.recv.next) then ok true else ok c1.incarnation.ack_owed
               ok (b4, false)
           ok ({ c1 with incarnation.ack_owed := b1 }, b2)
         else ok (c1, true)) = ok (c2, whole) ∧
        c2 = { c1 with
          incarnation.ack_owed := c2.incarnation.ack_owed, changed := c2.changed, incarnation.cold_mask := c2.incarnation.cold_mask,
          incarnation.timers := c2.incarnation.timers, incarnation.recv_cold := c2.incarnation.recv_cold,
          incarnation.recv := { c1.incarnation.recv with next := c2.incarnation.recv.next, unacknowledged := c2.incarnation.recv.unacknowledged }, recv_buffer := c2.recv_buffer, early := c2.early } ∧
        RingWf lwB c2.recv_buffer ∧
        (lwB.view c2.recv_buffer.storage).length = (lwB.view c1.recv_buffer.storage).length ∧
        (lwE.view c2.early.rows).length = (lwE.view c1.early.rows).length ∧
        c1.incarnation.recv.next.val ≤ c2.incarnation.recv.next.val ∧
        c2.incarnation.recv.next.val ≤ c1.incarnation.recv.edge.val ∧
        RunsInv lwE c2.early c2.incarnation.recv.next.val
          (min c2.incarnation.recv.edge.val (c2.incarnation.recv.next.val + ((lwB.view c2.recv_buffer.storage).length - c2.recv_buffer.len.val))) ∧
        (c2.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = (c1.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
        SackColdSync c2 ∧
        (c1.incarnation.ack_owed = true → c2.incarnation.ack_owed = true) ∧
        (c2.incarnation.timers.wake.val =
          min c2.incarnation.timers.retransmit.val
            (min c2.incarnation.timers.ack.val (min c2.incarnation.timers.time_wait.val (min c2.incarnation.timers.persist.val c2.incarnation.timers.idle.val))) ∨
         c2.incarnation.timers = c1.incarnation.timers) := by
      by_cases ht : (takes && (seg.text > 0#usize)) = true
      · simp only [ht, ↓reduceIte]
        obtain ⟨rw0, hrw0, -⟩ := receive_window_spec bR bM eR eM c1
        rw [hrw0, bind_ok]
        by_cases hrw_pos : rw0 > 0#u64
        · simp only [hrw_pos, ↓reduceIte]
          unfold arrive.Conn.take_text
          by_cases hgt : text_pos > c1.incarnation.recv.next
          · have hgtv : c1.incarnation.recv.next.val < text_pos.val := hgt
            simp only [hgt, ↓reduceIte]
            obtain ⟨c2, hc2, hc2eq, hwf2, hcap2, hlen2, hinv2, hcapE2, hdef2, hsync2⟩ :=
              arrive_hold_early_min_sync_spec lwB lwE c1 seg.at seg.text bytes text_pos c1.incarnation.recv.next.val hi1
                hwf1.wf_rx hwf1.early_inv hsync1 (Nat.le_of_lt hgtv) (Nat.le_of_lt hgtv)
                hseg (Nat.le_refl _) hhi_u64'
            simp only [hc2, bind_ok]
            have hhi2 : min c2.incarnation.recv.edge.val (c2.incarnation.recv.next.val + ((lwB.view c2.recv_buffer.storage).length - c2.recv_buffer.len.val)) = hi1 := by
              rw [hc2eq]; dsimp only; rw [hcap2, hlen2]
            refine ⟨c2, false, rfl, ?_, hwf2, hcap2, hcapE2, by rw [hc2eq], by rw [hc2eq]; exact hwf1.recv_nxt_edge,
              by rw [hhi2, hc2eq]; exact hinv2, hdef2, hsync2, fun _ => by rw [hc2eq], Or.inr (by rw [hc2eq])⟩
            rw [hc2eq]
          · have hle : text_pos.val ≤ c1.incarnation.recv.next.val := by have : ¬ c1.incarnation.recv.next.val < text_pos.val := hgt; omega
            simp only [hgt, ↓reduceIte]
            obtain ⟨diff, hdiff, hdiffv, -⟩ := ok_of_spec (UScalar.sub_spec (x := c1.incarnation.recv.next) (y := text_pos) hle)
            rw [hdiff, bind_ok, lift, bind_ok]
            set skip := UScalar.cast .Usize diff
            have hskipv : skip.val = c1.incarnation.recv.next.val - text_pos.val := by
              rw [cast_u64_usize diff (by rw [hdiffv, hc1eq]; exact hskip_bound'), hdiffv]
            by_cases hsk : skip >= seg.text
            · simp only [hsk, ↓reduceIte, bind_ok]
              exact ⟨{ c1 with incarnation.ack_owed := true }, decide (skip = seg.text), rfl, rfl,
                hwf1.wf_rx, rfl, rfl, Nat.le_refl _, hwf1.recv_nxt_edge, hwf1.early_inv,
                rfl, hsync1, fun _ => rfl, Or.inr rfl⟩
            · have hsk_lt : skip.val < seg.text.val := by have : ¬ seg.text.val ≤ skip.val := hsk; omega
              simp only [hsk, ↓reduceIte]
              obtain ⟨rwin, hrwin, hrwinv⟩ := receive_window_spec bR bM eR eM c1
              obtain ⟨off, hoff, hoffv, -⟩ := ok_of_spec (UScalar.sub_spec (x := seg.text) (y := skip) (by omega))
              obtain ⟨i2, hi2, hi2v⟩ := min64_spec (UScalar.cast .U64 off) rwin
              obtain ⟨rm, hrm, hrmv⟩ := conn_room_spec eR eM lwB c1 hwf1.wf_rx
              obtain ⟨i4, hi4, hi4v⟩ := min64_spec i2 rm
              have hcnt_le_rm : i4.val ≤ (lwB.view c1.recv_buffer.storage).length - c1.recv_buffer.len.val := by
                rw [hi4v, hrmv]; exact Nat.min_le_right _ _
              have hcnt_le_win : i4.val ≤ c1.incarnation.recv.edge.val - c1.incarnation.recv.next.val := by
                rw [hi4v, hi2v, hrwinv]; exact Nat.le_trans (Nat.min_le_left _ _) (Nat.min_le_right _ _)
              have hcnt_le_off : i4.val ≤ off.val := by
                rw [hi4v, hi2v, cast_usize_u64]; exact Nat.le_trans (Nat.min_le_left _ _) (Nat.min_le_left _ _)
              have hcnt_us : i4.val ≤ Usize.max := by have := hwf1.wf_rx.1; omega
              set count := UScalar.cast .Usize i4
              have hcntv : count.val = i4.val := cast_u64_usize i4 hcnt_us
              have hlen_le_us : bytes.length ≤ Usize.max := by
                have := (Slice.len bytes).hBounds; rw [Slice.len_val] at this
                rw [Usize.max_def]; simp only [Usize.numBits] at *; omega
              obtain ⟨from_, hfrom, hfromv⟩ := ok_of_spec
                (UScalar.add_spec (x := seg.at) (y := skip) (by rw [usize_max_eq]; omega))
              rw [hrwin, bind_ok, hoff, bind_ok, lift, bind_ok, hi2, bind_ok, hrm, bind_ok,
                hi4, bind_ok, lift, bind_ok, hfrom, bind_ok]
              obtain ⟨c_m, taken, hcm, hcmeq, hwf_m, hcap_m, hcapE_m, hge_m, hle_m, hinv_m, hdef_m, hsync_m, hack_m⟩ :=
                take_text_in_order_min_spec lwB lwE c1 seg bytes from_ count off hwf1 hno_fin
                  (by omega) (by omega) (by omega)
                  (fun hk => hnk (by
                    unfold TcpLayerArrive.KeptFin at hk ⊢
                    have hn : c1.incarnation.recv.next = c.incarnation.recv.next := by rw [hc1eq]
                    have he : c1.incarnation.recv.edge = c.incarnation.recv.edge := by rw [hc1eq]
                    rw [hn, he, hfin1] at hk; exact hk))
              dsimp only [count] at hcm
              simp only [hcm, bind_ok, uncurry_apply_pair]
              obtain ⟨c2, hc2, hc2eq, hack2, hrt2, htw2, hper2, hidle2, hwake2, -⟩ :=
                arrive_text_taken_spec bR bM eR eM { c_m with changed := true }
              simp only [hc2, bind_ok, uncurry_apply_pair]
              refine ⟨c2, decide (taken = off), rfl, ?_, by rw [hc2eq]; exact hwf_m, by rw [hc2eq]; exact hcap_m,
                by rw [hc2eq]; exact hcapE_m, by rw [hc2eq]; exact hge_m, by rw [hc2eq]; exact hle_m,
                by rw [hc2eq]; exact hinv_m, by rw [hc2eq]; exact hdef_m,
                fun hz => by rw [hc2eq] at hz ⊢; exact hsync_m hz,
                fun h => hack2 (hack_m h), ?_⟩
              · rw [hc2eq]; dsimp only; rw [hcmeq]
              · rcases hwake2 with hw | hw
                · exact Or.inl hw
                · right; rw [show c2.incarnation.timers = _ from hw, hcmeq]
        · simp only [hrw_pos, ↓reduceIte]
          exact ⟨c1, false, rfl, rfl, hwf1.wf_rx, rfl, rfl, Nat.le_refl _, hwf1.recv_nxt_edge,
            hwf1.early_inv, rfl, hsync1, fun h => h, Or.inr rfl⟩
      · simp only [ht, Bool.false_eq_true, ↓reduceIte]
        by_cases htk : takes = true
        · simp only [htk, ↓reduceIte]
          by_cases hpeq : text_pos = c1.incarnation.recv.next
          · simp only [hpeq, ↓reduceIte, bind_ok, uncurry_apply_pair]
            exact ⟨c1, true, rfl, rfl, hwf1.wf_rx, rfl, rfl, Nat.le_refl _, hwf1.recv_nxt_edge,
              hwf1.early_inv, rfl, hsync1, fun h => h, Or.inr rfl⟩
          · simp only [hpeq, ↓reduceIte, arrive_has_spec, hno_fin, bne_self_eq_false, Bool.false_and,
              Bool.false_eq_true, ↓reduceIte, bind_ok, uncurry_apply_pair]
            exact ⟨c1, false, rfl, rfl, hwf1.wf_rx, rfl, rfl, Nat.le_refl _, hwf1.recv_nxt_edge,
              hwf1.early_inv, rfl, hsync1, fun h => h, Or.inr rfl⟩
        · simp only [htk, Bool.false_eq_true, ↓reduceIte]
          exact ⟨c1, true, rfl, rfl, hwf1.wf_rx, rfl, rfl, Nat.le_refl _, hwf1.recv_nxt_edge,
            hwf1.early_inv, rfl, hsync1, fun h => h, Or.inr rfl⟩
    obtain ⟨c2, whole, hc2, hc2eq, hwf2, hcap2, hcapE2, hge2, hle2, hinv2, hdef2, hsync2, hack2, hwake2⟩ := htxt_step
    rw [hc2, bind_ok, uncurry_apply_pair, arrive_has_spec, bind_ok]
    simp only [hno_fin, bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, bind_ok]
    have hc2_st : c2.incarnation.state = c.incarnation.state := by rw [hc2eq, hc1eq]
    have hc2_tx : c2.send_buffer = c.send_buffer := by rw [hc2eq, hc1eq]
    have hc2_sacked : c2.sacked = c.sacked := by rw [hc2eq, hc1eq]
    have hc2_rtt : c2.incarnation.rtt_config = c.incarnation.rtt_config ∧ c2.incarnation.rtt = c.incarnation.rtt := by rw [hc2eq, hc1eq]; exact ⟨rfl, rfl⟩
    have hc2_gen : c2.generation = c.generation ∧ c2.incarnation.ends = c.incarnation.ends ∧ c2.now = c.now := by
      rw [hc2eq, hc1eq]; exact ⟨rfl, rfl, rfl⟩
    by_cases hlim_c : c2.incarnation.recv.next >= seq.LIMIT
    · simp only [hlim_c, ↓reduceIte]
      obtain ⟨c3, hc3, hst3, -, hsack3, hrep3, hwf_tx3, hwf_rx3, htx3, hrx3, he3, hs3,
        hrtt_c3, hrtt_b3, hgen3, hends3, hnow3⟩ :=
        arrive_reset_sync_full_spec lwB lwE c2 (by rw [hc2_st]; exact open_ne_synr hwf.open_state)
          (by rw [hc2_tx]; exact hwf.wf_tx) hwf2
      exact ⟨c3, hc3, ⟨hwf_tx3, hwf_rx3, by rw [htx3, hc2_tx], by rw [hrx3, hcap2, hc1eq],
        by rw [he3, hcapE2, hc1eq], by rw [hs3, hc2_sacked], fun _ => hsack3,
        by rw [hrtt_c3, hc2_rtt.1]; exact hwf.rtt_cfg, by rw [hrtt_b3, hc2_rtt.2]; exact hwf.rtt_b,
        by rw [hgen3, hc2_gen.1], by rw [hends3, hc2_gen.2.1], fun _ => hrep3, Or.inl hst3⟩,
        by rw [hnow3, hc2_gen.2.2]⟩
    · have hlt_lim : c2.incarnation.recv.next.val < seq.LIMIT.val := by have : ¬ seq.LIMIT.val ≤ c2.incarnation.recv.next.val := hlim_c; omega
      simp only [hlim_c, ↓reduceIte]
      have hopen2 : OpenRowWf lwB lwE c2 :=
        { hwf1 with
          open_state := by rw [hc2eq]; exact hwf1.open_state
          wf_tx := by rw [hc2eq]; exact hwf1.wf_tx
          wf_rx := hwf2
          sack_inv := by unfold SackBoardInv; rw [hc2eq]; exact hwf1.sack_inv
          sack_sync := hsync2
          early_inv := hinv2
          send_cycle := by rw [hc2eq]; exact hwf1.send_cycle
          send_iss_una := by rw [hc2eq]; exact hwf1.send_iss_una
          send_una_nxt := by rw [hc2eq]; exact hwf1.send_una_nxt
          send_nxt_max := by rw [hc2eq]; exact hwf1.send_nxt_max
          send_max_lim := by rw [hc2eq]; exact hwf1.send_max_lim
          send_span := by rw [hc2eq]; exact hwf1.send_span
          send_win := by rw [hc2eq]; exact hwf1.send_win
          send_max_win := by rw [hc2eq]; exact hwf1.send_max_win
          send_shift := by rw [hc2eq]; exact hwf1.send_shift
          recv_shift := by rw [hc2eq]; exact hwf1.recv_shift
          recv_cycle := by rw [hc2eq]; exact hwf1.recv_cycle
          recv_irs_nxt := by rw [hc2eq]; dsimp only; have := hwf1.recv_irs_nxt; omega
          recv_nxt_edge := by rw [hc2eq]; exact hle2
          recv_win := by rw [hc2eq]; dsimp only; have := hwf1.recv_win; omega
          recv_nxt_lim := hlt_lim
          rtt_cfg := by rw [hc2eq]; exact hwf1.rtt_cfg
          rtt_b := by rw [hc2eq]; exact hwf1.rtt_b
          cong_wf := by rw [hc2eq]; exact hwf1.cong_wf
          tx_cache := by rw [hc2eq]; exact hwf1.tx_cache }
      refine ⟨c2, rfl, ⟨by rw [hc2_tx]; exact hwf.wf_tx, hwf2, by rw [hc2_tx], by rw [hcap2, hc1eq],
        by rw [hcapE2, hc1eq], by rw [hc2_sacked], hsync2, hopen2.rtt_cfg, hopen2.rtt_b,
        hc2_gen.1, hc2_gen.2.1, fun h => by rw [hc2eq]; exact hrep1 h,
        Or.inr ⟨hopen2, by rw [hdef2, hdef1], fun h => hack2 (by rw [hc1eq]; exact h), ?_⟩⟩,
        hc2_gen.2.2⟩
      rcases hwake2 with hw | hw
      · exact Or.inl hw
      · exact Or.inr (by rw [hw, hc1eq])
  cases hst : c.incarnation.state with
  | Established | FinWait1 | FinWait2 | CloseWait =>
    rw [bind_ok, uncurry_apply_pair]; exact hbody _ _ hst.symm
  | Closed | Listen | SynSent | SynReceived | Closing | LastAck | TimeWait =>
    exact absurd hwf.open_state (by simp [IsOpenDataState, hst])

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
  have limit : seq.LIMIT.val = 2 ^ 62 := by unfold seq.LIMIT; decide
  obtain ⟨learned, sk, segments, mask, run, inv, size, deferred, sound⟩ :=
    TcpLayerTopCloseArriveAckSpec.ingest_sack_blocks_total_spec bR bM eR eM lwE c
      sack sack_len inspect hinv (by rw [limit]; exact huna_lt)
  exact ⟨learned, _, run, rfl, inv, size, deferred, sound, sackColdSync_of_coldMaskSound sound⟩

/-- `output.Conn.tick` preserving `OpenArrivePost` for `OpenRowWf` rows. -/
theorem output_tick_open_spec {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful bR bM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (now : U64)
    (hwf : OpenRowWf lwB lwE c) :
    ∃ c', output.Conn.tick bR bM eR eM c now = ok c' ∧
      OpenArrivePost lwB lwE c c' ∧
      c'.now.val = max now.val c.now.val := by
  unfold output.Conn.tick
  set now' := if now > c.now then now else c.now
  have hnow' : (if now > c.now then ok now else ok c.now) = ok now' := by
    by_cases h : now > c.now <;> simp only [h, ↓reduceIte, now']
  have hnow'v : now'.val = max now.val c.now.val := by
    dsimp only [now']
    by_cases h : now > c.now
    · have : c.now.val < now.val := h; simp only [h, ↓reduceIte]; omega
    · have : ¬ c.now.val < now.val := h; simp only [h, ↓reduceIte]; omega
  have htw_due : conn.Conn.time_wait_due bR bM eR eM { c with now := now' } now = ok false := by
    unfold conn.Conn.time_wait_due
    have hos := hwf.open_state
    cases hst : c.incarnation.state <;> simp [IsOpenDataState, hst] at hos ⊢
  rw [hnow', bind_ok, htw_due, bind_ok, seq_reached_spec, bind_ok]
  by_cases hw : ((c.incarnation.timers.wake <= now) && (c.incarnation.timers.wake < seq.FAR)) = true
  · simp only [hw, Bool.false_eq_true, ↓reduceIte]
    · obtain ⟨closed, c1, hidle, hcl_t, hcl_f⟩ :=
        alive_idle_due_spec lwB lwE { c with owes := true, now := now' } now hwf.wf_tx hwf.wf_rx
      simp only [hidle, bind_ok, uncurry_apply_pair]
      cases closed with
      | true =>
        simp only [↓reduceIte]
        obtain ⟨hst1, -, -, -, -, -, htx1, hrx1, htxst1, hrxst1, he1, hs1, hslen1, hrtt_c1, hrtt_b1, hrep1, hgen1, hends1, hnow1⟩ :=
          hcl_t rfl
        exact ⟨c1, rfl, ⟨htx1, hrx1, by rw [htxst1], by rw [hrxst1], by rw [he1], by rw [hs1],
          fun _ => hslen1, by rw [hrtt_c1]; exact hwf.rtt_cfg, by rw [hrtt_b1]; exact hwf.rtt_b,
          hgen1, hends1, fun _ => hrep1, Or.inl hst1⟩,
          by rw [hnow1]; exact hnow'v⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, seq_reached_spec, bind_ok]
        obtain ⟨hc1eq, hc1_rt, -, -, -, -⟩ := hcl_f rfl
        have hwf1 : OpenRowWf lwB lwE c1 :=
          { hwf with
            open_state := by rw [hc1eq]; exact hwf.open_state
            wf_tx := by rw [hc1eq]; exact hwf.wf_tx
            wf_rx := by rw [hc1eq]; exact hwf.wf_rx
            sack_inv := by unfold SackBoardInv; rw [hc1eq]; exact hwf.sack_inv
            sack_sync := by intro hz; rw [hc1eq] at hz ⊢; exact hwf.sack_sync hz
            early_inv := by rw [hc1eq]; exact hwf.early_inv
            send_cycle := by rw [hc1eq]; exact hwf.send_cycle
            send_iss_una := by rw [hc1eq]; exact hwf.send_iss_una
            send_una_nxt := by rw [hc1eq]; exact hwf.send_una_nxt
            send_nxt_max := by rw [hc1eq]; exact hwf.send_nxt_max
            send_max_lim := by rw [hc1eq]; exact hwf.send_max_lim
            send_span := by rw [hc1eq]; exact hwf.send_span
            send_win := by rw [hc1eq]; exact hwf.send_win
            send_max_win := by rw [hc1eq]; exact hwf.send_max_win
            send_shift := by rw [hc1eq]; exact hwf.send_shift
            recv_shift := by rw [hc1eq]; exact hwf.recv_shift
            recv_cycle := by rw [hc1eq]; exact hwf.recv_cycle
            recv_irs_nxt := by rw [hc1eq]; exact hwf.recv_irs_nxt
            recv_nxt_edge := by rw [hc1eq]; exact hwf.recv_nxt_edge
            recv_win := by rw [hc1eq]; exact hwf.recv_win
            recv_nxt_lim := by rw [hc1eq]; exact hwf.recv_nxt_lim
            rtt_cfg := by rw [hc1eq]; exact hwf.rtt_cfg
            rtt_b := by rw [hc1eq]; exact hwf.rtt_b
            cong_wf := by rw [hc1eq]; exact hwf.cong_wf
            tx_cache := by rw [hc1eq]; exact hwf.tx_cache }
        have hstep_ret : ∃ c2,
            (if ((c1.incarnation.timers.retransmit <= now) && (c1.incarnation.timers.retransmit < seq.FAR)) = true then
              if (c1.incarnation.send.max = c1.incarnation.send.una) && c1.incarnation.ecn.timer_hold then
                conn.Conn.refresh_cold_mask bR bM eR eM
                  { c1 with incarnation.timers := { c1.incarnation.timers with retransmit := seq.FAR },
                            incarnation.ecn := { c1.incarnation.ecn with timer_hold := false } }
              else
                output.Conn.retransmit_timeout bR bM eR eM c1 now
             else ok c1) = ok c2 ∧
            RingWf lwB c2.send_buffer ∧ RingWf lwB c2.recv_buffer ∧
            (lwB.view c2.send_buffer.storage).length = (lwB.view c.send_buffer.storage).length ∧
            (lwB.view c2.recv_buffer.storage).length = (lwB.view c.recv_buffer.storage).length ∧
            (lwE.view c2.early.rows).length = (lwE.view c.early.rows).length ∧
            (lwE.view c2.sacked.rows).length = (lwE.view c.sacked.rows).length ∧
            SackColdSync c2 ∧
            (RttProofs.config c2.incarnation.rtt_config).Valid ∧ (RttProofs.tcp c2.incarnation.rtt).Bounded ∧
            c2.generation = c.generation ∧ c2.incarnation.ends = c.incarnation.ends ∧
            (c.reports.pending = true → c2.reports.pending = true) ∧
            (c2.incarnation.state = .Closed ∨
              (OpenRowWf lwB lwE c2 ∧
               (c2.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = (c.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
               (c.incarnation.ack_owed = true → c2.incarnation.ack_owed = true))) ∧
            c2.now.val = max now.val c.now.val := by
          by_cases hr : ((c1.incarnation.timers.retransmit <= now) && (c1.incarnation.timers.retransmit < seq.FAR)) = true
          · simp only [hr, ↓reduceIte]
            by_cases hhold : ((c1.incarnation.send.max = c1.incarnation.send.una) && c1.incarnation.ecn.timer_hold) = true
            swap
            · simp only [hhold, Bool.false_eq_true, ↓reduceIte]
              obtain ⟨c2, hc2, htx2, hrx2, htxst, hrxst, hest, hsst, hsack_fl, hsack_any, hrttc2, hrttb2,
                hgen2, hends2, hnow2, hdisj⟩ :=
                TcpLayerTopDataTick.output_retransmit_timeout_guarded_spec lwB lwE c1 now
                  (open_ne_synr hwf1.open_state)
                  hwf1.wf_tx hwf1.wf_rx hwf1.cong_wf.1 hwf1.rtt_cfg hwf1.rtt_b
              have hsack0 : c2.sacked.len = 0#usize := by
                by_cases hfl : c1.incarnation.send.max = c1.incarnation.send.una
                · rcases hsack_any with h0 | hsame
                  · exact h0
                  · have hinv := hwf1.sack_inv
                    unfold SackBoardInv at hinv
                    rw [hfl] at hinv
                    have hs := TcpLayerSackInv.runsInv_to_sliceRunsOk hinv
                    rw [hsame]
                    apply UScalar.eq_of_val_eq
                    show c1.sacked.len.val = 0
                    by_contra hne
                    obtain ⟨hb1, hb2, hb3⟩ := hs.bounds 0 (Nat.pos_of_ne_zero hne)
                    omega
                · exact hsack_fl hfl
              refine ⟨c2, hc2, htx2, hrx2, by rw [htxst, hc1eq], by rw [hrxst, hc1eq],
                by rw [hest, hc1eq], by rw [hsst, hc1eq], fun _ => hsack0, hrttc2, hrttb2,
                by rw [hgen2, hc1eq], by rw [hends2, hc1eq], ?_, ?_,
                by rw [hnow2, hc1eq]; exact hnow'v⟩
              · rcases hdisj with ⟨-, hrep_cl⟩ | ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hrep2, -⟩
                · intro _; exact hrep_cl.1
                · intro h; exact hrep2 (by rw [hc1eq]; exact h)
              · rcases hdisj with ⟨hcl, -⟩ | ⟨hst2, hiss2, huna2, hmax2, hwin2, hmaxw2, hsb2, hfin2, hrecv2,
                  hrb2, hel2, hag2, -, hack2, -, -, -, -, -, -, -, htxb2, htxm2, hdef2, -, hm2, hrec2, -, -, -, -, -, hnxt2⟩
                · exact Or.inl hcl
                · have hwf2 : OpenRowWf lwB lwE c2 :=
                    { open_state := by rw [hst2]; exact hwf1.open_state
                      wf_tx := htx2
                      wf_rx := hrx2
                      sack_inv := sackBoardInv_of_empty lwE c2 hsack0
                      sack_sync := fun _ => hsack0
                      early_inv := by rw [hrecv2, hrb2, hel2]; exact hwf1.early_inv
                      send_cycle := by rw [hiss2]; exact hwf1.send_cycle
                      send_iss_una := by rw [hiss2, huna2]; exact hwf1.send_iss_una
                      send_una_nxt := by
                        by_cases hfl : c1.incarnation.send.max = c1.incarnation.send.una
                        · rw [huna2, hnxt2.2 hfl]; exact hwf1.send_una_nxt
                        · rw [huna2, hnxt2.1 hfl]
                      send_nxt_max := by
                        by_cases hfl : c1.incarnation.send.max = c1.incarnation.send.una
                        · rw [hmax2, hnxt2.2 hfl]; exact hwf1.send_nxt_max
                        · rw [hmax2, hnxt2.1 hfl]; have := hwf1.send_una_nxt; have := hwf1.send_nxt_max; omega
                      send_max_lim := by rw [hmax2]; exact hwf1.send_max_lim
                      send_span := by rw [hmax2, huna2]; exact hwf1.send_span
                      send_win := by rw [hwin2]; exact hwf1.send_win
                      send_max_win := by rw [hmaxw2]; exact hwf1.send_max_win
                      send_shift := by rw [hag2]; exact hwf1.send_shift
                      recv_shift := by rw [hag2]; exact hwf1.recv_shift
                      recv_cycle := by rw [hrecv2]; exact hwf1.recv_cycle
                      recv_irs_nxt := by rw [hrecv2]; exact hwf1.recv_irs_nxt
                      recv_nxt_edge := by rw [hrecv2]; exact hwf1.recv_nxt_edge
                      recv_win := by rw [hrecv2]; exact hwf1.recv_win
                      recv_nxt_lim := by rw [hrecv2]; exact hwf1.recv_nxt_lim
                      rtt_cfg := hrttc2
                      rtt_b := hrttb2
                      cong_wf := ⟨by rw [hm2]; exact hwf1.cong_wf.1,
                        hrec2.elim (fun h => by rw [h]; exact hwf1.cong_wf.2.1)
                          (fun h => by
                            rw [h.2]; have := hwf1.send_cycle; have := hwf1.send_iss_una
                            have := hwf1.send_una_nxt; have := hwf1.send_nxt_max
                            have : c1.incarnation.send.max.val ≠ c1.incarnation.send.una.val :=
                              fun e => h.1 (UScalar.eq_of_val_eq e)
                            omega),
                        hrec2.elim (fun h => by rw [h]; exact hwf1.cong_wf.2.2)
                          (fun h => by rw [h.2]; have := hwf1.send_max_lim; omega)⟩
                      tx_cache := by
                        have h := hwf1.tx_cache
                        unfold TxChecksumAndMtuOk at h ⊢
                        simp only [conn.Conn.ends, conn.Conn.tx_base_sum, conn.Conn.tx_max_len] at h ⊢
                        rw [hends2, htxb2, htxm2]; exact h }
                  exact Or.inr ⟨hwf2, by rw [hdef2, hc1eq], fun h => by rw [hack2, hc1eq]; exact h⟩
            · simp only [hhold, ↓reduceIte]
              obtain ⟨c2, hc2, hc2eq, hdef2, hsync2⟩ := refresh_cold_mask_sack_sync_spec bR bM eR eM
                { c1 with incarnation.timers := { c1.incarnation.timers with retransmit := seq.FAR },
                          incarnation.ecn := { c1.incarnation.ecn with timer_hold := false } }
              have hwf2 : OpenRowWf lwB lwE c2 :=
                { hwf1 with
                  open_state := by rw [hc2eq]; exact hwf1.open_state
                  wf_tx := by rw [hc2eq]; exact hwf1.wf_tx
                  wf_rx := by rw [hc2eq]; exact hwf1.wf_rx
                  sack_inv := by unfold SackBoardInv; rw [hc2eq]; exact hwf1.sack_inv
                  sack_sync := hsync2
                  early_inv := by rw [hc2eq]; exact hwf1.early_inv
                  send_cycle := by rw [hc2eq]; exact hwf1.send_cycle
                  send_iss_una := by rw [hc2eq]; exact hwf1.send_iss_una
                  send_una_nxt := by rw [hc2eq]; exact hwf1.send_una_nxt
                  send_nxt_max := by rw [hc2eq]; exact hwf1.send_nxt_max
                  send_max_lim := by rw [hc2eq]; exact hwf1.send_max_lim
                  send_span := by rw [hc2eq]; exact hwf1.send_span
                  send_win := by rw [hc2eq]; exact hwf1.send_win
                  send_max_win := by rw [hc2eq]; exact hwf1.send_max_win
                  send_shift := by rw [hc2eq]; exact hwf1.send_shift
                  recv_shift := by rw [hc2eq]; exact hwf1.recv_shift
                  recv_cycle := by rw [hc2eq]; exact hwf1.recv_cycle
                  recv_irs_nxt := by rw [hc2eq]; exact hwf1.recv_irs_nxt
                  recv_nxt_edge := by rw [hc2eq]; exact hwf1.recv_nxt_edge
                  recv_win := by rw [hc2eq]; exact hwf1.recv_win
                  recv_nxt_lim := by rw [hc2eq]; exact hwf1.recv_nxt_lim
                  rtt_cfg := by rw [hc2eq]; exact hwf1.rtt_cfg
                  rtt_b := by rw [hc2eq]; exact hwf1.rtt_b
                  cong_wf := by rw [hc2eq]; exact hwf1.cong_wf
                  tx_cache := by rw [hc2eq]; exact hwf1.tx_cache }
              exact ⟨c2, hc2, hwf2.wf_tx, hwf2.wf_rx, by rw [hc2eq, hc1eq], by rw [hc2eq, hc1eq],
                by rw [hc2eq, hc1eq], by rw [hc2eq, hc1eq], hsync2, hwf2.rtt_cfg, hwf2.rtt_b,
                by rw [hc2eq, hc1eq], by rw [hc2eq, hc1eq], fun h => by rw [hc2eq, hc1eq]; exact h,
                Or.inr ⟨hwf2, by rw [hdef2]; dsimp only; rw [hc1eq], fun h => by rw [hc2eq, hc1eq]; exact h⟩,
                by rw [hc2eq, hc1eq]; exact hnow'v⟩
          · simp only [hr, Bool.false_eq_true, ↓reduceIte]
            exact ⟨c1, rfl, hwf1.wf_tx, hwf1.wf_rx, by rw [hc1eq], by rw [hc1eq], by rw [hc1eq],
              by rw [hc1eq], hwf1.sack_sync, hwf1.rtt_cfg, hwf1.rtt_b, by rw [hc1eq], by rw [hc1eq],
              fun h => by rw [hc1eq]; exact h,
              Or.inr ⟨hwf1, by rw [hc1eq], fun h => by rw [hc1eq]; exact h⟩,
              by rw [hc1eq]; exact hnow'v⟩
        obtain ⟨c2, hc2, htx2, hrx2, htxc, hrxc, hec, hsc, hsync2, hrttc2, hrttb2,
          hgen2, hends2, hrep2, hdisj2, hnow2⟩ := hstep_ret
        rw [hc2, bind_ok]
        set ack_due := (c2.incarnation.timers.ack <= now) && (c2.incarnation.timers.ack < seq.FAR)
        set b5 := if ack_due = true then true else c2.incarnation.ack_owed
        set i1 := if ack_due = true then seq.FAR else c2.incarnation.timers.ack
        have hack_step : (if ack_due = true then ok (true, seq.FAR) else ok (c2.incarnation.ack_owed, c2.incarnation.timers.ack)) = ok (b5, i1) := by
          by_cases ha : ack_due = true <;> simp only [ha, Bool.false_eq_true, ↓reduceIte, b5, i1]
        obtain ⟨uns2, huns2, -⟩ := conn_unsent_spec bR bM eR eM { c2 with incarnation.ack_owed := b5, incarnation.timers := { c2.incarnation.timers with ack := i1 } }
        simp only [hack_step, bind_ok, uncurry_apply_pair]
        rw [huns2, bind_ok]
        have hfin_st : ∀ (s : conn.State) (b6 : Bool), s = c2.incarnation.state →
            ∃ c', (do
              let i3 ←
                if ((c2.incarnation.timers.persist <= now) && (c2.incarnation.timers.persist < seq.FAR)) &&
                    (((uns2 = 0#u64) || (c2.incarnation.send.next != c2.incarnation.send.una)) || b6)
                then ok seq.FAR else ok c2.incarnation.timers.persist
              let t ← conn.Timers.settle { c2.incarnation.timers with persist := i3, ack := i1 }
              ok { c2 with incarnation.state := s, incarnation.ack_owed := b5, incarnation.timers := t }) = ok c' ∧
            OpenArrivePost lwB lwE c c' ∧ c'.now.val = max now.val c.now.val := by
          intro s b6 hs; subst hs
          set pers_due := ((c2.incarnation.timers.persist <= now) && (c2.incarnation.timers.persist < seq.FAR)) &&
            (((uns2 = 0#u64) || (c2.incarnation.send.next != c2.incarnation.send.una)) || b6)
          set i3 := if pers_due = true then seq.FAR else c2.incarnation.timers.persist
          have hpers_step : (if pers_due = true then ok seq.FAR else ok c2.incarnation.timers.persist) = ok i3 := by
            by_cases hp : pers_due = true <;> simp only [hp, Bool.false_eq_true, ↓reduceIte, i3]
          obtain ⟨t', ht', ht'eq, hwake'⟩ := timers_settle_spec { c2.incarnation.timers with persist := i3, ack := i1 }
          rw [hpers_step, bind_ok, ht', bind_ok]
          refine ⟨{ c2 with incarnation.ack_owed := b5, incarnation.timers := t' }, rfl,
            ⟨htx2, hrx2, htxc, hrxc, hec, hsc, hsync2, hrttc2, hrttb2, hgen2, hends2, hrep2, ?_⟩, hnow2⟩
          rcases hdisj2 with hcl2 | ⟨hwf2, hdef2, hack2⟩
          · exact Or.inl hcl2
          · refine Or.inr ⟨openRowWf_with_meta hwf2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,
              hdef2, fun h => by dsimp only [b5]; split <;> [rfl; exact hack2 h], Or.inl ?_⟩
            show t'.wake.val = min t'.retransmit.val (min t'.ack.val (min t'.time_wait.val (min t'.persist.val t'.idle.val)))
            rw [ht'eq]; exact hwake'
        cases hst2 : c2.incarnation.state <;> simp only [bind_ok, uncurry_apply_pair] <;> exact hfin_st _ _ hst2.symm
  · simp only [hw, Bool.false_eq_true, ↓reduceIte]
    exact ⟨{ c with now := now' }, rfl,
      ⟨hwf.wf_tx, hwf.wf_rx, rfl, rfl, rfl, rfl, hwf.sack_sync, hwf.rtt_cfg, hwf.rtt_b,
       rfl, rfl, fun h => h,
       Or.inr ⟨openRowWf_with_meta hwf rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,
         rfl, fun h => h, Or.inr rfl⟩⟩, hnow'v⟩

/-- `take_window` on an open row: the result differs from the input only in
SND.WND, SND.WL1, SND.WL2 and the fields `zwp_acked` sets, keeps SND.WND within
2^30, and either differs only in the window fields or (the shrink left SND.WND
zero and `zwp_acked` ran) keeps the deferred cold bits and is `ColdMaskSound`. -/
private theorem take_window_open_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (pos una ack w : U64) (hua : una.val ≤ ack.val)
    (hw : w.val ≤ 1073741824) (hcw : c.incarnation.send.window.val ≤ 1073741824) :
    ∃ c3, arrive.Conn.take_window bR bM eR eM c pos una ack w = ok c3 ∧
      c3 = { c with
        incarnation.send := { c.incarnation.send with window := c3.incarnation.send.window, wl1 := c3.incarnation.send.wl1, wl2 := c3.incarnation.send.wl2 }
        incarnation.cold_mask := c3.incarnation.cold_mask, incarnation.probe_answered := c3.incarnation.probe_answered,
        incarnation.outstanding_since := c3.incarnation.outstanding_since, incarnation.retrans := c3.incarnation.retrans } ∧
      c3.incarnation.send.window.val ≤ 1073741824 ∧
      (c3 = { c with incarnation.send := { c.incarnation.send with window := c3.incarnation.send.window, wl1 := c3.incarnation.send.wl1, wl2 := c3.incarnation.send.wl2 } } ∨
       (c3.incarnation.send.window = 0#u64 ∧
        (c3.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = (c.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
        ColdMaskSound c3)) := by
  obtain ⟨c1, hc1, hc1eq⟩ := TcpLayerTopCloseArriveAckSpec.update_window_scaled_spec bR bM eR eM c pos ack w
  obtain ⟨hkept, hshr⟩ := TcpLayerTopCloseArriveAckSpec.take_window_spec bR bM eR eM c c1 pos una ack w hua hc1
  dsimp only at hc1eq
  by_cases hnew : (TcpProtoSpec.lt32 (UInt32.ofNat c.incarnation.send.wl1.val) (UInt32.ofNat pos.val) ||
      (decide (UInt32.ofNat c.incarnation.send.wl1.val = UInt32.ofNat pos.val) &&
        TcpProtoSpec.le32 (UInt32.ofNat c.incarnation.send.wl2.val) (UInt32.ofNat ack.val))) = true
  · simp only [hnew, ↓reduceIte] at hc1eq
    subst c1
    exact ⟨_, hkept ⟨rfl, rfl⟩, rfl, hw, Or.inl rfl⟩
  · simp only [hnew, Bool.false_eq_true, ↓reduceIte] at hc1eq
    subst c1
    by_cases hk : c.incarnation.send.wl1 = pos ∧ c.incarnation.send.wl2 = ack
    · exact ⟨c, hkept hk, rfl, hcw, Or.inl rfl⟩
    · obtain ⟨wv, hwv, hnz, hz⟩ := hshr hk
      by_cases hw0 : wv.val = 0
      · obtain ⟨c3, hc3, hc3eq, hdef, -, hcms⟩ :=
          alive_zwp_acked_spec bR bM eR eM { c with incarnation.send := { c.incarnation.send with window := wv } }
        have hs : c3.incarnation.send = { c.incarnation.send with window := wv } := by rw [hc3eq]
        refine ⟨c3, (hz hw0).trans hc3, ?_, by rw [hs]; show wv.val ≤ 1073741824; omega,
          Or.inr ⟨by rw [hs]; exact UScalar.eq_of_val_eq (by rw [hw0]; rfl), hdef, hcms⟩⟩
        conv_lhs => rw [hc3eq]
        rw [hs]
      · exact ⟨_, hnz hw0, rfl, by show wv.val ≤ 1073741824; omega, Or.inl rfl⟩

private theorem arrive_reset_open_spec {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful bR bM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (sequence : U32)
    (hwf : OpenRowWf lwB lwE c) :
    ∃ c', arrive.Conn.arrive_reset bR bM eR eM c sequence = ok c' ∧
      OpenArrivePost lwB lwE c c' ∧ c'.now = c.now := by
  unfold arrive.Conn.arrive_reset
  have hlim : seq.LIMIT.val = 4611686018427387904 := by unfold seq.LIMIT; decide
  have hnext_lt : c.incarnation.recv.next.val < 2 ^ 62 := by have := hwf.recv_nxt_lim; omega
  obtain ⟨pos, hpos, -⟩ := ok_of_spec (lift_seq_spec c.incarnation.recv.next sequence hnext_lt)
  rw [hpos, bind_ok]
  by_cases heq : pos = c.incarnation.recv.next
  · simp only [heq, ↓reduceIte]
    obtain ⟨c1, hc1, hst1, -, hsack1, hrep1, hwf_tx1, hwf_rx1, htxst1, hrxst1, her1, hsr1,
      hrtt_c1, hrtt_b1, hgen1, hends1, hnow1⟩ :=
      arrive_reset_sync_full_spec lwB lwE c (open_ne_synr hwf.open_state) hwf.wf_tx hwf.wf_rx
    exact ⟨c1, hc1, ⟨hwf_tx1, hwf_rx1, by rw [htxst1], by rw [hrxst1], by rw [her1], by rw [hsr1],
      fun _ => hsack1, by rw [hrtt_c1]; exact hwf.rtt_cfg, by rw [hrtt_b1]; exact hwf.rtt_b,
      hgen1, hends1, fun _ => hrep1, Or.inl hst1⟩, hnow1⟩
  · simp only [heq, ↓reduceIte]
    obtain ⟨win, hwin, -⟩ := receive_window_spec bR bM eR eM c
    rw [hwin, bind_ok]
    have hin : ∃ b : Bool, seq.in_window c.incarnation.recv.next win pos = ok b := by
      unfold seq.in_window; simp only [lift, bind_ok]; exact ⟨_, rfl⟩
    obtain ⟨b, hb⟩ := hin
    rw [hb, bind_ok]
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨c, rfl, ⟨hwf.wf_tx, hwf.wf_rx, rfl, rfl, rfl, rfl, hwf.sack_sync, hwf.rtt_cfg, hwf.rtt_b,
        rfl, rfl, fun h => h, Or.inr ⟨hwf, rfl, fun h => h, Or.inr rfl⟩⟩, rfl⟩
    | true =>
      simp only [↓reduceIte]
      obtain ⟨c1, hc1, hc1eq, hack1⟩ := conn_owe_challenge_ack_spec bR bM eR eM c
      rw [hc1, bind_ok]
      have hopen1 : OpenRowWf lwB lwE c1 :=
        openRowWf_with_meta hwf (by rw [hc1eq]) (by rw [hc1eq]) (by rw [hc1eq]) (by rw [hc1eq])
          (by rw [hc1eq]) (by rw [hc1eq]) (by rw [hc1eq]) (by rw [hc1eq]) (by rw [hc1eq])
          (by rw [hc1eq]) (by rw [hc1eq]) (by rw [hc1eq]) (by rw [hc1eq]) (by rw [hc1eq]) (by rw [hc1eq]) (by rw [hc1eq])
      by_cases ha : c1.incarnation.ack_owed = true
      · simp only [ha, ↓reduceIte]
        exact ⟨_, rfl, ⟨hopen1.wf_tx, hopen1.wf_rx, by rw [hc1eq], by rw [hc1eq], by rw [hc1eq],
          by rw [hc1eq], hopen1.sack_sync, hopen1.rtt_cfg, hopen1.rtt_b, by rw [hc1eq], by rw [hc1eq],
          fun h => by rw [hc1eq]; exact h,
          Or.inr ⟨openRowWf_with_meta hopen1 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,
            by rw [hc1eq], fun _ => ha, Or.inr (by rw [hc1eq])⟩⟩, by rw [hc1eq]⟩
      · simp only [ha, Bool.false_eq_true, ↓reduceIte]
        exact ⟨c1, rfl, ⟨hopen1.wf_tx, hopen1.wf_rx, by rw [hc1eq], by rw [hc1eq], by rw [hc1eq],
          by rw [hc1eq], hopen1.sack_sync, hopen1.rtt_cfg, hopen1.rtt_b, by rw [hc1eq], by rw [hc1eq],
          fun h => by rw [hc1eq]; exact h,
          Or.inr ⟨hopen1, by rw [hc1eq], hack1, Or.inr (by rw [hc1eq])⟩⟩, by rw [hc1eq]⟩

private theorem arrive_open_syn_open_spec {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful bR bM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (seg : arrive.Seg)
    (hwf : OpenRowWf lwB lwE c) :
    ∃ c', arrive.Conn.arrive_open_syn bR bM eR eM c seg = ok (true, c') ∧
      OpenArrivePost lwB lwE c c' ∧ c'.now = c.now := by
  unfold arrive.Conn.arrive_open_syn
  have hlim : seq.LIMIT.val = 4611686018427387904 := by unfold seq.LIMIT; decide
  have hnext_lt : c.incarnation.recv.next.val < 2 ^ 62 := by have := hwf.recv_nxt_lim; omega
  obtain ⟨pos, hpos, -⟩ := ok_of_spec (lift_seq_spec c.incarnation.recv.next seg.seq hnext_lt)
  rw [hpos, bind_ok]
  have hos := hwf.open_state
  have hchal : ∀ s, s = c.incarnation.state →
      ∃ c', (do
        let self1 ← conn.Conn.owe_challenge_ack bR bM eR eM { c with incarnation.state := s }
        if self1.incarnation.ack_owed then ok (true, { self1 with owes := true }) else ok (true, self1)) = ok (true, c') ∧
      OpenArrivePost lwB lwE c c' ∧ c'.now = c.now := by
    intro s hs
    have heta : ({ c with incarnation.state := s } : conn.Conn B E) = c := by rw [hs]
    rw [heta]
    obtain ⟨c1, hc1, hc1eq, hack1⟩ := conn_owe_challenge_ack_spec bR bM eR eM c
    rw [hc1, bind_ok]
    have hopen1 : OpenRowWf lwB lwE c1 :=
      openRowWf_with_meta hwf (by rw [hc1eq]) (by rw [hc1eq]) (by rw [hc1eq]) (by rw [hc1eq])
        (by rw [hc1eq]) (by rw [hc1eq]) (by rw [hc1eq]) (by rw [hc1eq]) (by rw [hc1eq])
        (by rw [hc1eq]) (by rw [hc1eq]) (by rw [hc1eq]) (by rw [hc1eq]) (by rw [hc1eq]) (by rw [hc1eq]) (by rw [hc1eq])
    by_cases ha : c1.incarnation.ack_owed = true
    · simp only [ha, ↓reduceIte]
      exact ⟨_, rfl, ⟨hopen1.wf_tx, hopen1.wf_rx, by rw [hc1eq], by rw [hc1eq], by rw [hc1eq],
        by rw [hc1eq], hopen1.sack_sync, hopen1.rtt_cfg, hopen1.rtt_b, by rw [hc1eq], by rw [hc1eq],
        fun h => by rw [hc1eq]; exact h,
        Or.inr ⟨openRowWf_with_meta hopen1 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,
          by rw [hc1eq], fun _ => ha, Or.inr (by rw [hc1eq])⟩⟩, by rw [hc1eq]⟩
    · simp only [ha, Bool.false_eq_true, ↓reduceIte]
      exact ⟨c1, rfl, ⟨hopen1.wf_tx, hopen1.wf_rx, by rw [hc1eq], by rw [hc1eq], by rw [hc1eq],
        by rw [hc1eq], hopen1.sack_sync, hopen1.rtt_cfg, hopen1.rtt_b, by rw [hc1eq], by rw [hc1eq],
        fun h => by rw [hc1eq]; exact h,
        Or.inr ⟨hopen1, by rw [hc1eq], hack1, Or.inr (by rw [hc1eq])⟩⟩, by rw [hc1eq]⟩
  cases hst : c.incarnation.state with
  | Closed | Listen | SynSent | SynReceived | Closing | LastAck | TimeWait =>
    simp [IsOpenDataState, hst] at hos
  | Established | FinWait1 | FinWait2 | CloseWait =>
    simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
    exact hchal _ hst.symm

private theorem fast_ts_update_spec {B E : Type} (c : conn.Conn B E) (stamps : Option (U32 × U32)) :
    ∃ (ts' : U32) (rc' : conn.RecvCold),
      (do
        let (s2, b6) ←
          match c.incarnation.agreed.stamps with
          | conn.Stamps.Off => ok (conn.Stamps.Off, false)
          | conn.Stamps.On => ok (conn.Stamps.On, true)
        let (i14, r, rc) ←
          if b6 then
            match stamps with
            | none => ok (c.incarnation.ts_recent, c.incarnation.recv, c.incarnation.recv_cold)
            | some p =>
              do
              let (value, _) := p
              let (i15, rc1) ←
                if c.incarnation.recv.next <= c.incarnation.last_ack_sent then
                  do
                  let b7 ← seq.le32 c.incarnation.ts_recent value
                  let (i16, i17) ←
                    if b7 then ok (value, c.now)
                    else
                      do
                      let i18 ← seq.sub0 c.now c.incarnation.recv_cold.ts_recent_at
                      let i19 ← arrive.TS_IDLE_LIMIT_MS
                      if i18 > i19 then ok (value, c.now)
                      else ok (c.incarnation.ts_recent, c.incarnation.recv_cold.ts_recent_at)
                  ok (i16, { c.incarnation.recv_cold with ts_recent_at := i17 })
                else ok (c.incarnation.ts_recent, c.incarnation.recv_cold)
              ok (i15, c.incarnation.recv, rc1)
          else ok (c.incarnation.ts_recent, c.incarnation.recv, c.incarnation.recv_cold)
        ok (s2, i14, r, rc)) = ok (c.incarnation.agreed.stamps, ts', c.incarnation.recv, rc') := by
  cases hst : c.incarnation.agreed.stamps with
  | Off => simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]; exact ⟨_, _, rfl⟩
  | On =>
    simp only [bind_ok, uncurry_apply_pair, ↓reduceIte]
    cases stamps with
    | none => simp only [bind_ok]; exact ⟨_, _, rfl⟩
    | some p =>
      rcases p with ⟨value, echo⟩
      change ∃ ts' rc',
        (do
          let (i14, r, rc) ←
            (do
              let (i15, rc1) ←
                if c.incarnation.recv.next <= c.incarnation.last_ack_sent then
                  do
                  let b7 ← seq.le32 c.incarnation.ts_recent value
                  let (i16, i17) ←
                    if b7 then ok (value, c.now)
                    else
                      do
                      let i18 ← seq.sub0 c.now c.incarnation.recv_cold.ts_recent_at
                      let i19 ← arrive.TS_IDLE_LIMIT_MS
                      if i18 > i19 then ok (value, c.now)
                      else ok (c.incarnation.ts_recent, c.incarnation.recv_cold.ts_recent_at)
                  ok (i16, { c.incarnation.recv_cold with ts_recent_at := i17 })
                else ok (c.incarnation.ts_recent, c.incarnation.recv_cold)
              ok (i15, c.incarnation.recv, rc1))
          ok (conn.Stamps.On, i14, r, rc)) = ok (conn.Stamps.On, ts', c.incarnation.recv, rc')
      by_cases hle : c.incarnation.recv.next <= c.incarnation.last_ack_sent
      · simp only [hle, ↓reduceIte]
        have hle32 : ∃ b : Bool, seq.le32 c.incarnation.ts_recent value = ok b := by
          unfold seq.le32; simp only [lift, bind_ok]; exact ⟨_, rfl⟩
        obtain ⟨b7, hb7⟩ := hle32
        rw [hb7, bind_ok]
        cases b7 with
        | true => simp only [↓reduceIte, bind_ok, uncurry_apply_pair]; exact ⟨_, _, rfl⟩
        | false =>
          obtain ⟨i18, hi18, -⟩ := ok_of_spec (sub0_spec c.now c.incarnation.recv_cold.ts_recent_at)
          obtain ⟨lim, hlim, -⟩ := arrive_ts_idle_limit_spec
          simp only [Bool.false_eq_true, ↓reduceIte, hi18, hlim, bind_ok]
          by_cases hgt : i18 > lim
          · simp only [hgt, ↓reduceIte, bind_ok, uncurry_apply_pair]; exact ⟨_, _, rfl⟩
          · simp only [hgt, ↓reduceIte, bind_ok, uncurry_apply_pair]; exact ⟨_, _, rfl⟩
      · simp only [hle, ↓reduceIte, bind_ok, uncurry_apply_pair]; exact ⟨_, _, rfl⟩

private theorem openArrivePost_with_ack_owed {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {c c' : conn.Conn B E}
    (hp : OpenArrivePost lwB lwE c c') :
    OpenArrivePost lwB lwE c { c' with incarnation.ack_owed := true } := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := hp
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, ?_⟩
  rcases h13 with hcl | ⟨hwf, hdef, _, hwk⟩
  · exact Or.inl hcl
  · exact Or.inr ⟨openRowWf_with_meta hwf rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,
      hdef, fun _ => rfl, hwk⟩

/-! ## `Tcp.take_general`, `Tcp.take`, and `Tcp.take_with_ce` under Phase 2 arrival -/

/-- Host-level postcondition for `Tcp.take_general` / `Tcp.take` / `Tcp.take_with_ce`
under Phase 2 (`IsOpenDataState row.incarnation.state`, `hasFin = false`). -/
def Phase2TakePost {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (s s' : Tcp M Bf Rn Rw Ow) (now : U64) (at_ : Usize) (row : conn.Conn Bf Rn)
    (arr : Arrived) : Prop :=
  s'.clock.val = max now.val s.clock.val ∧
  s'.key = s.key ∧
  s'.turn = s.turn ∧
  s'.owed_start = s.owed_start ∧
  s'.deferred_mask = s.deferred_mask ∧
  s'.deferred_at = s.deferred_at ∧
  ((owedLaw laws).view s'.owed).length = ((owedLaw laws).view s.owed).length ∧
  s'.owed_len.val ≤ ((owedLaw laws).view s'.owed).length ∧
  (s.reports_owed = true → s'.reports_owed = true) ∧
  mem.fictionet_corelayerRowsSelf_RowsConnInst.count s'.rows =
    mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows ∧
  (∀ j, j ≠ at_ →
    mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows j =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j) ∧
  ((arr = .Untaken ∧
    s'.owed = s.owed ∧ s'.owed_len = s.owed_len ∧ s'.reports_owed = s.reports_owed ∧
    s.owed_len.val = ((owedLaw laws).view s.owed).length ∧
    mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows at_ = ok (some row)) ∨
   (arr = .Dropped ∧
    s'.owed = s.owed ∧ s'.owed_len = s.owed_len ∧ s'.reports_owed = s.reports_owed ∧
    ∃ row',
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows at_ = ok (some row') ∧
      row' = { row with recv_buffer := { row.recv_buffer with storage := row'.recv_buffer.storage } } ∧
      RingWf (bufLaw laws) row'.recv_buffer ∧
      ((bufLaw laws).view row'.recv_buffer.storage).length = ((bufLaw laws).view row.recv_buffer.storage).length ∧
      ringBytes (bufLaw laws) row'.recv_buffer = ringBytes (bufLaw laws) row.recv_buffer) ∨
   (arr = .Row at_ ∧
    ∃ row',
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows at_ = ok (some row') ∧
      OpenArrivePost (bufLaw laws) (runsLaw laws) row row' ∧
      row'.now.val = max (max now.val s.clock.val) row.now.val ∧
      (row'.reports.pending = true → row.reports.pending = true ∨ s'.reports_owed = true) ∧
      (row'.incarnation.state ≠ .Closed → s'.owed = s.owed ∧ s'.owed_len = s.owed_len)))

/-- Writing a row's own state back into it leaves the row unchanged. -/
private theorem conn_with_state_self {B E : Type} (row : conn.Conn B E) (st : conn.State)
    (h : row.incarnation.state = st) : ({ row with incarnation.state := st } : conn.Conn B E) = row := by
  subst h; rfl

/-- Writing a row's own state back while setting `now` only sets `now`. -/
private theorem conn_with_state_now {B E : Type} (row : conn.Conn B E) (st : conn.State) (n : U64)
    (h : row.incarnation.state = st) :
    ({ row with incarnation.state := st, now := n } : conn.Conn B E) = { row with now := n } := by
  subst h; rfl

/-- Binding an `if` whose branches are both `ok` binds the chosen value. -/
private theorem bind_ite_ok {α β : Type} {c : Prop} [Decidable c] (a b : α) (k : α → Result β) :
    Std.bind (if c then ok a else ok b) k = k (if c then a else b) := by
  by_cases h : c <;> simp only [h, ↓reduceIte, bind_ok]

theorem tcp_tick_row_for_take_open_spec {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (s : Tcp M Bf Rn Rw Ow) (at_ : Usize) (row : conn.Conn Bf Rn) (now1 : U64)
    (hslot : SlotSome mem s at_ row)
    (hwf : OpenRowWf (bufLaw laws) (runsLaw laws) row) :
    ∃ closed s2 row1,
      Tcp.tick_row_for_take mem s at_ now1 = ok (closed, s2) ∧
      s2.clock = s.clock ∧ s2.key = s.key ∧ s2.turn = s.turn ∧
      s2.owed = s.owed ∧ s2.owed_len = s.owed_len ∧ s2.owed_start = s.owed_start ∧
      s2.deferred_mask = s.deferred_mask ∧ s2.deferred_at = s.deferred_at ∧
      (s.reports_owed = true → s2.reports_owed = true) ∧
      (row1.reports.pending = true → s2.reports_owed = true) ∧
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s2.rows =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows ∧
      (∀ j, j ≠ at_ → mem.fictionet_corelayerRowsSelf_RowsConnInst.row s2.rows j =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j) ∧
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s2.rows at_ = ok (some row1) ∧
      OpenArrivePost (bufLaw laws) (runsLaw laws) row row1 ∧
      row1.now.val = max now1.val row.now.val ∧
      (closed = true ↔ row1.incarnation.state = .Closed) ∧
      (closed = true →
        let r_now := if now1 > row.now then now1 else row.now
        output.Conn.tick
          mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
          mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
          { row with now := r_now } now1 = ok row1) ∧
      (closed = false →
        ∃ r_now, r_now = (if now1 > row.now then now1 else row.now) ∧
          (if ((row.incarnation.timers.wake <= now1) && (row.incarnation.timers.wake < seq.FAR)) || ((now1 = seq.FAR) && row.incarnation.tw_at_far) then
             output.Conn.tick
               mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
               mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
               { row with now := r_now } now1
           else ok { row with now := r_now }) = ok row1) := by
  obtain ⟨o, back, hrow_r, hmut_r⟩ := laws.rows.1 s.rows at_
  have ⟨_, _, _, hrow_some⟩ := hslot
  rw [hrow_some] at hrow_r; obtain rfl := ok_inj hrow_r
  set now' := if now1 > row.now then now1 else row.now
  have hnow' : (if now1 > row.now then ok now1 else ok row.now) = ok now' := by
    by_cases h : now1 > row.now <;> simp only [h, ↓reduceIte, now']
  have hnow'v : now'.val = max now1.val row.now.val := by
    dsimp only [now']; by_cases h : now1 > row.now
    · have : row.now.val < now1.val := h; simp only [h, ↓reduceIte]; omega
    · have : ¬ row.now.val < now1.val := h; simp only [h, ↓reduceIte]; omega
  have hwf_now : OpenRowWf (bufLaw laws) (runsLaw laws) { row with now := now' } :=
    openRowWf_with_meta hwf rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have hstep : ∃ row1,
      (if ((row.incarnation.timers.wake <= now1) && (row.incarnation.timers.wake < seq.FAR)) = true then
         output.Conn.tick
           mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
           mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
           { row with now := now' } now1
       else if (now1 = seq.FAR) && row.incarnation.tw_at_far then
         output.Conn.tick
           mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
           mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
           { row with now := now' } now1
       else ok { row with now := now' }) = ok row1 ∧
      OpenArrivePost (bufLaw laws) (runsLaw laws) row row1 ∧
      row1.now.val = max now1.val row.now.val ∧
      (row1.incarnation.state = .Closed →
        output.Conn.tick
          mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
          mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
          { row with now := now' } now1 = ok row1) := by
    by_cases hw : ((row.incarnation.timers.wake <= now1) && (row.incarnation.timers.wake < seq.FAR)) = true
    · simp only [hw, ↓reduceIte]
      obtain ⟨r1, hr1, hpost1, hnow1⟩ := output_tick_open_spec (bufLaw laws) (runsLaw laws) { row with now := now' } now1 hwf_now
      exact ⟨r1, hr1, hpost1, by rw [hnow1]; dsimp only; omega, fun _ => hr1⟩
    · simp only [hw, Bool.false_eq_true, ↓reduceIte]
      by_cases htw : ((now1 = seq.FAR) && row.incarnation.tw_at_far) = true
      · simp only [htw, ↓reduceIte]
        obtain ⟨r1, hr1, hpost1, hnow1⟩ := output_tick_open_spec (bufLaw laws) (runsLaw laws) { row with now := now' } now1 hwf_now
        exact ⟨r1, hr1, hpost1, by rw [hnow1]; dsimp only; omega, fun _ => hr1⟩
      · simp only [htw, Bool.false_eq_true, ↓reduceIte]
        exact ⟨{ row with now := now' }, rfl,
          ⟨hwf.wf_tx, hwf.wf_rx, rfl, rfl, rfl, rfl, hwf.sack_sync, hwf.rtt_cfg, hwf.rtt_b,
           rfl, rfl, fun h => h, Or.inr ⟨hwf_now, rfl, fun h => h, Or.inr rfl⟩⟩, hnow'v,
          fun hcl => absurd hcl (open_ne_closed hwf.open_state)⟩
  obtain ⟨row1, hrow1, hpost1, hnow1, hcl_tick⟩ := hstep
  obtain ⟨hcnt1, hread1⟩ := laws.rows.2.1 s.rows at_ row back hmut_r row1
  set closed : Bool := match row1.incarnation.state with | .Closed => true | _ => false with hclosed
  obtain ⟨s1, hs1def⟩ : ∃ s1 : Tcp M Bf Rn Rw Ow, s1 =
      if row1.reports.pending then { s with rows := back (some row1), reports_owed := true }
      else { s with rows := back (some row1) } := ⟨_, rfl⟩
  obtain ⟨s2, hs2def⟩ : ∃ s2 : Tcp M Bf Rn Rw Ow, s2 =
      if row1.incarnation.retrans.negative_advice_owed then { s1 with advice_owed := true } else s1 := ⟨_, rfl⟩
  have hs2_f : s2.clock = s.clock ∧ s2.key = s.key ∧ s2.turn = s.turn ∧
      s2.owed = s.owed ∧ s2.owed_len = s.owed_len ∧ s2.owed_start = s.owed_start ∧
      s2.deferred_mask = s.deferred_mask ∧ s2.deferred_at = s.deferred_at ∧
      s2.rows = back (some row1) ∧
      (s.reports_owed = true → s2.reports_owed = true) ∧
      (row1.reports.pending = true → s2.reports_owed = true) := by
    subst hs2def hs1def
    cases row1.reports.pending <;> cases row1.incarnation.retrans.negative_advice_owed <;>
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun h => by first | rfl | exact h,
        fun h => by first | rfl | exact absurd h (by decide)⟩
  -- `row` is an open data row, so it is not SYN-RECEIVED: the captured `was_syn_recv` is false
  -- and the `settle_listen` branch is never taken.
  have hopen : row.incarnation.state = .Established ∨ row.incarnation.state = .FinWait1 ∨ row.incarnation.state = .FinWait2 ∨
      row.incarnation.state = .CloseWait := by
    have h := hwf.open_state; revert h; cases row.incarnation.state <;> simp [IsOpenDataState]
  have htr : Tcp.tick_row_for_take mem s at_ now1 = ok (closed, s2) := by
    rw [hclosed]
    subst hs2def hs1def
    unfold Tcp.tick_row_for_take
    rw [hmut_r, bind_ok]
    simp only [uncurry_apply_pair]
    rcases hopen with hst0 | hst0 | hst0 | hst0
    all_goals
      simp only [hst0, bind_ok, uncurry_apply_pair]
      rw [hnow', bind_ok, seq_reached_spec, bind_ok, conn_with_state_now row _ now' hst0, hrow1, bind_ok]
      cases hst1 : row1.incarnation.state <;>
        (simp only [bind_ok, uncurry_apply_pair, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
         rw [conn_with_state_self row1 _ hst1]
         cases row1.reports.pending <;> cases row1.incarnation.retrans.negative_advice_owed <;>
           simp only [Bool.false_eq_true, ↓reduceIte, bind_ok])
  have hcl_iff : closed = true ↔ row1.incarnation.state = .Closed := by
    cases hst : row1.incarnation.state <;> simp [closed, hst]
  obtain ⟨h2clk, h2key, h2turn, h2owed, h2olen, h2ost, h2dm, h2da, h2rows, h2rep_m, h2rep_p⟩ := hs2_f
  refine ⟨closed, s2, row1, htr, h2clk, h2key, h2turn, h2owed, h2olen, h2ost, h2dm, h2da,
    h2rep_m, h2rep_p,
    by rw [h2rows]; exact hcnt1,
    fun j hj => by rw [h2rows, hread1 j]; simp only [hj, ↓reduceIte],
    by rw [h2rows, hread1 at_]; simp,
    hpost1, hnow1, hcl_iff, fun hc => hcl_tick (hcl_iff.mp hc), fun _ => ⟨now', rfl, ?_⟩⟩
  by_cases hw : ((row.incarnation.timers.wake <= now1) && (row.incarnation.timers.wake < seq.FAR)) = true
  · simp only [hw, Bool.true_or, ↓reduceIte] at hrow1 ⊢; exact hrow1
  · simp only [hw, Bool.false_eq_true, Bool.false_or, ↓reduceIte] at hrow1 ⊢; exact hrow1

/-! ## `arrive.Conn.arrive_ack` (for `IsOpenDataState` rows) -/

private def ArriveAckOpenPost {B E : Type}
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
  c'.owes = c.owes ∧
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
  c'.incarnation.timers.time_wait = c.incarnation.timers.time_wait ∧
  (c'.incarnation.timers.persist = c.incarnation.timers.persist ∨
    (c.incarnation.state ≠ .Established ∧ c'.incarnation.timers.persist = seq.FAR)) ∧
  (c'.incarnation.timers.wake.val =
    min c'.incarnation.timers.retransmit.val
      (min c'.incarnation.timers.ack.val
        (min c'.incarnation.timers.time_wait.val (min c'.incarnation.timers.persist.val c'.incarnation.timers.idle.val))) ∨
   c'.incarnation.timers = c.incarnation.timers)

private theorem ack_send_bounds (iss una next mx ack : Nat) (h1 : iss ≤ una) (h2 : una ≤ next)
    (h3 : next ≤ mx) (h5 : mx - una ≤ 1073741826) (hack : ack ≤ mx) :
    iss ≤ max una ack ∧
    max una ack ≤ (if una < ack then max next ack else next) ∧
    (if una < ack then max next ack else next) ≤ mx ∧
    mx - max una ack ≤ 1073741826 := by
  refine ⟨by omega, ?_, ?_, by omega⟩ <;> split <;> omega

private theorem bool_cases_or {b : Bool} {P Q : Prop} (h0 : b = false → P) (h1 : b = true → Q) : P ∨ Q := by
  cases b
  · exact Or.inl (h0 rfl)
  · exact Or.inr (h1 rfl)

theorem arrive_ack_with_open_spec {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful bR bM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (seg : arrive.Seg)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sack_len : U8)
    (hwf : OpenRowWf lwB lwE c) (sound : ColdMaskSound c) :
    ∃ st c', arrive.Conn.arrive_ack_with bR bM eR eM c seg sack sack_len = ok (st, c') ∧
      (st = .Go ∨ st = .Drop) ∧
      OpenRowWf lwB lwE c' ∧
      (lwB.view c'.send_buffer.storage).length = (lwB.view c.send_buffer.storage).length ∧
      (lwB.view c'.recv_buffer.storage).length = (lwB.view c.recv_buffer.storage).length ∧
      (lwE.view c'.early.rows).length = (lwE.view c.early.rows).length ∧
      (lwE.view c'.sacked.rows).length = (lwE.view c.sacked.rows).length ∧
      c'.incarnation.recv = c.incarnation.recv ∧
      c'.incarnation.agreed = c.incarnation.agreed ∧
      c'.reset = c.reset ∧
      c'.owes = c.owes ∧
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
      c'.incarnation.timers.time_wait = c.incarnation.timers.time_wait ∧
      (c'.incarnation.timers.persist = c.incarnation.timers.persist ∨
        (c.incarnation.state ≠ .Established ∧ c'.incarnation.timers.persist = seq.FAR)) ∧
      (c'.incarnation.timers.wake.val =
        min c'.incarnation.timers.retransmit.val
          (min c'.incarnation.timers.ack.val
            (min c'.incarnation.timers.time_wait.val (min c'.incarnation.timers.persist.val c'.incarnation.timers.idle.val))) ∨
       c'.incarnation.timers = c.incarnation.timers) := by
  change ∃ st c', arrive.Conn.arrive_ack_with bR bM eR eM c seg sack sack_len = ok (st, c') ∧ ArriveAckOpenPost lwB lwE c st c'
  have hopen := hwf.open_state
  have hstate4 : c.incarnation.state = .Established ∨ c.incarnation.state = .FinWait1 ∨
      c.incarnation.state = .FinWait2 ∨ c.incarnation.state = .CloseWait := by
    revert hopen; cases c.incarnation.state <;> simp [IsOpenDataState]
  have hstate : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2 ∨
      c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck := by
    rcases hstate4 with h | h | h | h <;> simp [conn.Conn.state, h]
  have hnot_closing : c.state ≠ .Closing := by rcases hstate4 with h | h | h | h <;> simp [conn.Conn.state, h]
  have hnot_lastack : c.state ≠ .LastAck := by rcases hstate4 with h | h | h | h <;> simp [conn.Conn.state, h]
  have h1 := hwf.send_iss_una; have h2 := hwf.send_una_nxt; have h3 := hwf.send_nxt_max
  have h4 := hwf.send_max_lim; have h5 := hwf.send_span
  have hflight : c.incarnation.send.max.val - c.incarnation.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    have h32 : 2 ^ 32 ≤ 2 ^ UScalarTy.Usize.numBits := by
      apply Nat.pow_le_pow_right (by decide)
      rcases System.Platform.numBits_eq with h | h <;> simp [UScalarTy.numBits, h]
    omega
  obtain ⟨ack, step, c', run, -, outside, inside, -, hpers0, hackt, htw, hwin, -, -, -, hpers_est⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_detail_spec bR bM eR eM lwB lwE c seg
      sack sack_len hstate sound hwf.wf_tx hwf.sack_inv hwf.send_cycle (by omega_c) h1 (by omega_c)
      (Nat.le_of_lt h4) (by omega_c) hwf.recv_nxt_lim hwf.send_shift hwf.cong_wf hwf.rtt_cfg hwf.rtt_b
      hflight
  refine ⟨step, c', run, ?_⟩
  have hack_t : c'.incarnation.timers.ack = c.incarnation.timers.ack := hackt hnot_closing hnot_lastack
  have hpers : c'.incarnation.timers.persist = c.incarnation.timers.persist ∨
      (c.incarnation.state ≠ .Established ∧ c'.incarnation.timers.persist = seq.FAR) := by
    by_cases hest : c.incarnation.state = .Established
    · exact Or.inl (hpers_est hest)
    · exact hpers0.imp_right (fun h => ⟨hest, h⟩)
  obtain ⟨htw_eq, -, hwake⟩ := htw hnot_closing hnot_lastack
  by_cases hout : ack.val < c.send.una.val - c.send.max_window.val ∨ c.send.max.val < ack.val
  · obtain ⟨rfl, rfl⟩ := outside hout
    exact ⟨Or.inr rfl,
      openRowWf_with_meta hwf rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Or.inl rfl,
      fun _ => rfl, rfl, rfl, rfl, Or.inl rfl, Or.inr rfl⟩
  · have hin : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val := by
      simp only [not_or, Nat.not_lt] at hout; exact hout
    obtain ⟨i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, i13, i14, i15, i16, i17, i18, i19, i20,
      -, -, i23, i24, -, -, -, -, -, -, i31, -, -, -, -, -, i37, -, -, -, -, -, -, -, -, -, -, -,
      -, -, -, -, -, -, -, -, -, i58⟩ := inside hin
    have hfinal : step = .Go ∧
        (c'.incarnation.state = c.incarnation.state ∨
          (c.incarnation.state = .FinWait1 ∧ c'.incarnation.state = .FinWait2)) ∧
        c'.owes = c.owes ∧ c'.incarnation.ack_owed = c.incarnation.ack_owed ∧ c'.reports = c.reports := by
      dsimp only at i58
      rcases bool_cases_or i58.1 i58.2 with ⟨hgo, hst, how, hao, hrep, -⟩ | ⟨hfw1, -, -, hoth⟩
      · exact ⟨hgo, Or.inl hst, how, hao, hrep⟩
      · rcases hstate4 with h | h | h | h
        · obtain ⟨hgo, hst, how, hao, hrep, -⟩ := hoth (by simp [conn.Conn.state, h])
            hnot_closing hnot_lastack
          exact ⟨hgo, Or.inl hst, how, hao, hrep⟩
        · obtain ⟨hgo, hst, -, how, hao, hrep, -⟩ := hfw1 (by simp [conn.Conn.state, h])
          exact ⟨hgo, Or.inr ⟨h, hst⟩, how, hao, hrep⟩
        · obtain ⟨hgo, hst, how, hao, hrep, -⟩ := hoth (by simp [conn.Conn.state, h])
            hnot_closing hnot_lastack
          exact ⟨hgo, Or.inl hst, how, hao, hrep⟩
        · obtain ⟨hgo, hst, how, hao, hrep, -⟩ := hoth (by simp [conn.Conn.state, h])
            hnot_closing hnot_lastack
          exact ⟨hgo, Or.inl hst, how, hao, hrep⟩
    obtain ⟨hgo, hst', how, hao, hrep⟩ := hfinal
    subst hgo
    obtain ⟨hrb, hel⟩ := TcpLayerArrive.arrive_ack_with_go_receive_storage bR bM eR eM c c' seg sack sack_len run
    have hrecv : c'.incarnation.recv = c.incarnation.recv := i15
    have hag : c'.incarnation.agreed = c.incarnation.agreed := i18
    have hiss : c'.incarnation.send.iss = c.incarnation.send.iss := i10
    have huna : c'.incarnation.send.una = (if c.incarnation.send.una.val < ack.val then ack else c.incarnation.send.una) := i11
    have hmax : c'.incarnation.send.max = c.incarnation.send.max := i12
    have hnxt : c'.incarnation.send.next = (if c.incarnation.send.una.val < ack.val then
        (if c.incarnation.send.next < ack then ack else c.incarnation.send.next) else c.incarnation.send.next) := i13
    have hmw : c'.incarnation.send.max_window.val =
        max c.incarnation.send.max_window.val (seg.window.val * 2 ^ c.incarnation.agreed.send_shift.val) := i14
    have hin2 : ack.val ≤ c.incarnation.send.max.val := hin.2
    have hunav : c'.incarnation.send.una.val = max c.incarnation.send.una.val ack.val := by
      rw [huna]; split <;> omega
    have hnxtv : c'.incarnation.send.next.val =
        (if c.incarnation.send.una.val < ack.val then max c.incarnation.send.next.val ack.val
          else c.incarnation.send.next.val) := by
      rw [hnxt]; split
      · split
        · rename_i h; have : c.incarnation.send.next.val < ack.val := h; omega
        · rename_i h; have : ¬ c.incarnation.send.next.val < ack.val := h; omega
      · rfl
    have hseg16 : seg.window.val * 2 ^ c.incarnation.agreed.send_shift.val ≤ 1073725440 := by
      have hw16 : seg.window.val < 65536 := by have := seg.window.hBounds; simpa using this
      have hpow : 2 ^ c.incarnation.agreed.send_shift.val ≤ 16384 := by
        have := Nat.pow_le_pow_right (n := 2) (by decide) hwf.send_shift; omega
      have hmul : seg.window.val * 2 ^ c.incarnation.agreed.send_shift.val ≤ 65535 * 16384 :=
        Nat.mul_le_mul (by omega) hpow
      omega
    have hwin_le : c'.incarnation.send.window.val ≤ 1073741824 := by
      have hcw := hwf.send_win
      obtain ⟨hw1, hw2, -, -⟩ := hwin hin
      by_cases hle : c.incarnation.send.una.val ≤ ack.val
      · obtain ⟨pos, -, hnew, hold⟩ := hw1 hle
        by_cases hsyn : c.incarnation.send.una = c.incarnation.send.iss ∧ c.incarnation.send.una.val < ack.val
        · have := (hnew (Or.inl hsyn)).1; omega_c
        · by_cases hnw : (TcpProtoSpec.lt32 (UInt32.ofNat c.incarnation.send.wl1.val) (UInt32.ofNat pos.val) ||
              (decide (UInt32.ofNat c.incarnation.send.wl1.val = UInt32.ofNat pos.val) &&
               TcpProtoSpec.le32 (UInt32.ofNat c.incarnation.send.wl2.val) (UInt32.ofNat ack.val))) = true
          · have := (hnew (Or.inr hnw)).1; omega_c
          · have hv := (hold hsyn (Bool.eq_false_iff.mpr hnw)).1
            have : c'.incarnation.send.window.val ≤ c.incarnation.send.window.val := by
              rw [show c'.incarnation.send.window.val = _ from hv]; split <;> omega_c
            omega
      · have := (hw2 (by omega_c)).1
        rw [show c'.incarnation.send.window = c.incarnation.send.window from this]; exact hcw
    obtain ⟨hb1, hb2, hb3, hb4⟩ :=
      ack_send_bounds c.incarnation.send.iss.val c.incarnation.send.una.val c.incarnation.send.next.val
        c.incarnation.send.max.val ack.val h1 h2 h3 h5 hin2
    have hs_iss_una : c.incarnation.send.iss.val ≤ c'.incarnation.send.una.val := by rw [hunav]; exact hb1
    have hs_una_nxt : c'.incarnation.send.una.val ≤ c'.incarnation.send.next.val := by
      rw [hunav, hnxtv]; exact hb2
    have hs_nxt_max : c'.incarnation.send.next.val ≤ c.incarnation.send.max.val := by rw [hnxtv]; exact hb3
    have hs_span : c.incarnation.send.max.val - c'.incarnation.send.una.val ≤ 1073741826 := by
      rw [hunav]; exact hb4
    have hwf' : OpenRowWf lwB lwE c' :=
      { open_state := by rcases hst' with h | ⟨-, h⟩ <;> rw [h] <;> first | exact hopen | simp [IsOpenDataState]
        wf_tx := i6
        wf_rx := by rw [hrb]; exact hwf.wf_rx
        sack_inv := i8
        sack_sync := sackColdSync_of_coldMaskSound i1
        early_inv := by rw [hrecv, hrb, hel]; exact hwf.early_inv
        send_cycle := by rw [hiss]; exact hwf.send_cycle
        send_iss_una := by rw [hiss]; exact hs_iss_una
        send_una_nxt := hs_una_nxt
        send_nxt_max := by rw [hmax]; exact hs_nxt_max
        send_max_lim := by rw [hmax]; exact h4
        send_span := by rw [hmax]; exact hs_span
        send_win := hwin_le
        send_max_win := by rw [hmw]; have := hwf.send_max_win; omega
        send_shift := by rw [hag]; exact hwf.send_shift
        recv_shift := by rw [hag]; exact hwf.recv_shift
        recv_cycle := by rw [hrecv]; exact hwf.recv_cycle
        recv_irs_nxt := by rw [hrecv]; exact hwf.recv_irs_nxt
        recv_nxt_edge := by rw [hrecv]; exact hwf.recv_nxt_edge
        recv_win := by rw [hrecv]; exact hwf.recv_win
        recv_nxt_lim := by rw [hrecv]; exact hwf.recv_nxt_lim
        rtt_cfg := by rw [show c'.incarnation.rtt_config = c.incarnation.rtt_config from i5]; exact hwf.rtt_cfg
        rtt_b := i4
        cong_wf := i3
        tx_cache := by
          have h := hwf.tx_cache
          unfold TxChecksumAndMtuOk at h ⊢
          rw [show c'.ends = c.ends from i17, show c'.tx_base_sum = c.tx_base_sum from i19,
            show c'.tx_max_len = c.tx_max_len from i20]
          exact h }
    have hnotclosed : c'.incarnation.state ≠ .Closed := by
      rcases hst' with h | ⟨-, h⟩ <;> rw [h]
      · exact open_ne_closed hopen
      · simp
    have hdef : (c'.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) =
        (c.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) := by
      have h := i2
      simp only [conn.Conn.cold_mask, conn.Conn.state] at h
      revert h; cases hcs : c'.incarnation.state <;> first | exact absurd hcs hnotclosed | exact id
    exact ⟨Or.inl rfl, hwf', i7, by rw [hrb], by rw [hel], i9, hrecv, hag, i31, how, i37, i17, i16, hrep,
      i23, i24, hst', fun h => by rw [hao]; exact h, hdef, hack_t, htw_eq, hpers, hwake⟩

/-- The data receive row facts follow from the selected slot and its open state. -/
theorem openRowWf_of_slot {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (TcpProtoSpec.HostForm.Inc Msg)}
    {l : List (TcpProtoSpec.HostCalls.CallsEv Msg)} {i : Usize} {row : conn.Conn Bf Rn}
    (rows : RowsInv mem laws config key s cs l) (slot : SlotSome mem s i row)
    (state : IsOpenDataState row.incarnation.state) : OpenRowWf (bufLaw laws) (runsLaw laws) row := by
  obtain ⟨recvRing, sendRing, -, -, -, -, sack, early, -, -, -, -, -, -, -, live⟩ :=
    rows.slot_wf i row slot
  obtain ⟨sendCycle, issUna, unaNext, nextMax, maxLimit, sendSpan, sendWindow, maxWindow,
    sendShift, recvShift, recvCycle, irsNext, nextEdge, recvWindow, -, edgeLimit, rttConfig,
    rttBound, -, -, -, -, -, -, checksum, congestion, -⟩ := live (open_has_four_tuple state)
  exact
    { open_state := state
      wf_tx := sendRing
      wf_rx := recvRing
      sack_inv := sack
      sack_sync := sackColdSync_of_coldMaskSound (rows.cold_mask_sound i row slot)
      early_inv := early
      send_cycle := sendCycle
      send_iss_una := issUna
      send_una_nxt := unaNext
      send_nxt_max := nextMax
      send_max_lim := maxLimit
      send_span := sendSpan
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
#print axioms decode_received_ok_bounds
#print axioms arrive_seg_of_spec
#print axioms arrive_segment_length_spec
#print axioms arrive_reset_for_spec
#print axioms ends_of_spec
#print axioms tcp_step_clock_spec
#print axioms conn_tx_tos_spec
#print axioms tcp_owe_with_ts_spec
#print axioms find_for_congr
#print axioms pseudo_const_lt
#print axioms arrive_text_nofin_open_spec
#print axioms sackColdSync_of_coldMaskSound
#print axioms arrive_ingest_sack_sync_spec
#print axioms output_tick_open_spec
#print axioms tcp_tick_row_for_take_open_spec
#print axioms arrive_ack_with_open_spec
#print axioms openRowWf_of_slot

end TcpLayerTopDataTake
