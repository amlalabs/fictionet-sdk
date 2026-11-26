import TcpLayerTopDataCong
import TcpLayerArrive
import TcpLayerTopCloseArriveAckOfSynSpec
import TcpLayerTopCloseArriveAckSpec

/-! # Per-function `*_spec` lemmas for Phase 2 synchronized arrival (`arrive_ack`, `arrive_open*`, `arrive_row_with`, `Tcp.take*`)

Clean, total, named-projection `*_spec` lemmas for Phase 2 (`IsPhase2Arrival`:
`IsOpenDataState row.state`, `hasFin = false`, `HasFourTuple row.state`) preserving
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
  open_state    : IsOpenDataState c.state
  wf_tx         : RingWf lwB c.send.buffer
  wf_rx         : RingWf lwB c.recv.buffer
  sack_inv      : SackBoardInv lwE c
  sack_sync     : SackColdSync c
  early_inv     : RunsInv lwE c.recv.early c.recv.next.val
                    (min c.recv.edge.val
                      (c.recv.next.val + ((lwB.view c.recv.buffer.storage).length - c.recv.buffer.len.val)))
  send_cycle    : seq.CYCLE.val ≤ c.send.iss.val
  send_iss_una  : c.send.iss.val ≤ c.send.una.val
  send_una_nxt  : c.send.una.val ≤ c.send.next.val
  send_nxt_max  : c.send.next.val ≤ c.send.max.val
  send_max_lim  : c.send.max.val < seq.LIMIT.val
  send_span     : c.send.max.val - c.send.una.val ≤ 1073741826
  send_win      : c.send.window.val ≤ 1073741824
  send_max_win  : c.send.max_window.val ≤ 1073725440
  send_shift    : c.agreed.send_shift.val ≤ 14
  recv_shift    : c.agreed.receive_shift.val ≤ 14
  recv_cycle    : seq.CYCLE.val ≤ c.recv.irs.val
  recv_irs_nxt  : c.recv.irs.val ≤ c.recv.next.val
  recv_nxt_edge : c.recv.next.val ≤ c.recv.edge.val
  recv_win      : c.recv.edge.val - c.recv.next.val ≤ 1073741824
  recv_nxt_lim  : c.recv.next.val < seq.LIMIT.val
  rtt_cfg       : (RttProofs.config c.rtt_config).Valid
  rtt_b         : (RttProofs.tcp c.rtt).Bounded
  cong_wf       : CongestionWf c.congestion c.cc.cubic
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
    c.recv.next.val + ((lwB.view c.recv.buffer.storage).length - c.recv.buffer.len.val) ≤ U64.max := by
  have hlim : seq.LIMIT.val = 4611686018427387904 := by unfold seq.LIMIT; decide
  have hcap : (lwB.view c.recv.buffer.storage).length ≤ Usize.max / 2 := hwf.wf_rx.1
  have hu : Usize.max ≤ U64.max := usize_max_le_u64_max
  have h64 : U64.max = 2 ^ 64 - 1 := u64_max_val
  have hlt := hwf.recv_nxt_lim
  omega

private theorem openRowWf_with_meta {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {c c' : conn.Conn B E} (hwf : OpenRowWf lwB lwE c)
    (hst : c'.state = c.state) (hsnd : c'.send = c.send) (hrcv : c'.recv = c.recv)
    (hsack : c'.sacked = c.sacked) (hcm : c'.cold_mask = c.cold_mask)
    (hag : c'.agreed = c.agreed) (hrttc : c'.rtt_config = c.rtt_config) (hrtt : c'.rtt = c.rtt)
    (hcong : c'.congestion = c.congestion) (hcc : c'.cc = c.cc)
    (hends : c'.ends = c.ends) (hbs : c'.tx_base_sum = c.tx_base_sum) (hml : c'.tx_max_len = c.tx_max_len) :
    OpenRowWf lwB lwE c' :=
  { open_state := by rw [hst]; exact hwf.open_state
    wf_tx := by rw [hsnd]; exact hwf.wf_tx
    wf_rx := by rw [hrcv]; exact hwf.wf_rx
    sack_inv := by unfold SackBoardInv; rw [hsack, hsnd]; exact hwf.sack_inv
    sack_sync := by intro hz; rw [hcm] at hz; rw [hsack]; exact hwf.sack_sync hz
    early_inv := by rw [hrcv]; exact hwf.early_inv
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
    tx_cache := by unfold TxChecksumAndMtuOk; rw [hends, hbs, hml]; exact hwf.tx_cache }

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
  cases c.agreed.ecn with
  | Off => simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]; exact ⟨c.tos &&& 252#u8, rfl⟩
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
  RingWf lwB c'.send.buffer ∧
  RingWf lwB c'.recv.buffer ∧
  (lwB.view c'.send.buffer.storage).length = (lwB.view c.send.buffer.storage).length ∧
  (lwB.view c'.recv.buffer.storage).length = (lwB.view c.recv.buffer.storage).length ∧
  (lwE.view c'.recv.early.rows).length = (lwE.view c.recv.early.rows).length ∧
  (lwE.view c'.sacked.rows).length = (lwE.view c.sacked.rows).length ∧
  SackColdSync c' ∧
  (RttProofs.config c'.rtt_config).Valid ∧
  (RttProofs.tcp c'.rtt).Bounded ∧
  c'.generation = c.generation ∧
  c'.ends = c.ends ∧
  (c.reports.pending = true → c'.reports.pending = true) ∧
  (c'.state = .Closed ∨
    (OpenRowWf lwB lwE c' ∧
     (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) =
       (c.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
     (c.ack_owed = true → c'.ack_owed = true) ∧
     (c'.timers.wake.val =
       min c'.timers.retransmit.val
         (min c'.timers.ack.val
           (min c'.timers.time_wait.val (min c'.timers.persist.val c'.timers.idle.val))) ∨
      c'.timers = c.timers)))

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
  · exact Or.inr ⟨openRowWf_with_meta hwf rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,
      hdef, hack, htm⟩

private theorem close_row_sack_sync {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {c c' : conn.Conn B E}
    (h : arrive.Conn.close_row bR bM eR eM c = ok c')
    (hsync : SackColdSync c) : SackColdSync c' := by
  unfold arrive.Conn.close_row at h
  obtain ⟨rs, -, h⟩ := bind_ok_inv h
  have hcm : (c.cold_mask &&& ~~~(conn.COLD_DEFERRED ||| conn.COLD_IW)) &&& conn.COLD_RX =
      c.cold_mask &&& conn.COLD_RX := by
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
    (hwf_buf : RingWf lwB c.recv.buffer)
    (hinv_early : RunsInv lwE c.recv.early lo hi)
    (hsync : SackColdSync c)
    (hpos_ge : c.recv.next.val ≤ position.val)
    (hlo : lo ≤ position.val)
    (hseg : at_.val + text.val ≤ bytes.length)
    (hhi_fit : min c.recv.edge.val
      (c.recv.next.val + ((lwB.view c.recv.buffer.storage).length - c.recv.buffer.len.val)) ≤ hi)
    (hhi_u64 : hi ≤ U64.max) :
    ∃ c', arrive.Conn.hold_early bR bM eR eM c at_ text bytes position = ok c' ∧
      c' = { c with
        ack_owed := true
        cold_mask := c'.cold_mask
        recv_cold := c'.recv_cold
        recv := { c.recv with buffer := c'.recv.buffer, early := c'.recv.early } } ∧
      RingWf lwB c'.recv.buffer ∧
      (lwB.view c'.recv.buffer.storage).length = (lwB.view c.recv.buffer.storage).length ∧
      c'.recv.buffer.len = c.recv.buffer.len ∧
      RunsInv lwE c'.recv.early lo hi ∧
      (lwE.view c'.recv.early.rows).length = (lwE.view c.recv.early.rows).length ∧
      (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) = (c.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      SackColdSync c' := by
  obtain ⟨c', hc', hc'eq, hwf', hcap', -, hlen', -, hinv', hcapE', hdef', hsync'⟩ :=
    arrive_hold_early_min_spec lwB lwE c at_ text bytes position lo hi hwf_buf hinv_early
      hpos_ge hlo hseg hhi_fit hhi_u64
  exact ⟨c', hc', hc'eq, hwf', hcap', hlen', hinv', hcapE', hdef', hsync' hsync⟩

private theorem arrive_reset_sync_full_spec {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful bR bM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (hne : c.state ≠ .SynReceived)
    (hwf_tx : RingWf lwB c.send.buffer) (hwf_rx : RingWf lwB c.recv.buffer) :
    ∃ c', arrive.Conn.reset bR bM eR eM c = ok c' ∧
      c'.state = .Closed ∧ c'.ack_owed = false ∧ c'.sacked.len = 0#usize ∧
      c'.reports.pending = true ∧
      RingWf lwB c'.send.buffer ∧ RingWf lwB c'.recv.buffer ∧
      c'.send.buffer.storage = c.send.buffer.storage ∧
      c'.recv.buffer.storage = c.recv.buffer.storage ∧
      c'.recv.early.rows = c.recv.early.rows ∧
      c'.sacked.rows = c.sacked.rows ∧
      c'.rtt_config = c.rtt_config ∧ c'.rtt = c.rtt ∧
      c'.generation = c.generation ∧ c'.ends = c.ends ∧ c'.now = c.now :=
  arrive_reset_sync_rtt_spec lwB lwE c hne hwf_tx hwf_rx

private theorem arrive_note_urgent_sync_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (seg : arrive.Seg) (base : U64)
    (hcap : c.recv.buffer.len.val ≤ Usize.max / 2) (hbase : base.val < 2 ^ 62) :
    ∃ c', arrive.Conn.note_urgent bR bM eR eM c seg base = ok c' ∧
      c' = { c with
        recv := { c.recv with urgent := c'.recv.urgent }
        reports := c'.reports, recv_cold := c'.recv_cold, cold_mask := c'.cold_mask } ∧
      (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) = (c.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      (SackColdSync c → SackColdSync c') ∧
      (c.reports.pending = true → c'.reports.pending = true) := by
  obtain ⟨c', hc', hc'eq, hdef, hrep⟩ := arrive_note_urgent_spec bR bM eR eM c seg base hcap hbase
  refine ⟨c', hc', hc'eq, hdef, fun hsync => ?_, hrep⟩
  unfold arrive.Conn.note_urgent at hc'
  simp only [lift, bind_ok] at hc'
  obtain ⟨_, _, hc'⟩ := bind_ok_inv hc'
  obtain ⟨_, _, hc'⟩ := bind_ok_inv hc'
  obtain ⟨_, _, hc'⟩ := bind_ok_inv hc'
  obtain ⟨_, _, hc'⟩ := bind_ok_inv hc'
  split at hc'
  · split at hc'
    · obtain ⟨_, _, hc'⟩ := bind_ok_inv hc'
      obtain ⟨c1, hc1, -, -, hsync1⟩ := refresh_cold_mask_sack_sync_spec bR bM eR eM _
      rw [hc1] at hc'; obtain rfl := ok_inj hc'; exact hsync1
    · obtain rfl := ok_inj hc'; exact hsync
  · obtain rfl := ok_inj hc'; exact hsync

/-- Tight `arrive_join_early_held` preserving `RunsInv ... c'.recv.next.val hi` and `SackColdSync`. -/
private theorem arrive_join_early_held_tight_spec {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful bR bM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (lo hi : Nat)
    (hwf_buf : RingWf lwB c.recv.buffer)
    (hinv_early : RunsInv lwE c.recv.early lo hi)
    (hnext_le : c.recv.next.val ≤ hi)
    (hhi_room : hi - c.recv.next.val ≤ (lwB.view c.recv.buffer.storage).length - c.recv.buffer.len.val) :
    ∃ c', arrive.Conn.join_early_held bR bM eR eM c = ok c' ∧
      c' = { c with
        ack_owed := true, cold_mask := c'.cold_mask,
        recv := { c.recv with next := c'.recv.next, buffer := c'.recv.buffer, early := c'.recv.early } } ∧
      RingWf lwB c'.recv.buffer ∧
      c'.recv.buffer.storage = c.recv.buffer.storage ∧
      RunsInv lwE c'.recv.early c'.recv.next.val hi ∧
      (lwE.view c'.recv.early.rows).length = (lwE.view c.recv.early.rows).length ∧
      c.recv.next.val ≤ c'.recv.next.val ∧
      c'.recv.next.val ≤ hi ∧
      c'.recv.buffer.len.val = c.recv.buffer.len.val + (c'.recv.next.val - c.recv.next.val) ∧
      (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) = (c.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      (SackColdSync c → SackColdSync c') := by
  unfold arrive.Conn.join_early_held
  obtain ⟨end_, r, hreach, hcap_r, hle_next, hle_hi, -, hinv_tight⟩ :=
    assemble_runs_reached_spec lwE c.recv.early c.recv.next lo hi hinv_early hnext_le
  simp only [hreach, bind_ok, uncurry_apply_pair]
  by_cases hgt : end_ > c.recv.next
  · have hgtv : c.recv.next.val < end_.val := hgt
    simp only [hgt, ↓reduceIte]
    obtain ⟨diff, hdiff, hdiffv, -⟩ := ok_of_spec
      (UScalar.sub_spec (x := end_) (y := c.recv.next) (by omega))
    have hdiff_us : diff.val ≤ Usize.max := by have := hwf_buf.1; omega
    have hcast : (UScalar.cast .Usize diff).val = diff.val := cast_u64_usize diff hdiff_us
    obtain ⟨r1, hr1, hr1_st, -, hr1_wf, hr1_len⟩ :=
      ring_extend_spec lwB c.recv.buffer (UScalar.cast .Usize diff) hwf_buf
    set c1 := { c with ack_owed := true, recv := { c.recv with next := end_, buffer := r1, early := r } }
    obtain ⟨c', hc', hc'eq, hdef, hsync'⟩ := refresh_cold_mask_sack_sync_spec bR bM eR eM c1
    dsimp only [c1] at hc'
    simp only [hdiff, lift, hr1, hc', bind_ok]
    refine ⟨c', rfl, by rw [hc'eq], by rw [hc'eq]; exact hr1_wf, by rw [hc'eq]; exact hr1_st,
      by rw [hc'eq]; exact hinv_tight, by rw [hc'eq]; exact hcap_r, by rw [hc'eq]; exact hle_next,
      by rw [hc'eq]; exact hle_hi,
      by rw [hc'eq]; show r1.len.val = c.recv.buffer.len.val + (end_.val - c.recv.next.val); omega,
      hdef, fun _ => hsync'⟩
  · simp only [hgt, ↓reduceIte]
    have heq : end_.val = c.recv.next.val := by have : ¬ c.recv.next.val < end_.val := hgt; omega
    rw [heq] at hinv_tight
    exact ⟨{ c with ack_owed := true, recv := { c.recv with early := r } }, rfl, rfl,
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
    (hcnt_le_rm : count.val ≤ (lwB.view c1.recv.buffer.storage).length - c1.recv.buffer.len.val)
    (hcnt_le_win : count.val ≤ c1.recv.edge.val - c1.recv.next.val)
    (hfit : from_.val + count.val ≤ bytes.length) :
    ∃ (c_m : conn.Conn B E) (taken : Usize),
      (if c1.recv.early.len = 0#usize then do
         let i5' ← from_ + count
         let s ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) bytes { start := from_, «end» := i5' }
         let (n, r) ← ring.Ring.write bR bM c1.recv.buffer s
         let i6 ← lift (UScalar.cast .U64 n)
         let i7 ← c1.recv.next + i6
         ok ({ c1 with recv := { c1.recv with next := i7, buffer := r } }, n)
       else do
         let i5' ← from_ + count
         let s ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) bytes { start := from_, «end» := i5' }
         let self2 ← arrive.Conn.write_uncovered bR bM eR eM c1 c1.recv.next s
         let r ← ring.Ring.extend bR bM self2.recv.buffer count
         let i6 ← lift (UScalar.cast .U64 count)
         let i7 ← self2.recv.next + i6
         let b ← arrive.has seg.flags arrive.FIN
         let self3 ←
           if (b && (count = offered)) && (i7 < self2.recv.edge) then
             ok { self2 with recv := { self2.recv with next := i7, buffer := r } }
           else
             arrive.Conn.join_early_held bR bM eR eM
               { self2 with recv := { self2.recv with next := i7, buffer := r } }
         ok (self3, count)) = ok (c_m, taken) ∧
      c_m = { c1 with
        ack_owed := c_m.ack_owed, cold_mask := c_m.cold_mask,
        recv := { c1.recv with next := c_m.recv.next, buffer := c_m.recv.buffer, early := c_m.recv.early } } ∧
      RingWf lwB c_m.recv.buffer ∧
      (lwB.view c_m.recv.buffer.storage).length = (lwB.view c1.recv.buffer.storage).length ∧
      (lwE.view c_m.recv.early.rows).length = (lwE.view c1.recv.early.rows).length ∧
      c1.recv.next.val ≤ c_m.recv.next.val ∧
      c_m.recv.next.val ≤ c1.recv.edge.val ∧
      RunsInv lwE c_m.recv.early c_m.recv.next.val
        (min c_m.recv.edge.val (c_m.recv.next.val + ((lwB.view c_m.recv.buffer.storage).length - c_m.recv.buffer.len.val))) ∧
      (c_m.cold_mask.val &&& conn.COLD_DEFERRED.val) = (c1.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      SackColdSync c_m ∧
      (c1.ack_owed = true → c_m.ack_owed = true) := by
  let hi1 := min c1.recv.edge.val
    (c1.recv.next.val + ((lwB.view c1.recv.buffer.storage).length - c1.recv.buffer.len.val))
  have hhi_le_edge : hi1 ≤ c1.recv.edge.val := Nat.min_le_left _ _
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
  by_cases he0 : c1.recv.early.len = 0#usize
  · simp only [he0, ↓reduceIte, hi5, Slice.index_SliceIndexRangeUsizeSliceInst, hsl, bind_ok]
    obtain ⟨n, r, hwr, hwf_r, hcap_r, hnv, -, hlen_r, -⟩ := ring_write_spec lwB c1.recv.buffer sl hwf1.wf_rx
    have hnv_eq : n.val = count.val := by rw [hnv, hsl_len']; omega
    obtain ⟨i7, hi7, hi7v⟩ := ok_of_spec
      (UScalar.add_spec (x := c1.recv.next) (y := UScalar.cast .U64 n)
        (by rw [u64_scalar_max_val, cast_usize_u64]; have := open_hi_u64 hwf1; rw [u64_max_val] at this; omega))
    simp only [hwr, lift, hi7, bind_ok, uncurry_apply_pair]
    have hinv_e : RunsInv lwE c1.recv.early i7.val
        (min c1.recv.edge.val (i7.val + ((lwB.view r.storage).length - r.len.val))) := by
      have hclr := runsInv_clear lwE c1.recv.early i7.val
        (min c1.recv.edge.val (i7.val + ((lwB.view r.storage).length - r.len.val)))
      have heq_e : ({ c1.recv.early with len := 0#usize } : assemble.Runs E) = c1.recv.early := by rw [← he0]
      rwa [heq_e] at hclr
    exact ⟨_, n, rfl, rfl, hwf_r, hcap_r, rfl, by rw [hi7v, cast_usize_u64]; omega,
      by rw [hi7v, cast_usize_u64]; have := hwf1.recv_nxt_edge; omega,
      hinv_e, rfl, hwf1.sack_sync, fun h => h⟩
  · simp only [he0, ↓reduceIte, hi5, Slice.index_SliceIndexRangeUsizeSliceInst, hsl, bind_ok]
    obtain ⟨s2, hs2, hs2eq, hwf_s2, hcap_s2, -, hlen_s2, -⟩ :=
      arrive_write_uncovered_spec lwB lwE c1 c1.recv.next sl c1.recv.next.val hi1
        hwf1.wf_rx hwf1.early_inv (Nat.le_refl _) (by omega)
        (by have := open_hi_u64 hwf1; omega)
    have hs2_nxt : s2.recv.next = c1.recv.next := by rw [hs2eq]
    have hs2_edge : s2.recv.edge = c1.recv.edge := by rw [hs2eq]
    have hs2_early : s2.recv.early = c1.recv.early := by rw [hs2eq]
    have hs2_cm : s2.cold_mask = c1.cold_mask := by rw [hs2eq]
    have hs2_sack : s2.sacked = c1.sacked := by rw [hs2eq]
    obtain ⟨r, hr, hr_st, -, hr_wf, hr_len⟩ := ring_extend_spec lwB s2.recv.buffer count hwf_s2
    obtain ⟨i7, hi7, hi7v⟩ := ok_of_spec
      (UScalar.add_spec (x := s2.recv.next) (y := UScalar.cast .U64 count)
        (by rw [u64_scalar_max_val, cast_usize_u64, hs2_nxt]; have := open_hi_u64 hwf1; rw [u64_max_val] at this; omega))
    have hi7v' : i7.val = c1.recv.next.val + count.val := by rw [hi7v, cast_usize_u64, hs2_nxt]
    have hcap_r : (lwB.view r.storage).length = (lwB.view c1.recv.buffer.storage).length := by
      rw [hr_st, hcap_s2]
    have hlen_r' : r.len.val = c1.recv.buffer.len.val + count.val := by
      rw [hr_len, hlen_s2]; omega
    have hs2'_hi : i7.val + ((lwB.view r.storage).length - r.len.val) =
        c1.recv.next.val + ((lwB.view c1.recv.buffer.storage).length - c1.recv.buffer.len.val) := by
      have := hwf1.wf_rx.2.1; omega
    have hs2'_le_hi : i7.val ≤ hi1 := by
      dsimp only [hi1]; have := hwf1.recv_nxt_edge; omega
    have hhi_rm' : hi1 - i7.val ≤ (lwB.view r.storage).length - r.len.val := by omega
    let s2' : conn.Conn B E := { s2 with recv := { s2.recv with next := i7, buffer := r } }
    obtain ⟨s3, hs3, hs3eq, hwf_s3, hst_s3, hinv_s3, hcapE_s3, hge_s3, hle_s3, hlen_s3, hdef_s3, hsync_s3⟩ :=
      arrive_join_early_held_tight_spec lwB lwE s2' c1.recv.next.val hi1
        hr_wf (by show RunsInv lwE s2.recv.early _ _; rw [hs2_early]; exact hwf1.early_inv)
        hs2'_le_hi hhi_rm'
    rw [hs2, bind_ok, hr, bind_ok, lift, bind_ok, hi7, bind_ok, arrive_has_spec, bind_ok]
    simp only [hno_fin, bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    rw [hs3, bind_ok]
    have hs3_cap : (lwB.view s3.recv.buffer.storage).length = (lwB.view c1.recv.buffer.storage).length := by
      rw [hst_s3, hcap_r]
    have hs3_edge : s3.recv.edge = c1.recv.edge := by rw [hs3eq]; exact hs2_edge
    have hs3_hi : min s3.recv.edge.val (s3.recv.next.val + ((lwB.view s3.recv.buffer.storage).length - s3.recv.buffer.len.val)) = hi1 := by
      have hs3_len_le : s3.recv.buffer.len.val ≤ (lwB.view s3.recv.buffer.storage).length := hwf_s3.2.1
      have hr_le : r.len.val ≤ (lwB.view r.storage).length := hr_wf.2.1
      have hge' : i7.val ≤ s3.recv.next.val := hge_s3
      have hlen' : s3.recv.buffer.len.val = r.len.val + (s3.recv.next.val - i7.val) := hlen_s3
      rw [hs3_cap] at hs3_len_le ⊢
      rw [hs3_edge]
      have h2 : s3.recv.next.val + ((lwB.view c1.recv.buffer.storage).length - s3.recv.buffer.len.val) =
          i7.val + ((lwB.view r.storage).length - r.len.val) := by omega
      rw [h2, hs2'_hi]
    refine ⟨s3, count, rfl, ?_, hwf_s3, hs3_cap, by rw [hcapE_s3]; show (lwE.view s2.recv.early.rows).length = _; rw [hs2_early],
      by have : i7.val ≤ s3.recv.next.val := hge_s3; omega,
      Nat.le_trans hle_s3 hhi_le_edge, by rw [hs3_hi]; exact hinv_s3,
      by rw [hdef_s3]; show (s2.cold_mask.val &&& _) = _; rw [hs2_cm],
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
    (hseg : seg.at.val + seg.text.val ≤ bytes.length) :
    ∃ c', arrive.Conn.arrive_text bR bM eR eM c seg bytes = ok c' ∧
      OpenArrivePost lwB lwE c c' ∧
      c'.now = c.now := by
  unfold arrive.Conn.arrive_text
  have hlim : seq.LIMIT.val = 4611686018427387904 := by unfold seq.LIMIT; decide
  have hnext_lt : c.recv.next.val < 2 ^ 62 := by have := hwf.recv_nxt_lim; omega
  obtain ⟨pos, hpos, hposv⟩ := ok_of_spec (lift_seq_spec c.recv.next seg.seq hnext_lt)
  have hskip_bound : c.recv.next.val - pos.val ≤ Usize.max := by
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
  have hskip_bound' : c.recv.next.val - text_pos.val ≤ Usize.max := by omega
  have hbody : ∀ (s : conn.State) (takes : Bool), s = c.state →
      ∃ c' : conn.Conn B E,
        (do
          let position ← seq.lift_seq c.recv.next seg.seq
          let b_syn ← arrive.has seg.flags arrive.SYN
          let i_syn ← lift (core.convert.num.FromU64Bool.from b_syn)
          let text_pos_ ← position + i_syn
          let b ← arrive.has seg.flags arrive.URG
          let self1 ←
            if (b && takes) && (¬ c.recv.fin) then
              arrive.Conn.note_urgent bR bM eR eM { c with state := s } seg c.recv.next
            else ok { c with state := s }
          let (self2, whole) ←
            if takes && (seg.text > 0#usize) then do
              let i1 ← conn.Conn.receive_window bR bM eR eM self1
              if i1 > 0#u64 then do
                let (whole1, self3) ← arrive.Conn.take_text bR bM eR eM self1 seg bytes text_pos_
                ok (self3, whole1)
              else ok (self1, false)
            else if takes then do
              let (b1, b2) ←
                if text_pos_ = self1.recv.next then ok (self1.ack_owed, true)
                else do
                  let b3 ← arrive.has seg.flags arrive.FIN
                  let b4 ← if b3 && (text_pos_ > self1.recv.next) then ok true else ok self1.ack_owed
                  ok (b4, false)
              ok ({ self1 with ack_owed := b1 }, b2)
            else ok (self1, true)
          let b1 ← arrive.has seg.flags arrive.FIN
          let self3 ←
            if b1 && whole then
              if self2.recv.fin || (self2.recv.next < self2.recv.edge) then
                arrive.Conn.arrive_fin bR bM eR eM self2
              else ok { self2 with ack_owed := true }
            else ok self2
          if self3.recv.next >= seq.LIMIT then arrive.Conn.reset bR bM eR eM self3
          else ok self3) = ok c' ∧
        OpenArrivePost lwB lwE c c' ∧
        c'.now = c.now := by
    intro s takes hs
    have heta : ({ c with state := s } : conn.Conn B E) = c := by rw [hs]
    rw [heta, hpos, bind_ok, arrive_has_spec, bind_ok, lift, bind_ok, htext_pos, bind_ok, arrive_has_spec, bind_ok]
    have hurg : ∃ c1,
        (if (((seg.flags &&& arrive.URG) != 0#u8) && takes) && decide (¬ c.recv.fin = true) then
           arrive.Conn.note_urgent bR bM eR eM c seg c.recv.next
         else ok c) = ok c1 ∧
        c1 = { c with recv := { c.recv with urgent := c1.recv.urgent },
                      reports := c1.reports, recv_cold := c1.recv_cold, cold_mask := c1.cold_mask } ∧
        (c1.cold_mask.val &&& conn.COLD_DEFERRED.val) = (c.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
        SackColdSync c1 ∧
        (c.reports.pending = true → c1.reports.pending = true) := by
      by_cases hu : ((((seg.flags &&& arrive.URG) != 0#u8) && takes) && decide (¬ c.recv.fin = true)) = true
      · simp only [hu, ↓reduceIte]
        obtain ⟨c1, hc1, hc1eq, hdef1, hsync1, hrep1⟩ :=
          arrive_note_urgent_sync_spec bR bM eR eM c seg c.recv.next
            (by have := hwf.wf_rx.1; have := hwf.wf_rx.2.1; omega) hnext_lt
        exact ⟨c1, hc1, hc1eq, hdef1, hsync1 hwf.sack_sync, hrep1⟩
      · simp only [hu, Bool.false_eq_true, ↓reduceIte]
        exact ⟨c, rfl, rfl, rfl, hwf.sack_sync, fun h => h⟩
    obtain ⟨c1, hc1, hc1eq, hdef1, hsync1, hrep1⟩ := hurg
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
    set hi1 := min c1.recv.edge.val
      (c1.recv.next.val + ((lwB.view c1.recv.buffer.storage).length - c1.recv.buffer.len.val))
    have hhi_le_edge : hi1 ≤ c1.recv.edge.val := Nat.min_le_left _ _
    have hhi_le_rm : hi1 ≤ c1.recv.next.val + ((lwB.view c1.recv.buffer.storage).length - c1.recv.buffer.len.val) :=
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
             if text_pos = c1.recv.next then ok (c1.ack_owed, true)
             else do
               let b3 ← arrive.has seg.flags arrive.FIN
               let b4 ← if b3 && (text_pos > c1.recv.next) then ok true else ok c1.ack_owed
               ok (b4, false)
           ok ({ c1 with ack_owed := b1 }, b2)
         else ok (c1, true)) = ok (c2, whole) ∧
        c2 = { c1 with
          ack_owed := c2.ack_owed, changed := c2.changed, cold_mask := c2.cold_mask,
          timers := c2.timers, recv_cold := c2.recv_cold,
          recv := { c1.recv with next := c2.recv.next, buffer := c2.recv.buffer,
                                 early := c2.recv.early, unacknowledged := c2.recv.unacknowledged } } ∧
        RingWf lwB c2.recv.buffer ∧
        (lwB.view c2.recv.buffer.storage).length = (lwB.view c1.recv.buffer.storage).length ∧
        (lwE.view c2.recv.early.rows).length = (lwE.view c1.recv.early.rows).length ∧
        c1.recv.next.val ≤ c2.recv.next.val ∧
        c2.recv.next.val ≤ c1.recv.edge.val ∧
        RunsInv lwE c2.recv.early c2.recv.next.val
          (min c2.recv.edge.val (c2.recv.next.val + ((lwB.view c2.recv.buffer.storage).length - c2.recv.buffer.len.val))) ∧
        (c2.cold_mask.val &&& conn.COLD_DEFERRED.val) = (c1.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
        SackColdSync c2 ∧
        (c1.ack_owed = true → c2.ack_owed = true) ∧
        (c2.timers.wake.val =
          min c2.timers.retransmit.val
            (min c2.timers.ack.val (min c2.timers.time_wait.val (min c2.timers.persist.val c2.timers.idle.val))) ∨
         c2.timers = c1.timers) := by
      by_cases ht : (takes && (seg.text > 0#usize)) = true
      · simp only [ht, ↓reduceIte]
        obtain ⟨rw0, hrw0, -⟩ := receive_window_spec bR bM eR eM c1
        rw [hrw0, bind_ok]
        by_cases hrw_pos : rw0 > 0#u64
        · simp only [hrw_pos, ↓reduceIte]
          unfold arrive.Conn.take_text
          by_cases hgt : text_pos > c1.recv.next
          · have hgtv : c1.recv.next.val < text_pos.val := hgt
            simp only [hgt, ↓reduceIte]
            obtain ⟨c2, hc2, hc2eq, hwf2, hcap2, hlen2, hinv2, hcapE2, hdef2, hsync2⟩ :=
              arrive_hold_early_min_sync_spec lwB lwE c1 seg.at seg.text bytes text_pos c1.recv.next.val hi1
                hwf1.wf_rx hwf1.early_inv hsync1 (Nat.le_of_lt hgtv) (Nat.le_of_lt hgtv)
                hseg (Nat.le_refl _) hhi_u64'
            simp only [hc2, bind_ok]
            have hhi2 : min c2.recv.edge.val (c2.recv.next.val + ((lwB.view c2.recv.buffer.storage).length - c2.recv.buffer.len.val)) = hi1 := by
              rw [hc2eq]; dsimp only; rw [hcap2, hlen2]
            refine ⟨c2, false, rfl, ?_, hwf2, hcap2, hcapE2, by rw [hc2eq], by rw [hc2eq]; exact hwf1.recv_nxt_edge,
              by rw [hhi2, hc2eq]; exact hinv2, hdef2, hsync2, fun _ => by rw [hc2eq], Or.inr (by rw [hc2eq])⟩
            rw [hc2eq]
          · have hle : text_pos.val ≤ c1.recv.next.val := by have : ¬ c1.recv.next.val < text_pos.val := hgt; omega
            simp only [hgt, ↓reduceIte]
            obtain ⟨diff, hdiff, hdiffv, -⟩ := ok_of_spec (UScalar.sub_spec (x := c1.recv.next) (y := text_pos) hle)
            rw [hdiff, bind_ok, lift, bind_ok]
            set skip := UScalar.cast .Usize diff
            have hskipv : skip.val = c1.recv.next.val - text_pos.val := by
              rw [cast_u64_usize diff (by rw [hdiffv, hc1eq]; exact hskip_bound'), hdiffv]
            by_cases hsk : skip >= seg.text
            · simp only [hsk, ↓reduceIte, bind_ok]
              exact ⟨{ c1 with ack_owed := true }, decide (skip = seg.text), rfl, rfl,
                hwf1.wf_rx, rfl, rfl, Nat.le_refl _, hwf1.recv_nxt_edge, hwf1.early_inv,
                rfl, hsync1, fun _ => rfl, Or.inr rfl⟩
            · have hsk_lt : skip.val < seg.text.val := by have : ¬ seg.text.val ≤ skip.val := hsk; omega
              simp only [hsk, ↓reduceIte]
              obtain ⟨rwin, hrwin, hrwinv⟩ := receive_window_spec bR bM eR eM c1
              obtain ⟨off, hoff, hoffv, -⟩ := ok_of_spec (UScalar.sub_spec (x := seg.text) (y := skip) (by omega))
              obtain ⟨i2, hi2, hi2v⟩ := min64_spec (UScalar.cast .U64 off) rwin
              obtain ⟨rm, hrm, hrmv⟩ := conn_room_spec eR eM lwB c1 hwf1.wf_rx
              obtain ⟨i4, hi4, hi4v⟩ := min64_spec i2 rm
              have hcnt_le_rm : i4.val ≤ (lwB.view c1.recv.buffer.storage).length - c1.recv.buffer.len.val := by
                rw [hi4v, hrmv]; exact Nat.min_le_right _ _
              have hcnt_le_win : i4.val ≤ c1.recv.edge.val - c1.recv.next.val := by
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
                · right; rw [hw]; dsimp only; rw [hcmeq]
        · simp only [hrw_pos, ↓reduceIte]
          exact ⟨c1, false, rfl, rfl, hwf1.wf_rx, rfl, rfl, Nat.le_refl _, hwf1.recv_nxt_edge,
            hwf1.early_inv, rfl, hsync1, fun h => h, Or.inr rfl⟩
      · simp only [ht, Bool.false_eq_true, ↓reduceIte]
        by_cases htk : takes = true
        · simp only [htk, ↓reduceIte]
          by_cases hpeq : text_pos = c1.recv.next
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
    have hc2_st : c2.state = c.state := by rw [hc2eq, hc1eq]
    have hc2_tx : c2.send.buffer = c.send.buffer := by rw [hc2eq, hc1eq]
    have hc2_sacked : c2.sacked = c.sacked := by rw [hc2eq, hc1eq]
    have hc2_rtt : c2.rtt_config = c.rtt_config ∧ c2.rtt = c.rtt := by rw [hc2eq, hc1eq]; exact ⟨rfl, rfl⟩
    have hc2_gen : c2.generation = c.generation ∧ c2.ends = c.ends ∧ c2.now = c.now := by
      rw [hc2eq, hc1eq]; exact ⟨rfl, rfl, rfl⟩
    by_cases hlim_c : c2.recv.next >= seq.LIMIT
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
    · have hlt_lim : c2.recv.next.val < seq.LIMIT.val := by have : ¬ seq.LIMIT.val ≤ c2.recv.next.val := hlim_c; omega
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
          tx_cache := by unfold TxChecksumAndMtuOk; rw [hc2eq]; exact hwf1.tx_cache }
      refine ⟨c2, rfl, ⟨by rw [hc2_tx]; exact hwf.wf_tx, hwf2, by rw [hc2_tx], by rw [hcap2, hc1eq],
        by rw [hcapE2, hc1eq], by rw [hc2_sacked], hsync2, hopen2.rtt_cfg, hopen2.rtt_b,
        hc2_gen.1, hc2_gen.2.1, fun h => by rw [hc2eq]; exact hrep1 h,
        Or.inr ⟨hopen2, by rw [hdef2, hdef1], fun h => hack2 (by rw [hc1eq]; exact h), ?_⟩⟩,
        hc2_gen.2.2⟩
      rcases hwake2 with hw | hw
      · exact Or.inl hw
      · exact Or.inr (by rw [hw, hc1eq])
  cases hst : c.state with
  | Established | FinWait1 | FinWait2 | CloseWait =>
    rw [bind_ok, uncurry_apply_pair]; exact hbody _ _ hst.symm
  | Closed | Listen | SynSent | SynReceived | Closing | LastAck | TimeWait =>
    exact absurd hwf.open_state (by simp [IsOpenDataState, hst])

/-- `arrive.Conn.ingest_sack_blocks` preserving `SackBoardInv`, `COLD_DEFERRED`, and `SackColdSync`. -/
theorem arrive_ingest_sack_sync_spec {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sack_len : U8)
    (hinv : SackBoardInv lwE c)
    (huna_lt : c.send.una.val < 2 ^ 62) :
    ∃ c', arrive.Conn.ingest_sack_blocks bR bM eR eM c sack sack_len = ok c' ∧
      c' = { c with sacked := c'.sacked, cold_mask := c'.cold_mask } ∧
      SackBoardInv lwE c' ∧
      (lwE.view c'.sacked.rows).length = (lwE.view c.sacked.rows).length ∧
      (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) = (c.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      SackColdSync c' := by
  obtain ⟨c', hc', hc'eq, hinv', hcap', hdef'⟩ := arrive_ingest_sack_spec lwE c sack sack_len hinv huna_lt
  refine ⟨c', hc', hc'eq, hinv', hcap', hdef', ?_⟩
  unfold arrive.Conn.ingest_sack_blocks at hc'
  simp only [lift, bind_ok] at hc'
  obtain ⟨_, _, hc'⟩ := bind_ok_inv hc'
  obtain ⟨c1, _, hc'⟩ := bind_ok_inv hc'
  obtain ⟨c2, hc2, -, -, hsync2⟩ := refresh_cold_mask_sack_sync_spec bR bM eR eM c1
  rw [hc2] at hc'; obtain rfl := ok_inj hc'; exact hsync2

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
    cases hst : c.state <;> simp [IsOpenDataState, hst] at hos ⊢
  rw [hnow', bind_ok, htw_due, bind_ok, seq_reached_spec, bind_ok]
  by_cases hw : ((c.timers.wake <= now) && (c.timers.wake < seq.FAR)) = true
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
        obtain ⟨hc1eq, -, -, -, -, -⟩ := hcl_f rfl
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
            tx_cache := by unfold TxChecksumAndMtuOk; rw [hc1eq]; exact hwf.tx_cache }
        have hstep_ret : ∃ c2,
            (if ((c1.timers.retransmit <= now) && (c1.timers.retransmit < seq.FAR)) = true then
              if c1.send.max > c1.send.una then
                output.Conn.retransmit_timeout bR bM eR eM c1 now
              else
                conn.Conn.refresh_cold_mask bR bM eR eM
                  { c1 with timers := { c1.timers with retransmit := seq.FAR },
                            ecn := { c1.ecn with timer_hold := false } }
             else ok c1) = ok c2 ∧
            RingWf lwB c2.send.buffer ∧ RingWf lwB c2.recv.buffer ∧
            (lwB.view c2.send.buffer.storage).length = (lwB.view c.send.buffer.storage).length ∧
            (lwB.view c2.recv.buffer.storage).length = (lwB.view c.recv.buffer.storage).length ∧
            (lwE.view c2.recv.early.rows).length = (lwE.view c.recv.early.rows).length ∧
            (lwE.view c2.sacked.rows).length = (lwE.view c.sacked.rows).length ∧
            SackColdSync c2 ∧
            (RttProofs.config c2.rtt_config).Valid ∧ (RttProofs.tcp c2.rtt).Bounded ∧
            c2.generation = c.generation ∧ c2.ends = c.ends ∧
            (c.reports.pending = true → c2.reports.pending = true) ∧
            (c2.state = .Closed ∨
              (OpenRowWf lwB lwE c2 ∧
               (c2.cold_mask.val &&& conn.COLD_DEFERRED.val) = (c.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
               (c.ack_owed = true → c2.ack_owed = true))) ∧
            c2.now.val = max now.val c.now.val := by
          by_cases hr : ((c1.timers.retransmit <= now) && (c1.timers.retransmit < seq.FAR)) = true
          · simp only [hr, ↓reduceIte]
            by_cases hgt : c1.send.max > c1.send.una
            · have hgtv : c1.send.una.val < c1.send.max.val := hgt
              simp only [hgt, ↓reduceIte]
              obtain ⟨c2, hc2, htx2, hrx2, htxst, hrxst, hest, hsst, hsack0, hrttc2, hrttb2,
                hgen2, hends2, hnow2, hdisj⟩ :=
                output_retransmit_timeout_spec lwB lwE c1 now (open_ne_synr hwf1.open_state)
                  hwf1.wf_tx hwf1.wf_rx hwf1.cong_wf.1 hwf1.rtt_cfg hwf1.rtt_b
              refine ⟨c2, hc2, htx2, hrx2, by rw [htxst, hc1eq], by rw [hrxst, hc1eq],
                by rw [hest, hc1eq], by rw [hsst, hc1eq], fun _ => hsack0, hrttc2, hrttb2,
                by rw [hgen2, hc1eq], by rw [hends2, hc1eq], ?_, ?_,
                by rw [hnow2, hc1eq]; exact hnow'v⟩
              · rcases hdisj with ⟨-, hrep_cl⟩ | ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hrep2, -⟩
                · intro _; exact hrep_cl
                · intro h; exact hrep2 (by rw [hc1eq]; exact h)
              · rcases hdisj with ⟨hcl, -⟩ | ⟨hst2, hiss2, huna2, hmax2, hwin2, hmaxw2, hbuf2, hfin2, hrecv2,
                  hag2, -, hack2, -, -, -, -, -, -, -, htxb2, htxm2, hdef2, -, hm2, hrec2, -, -, -, -, -, hnxt2⟩
                · exact Or.inl hcl
                · have hwf2 : OpenRowWf lwB lwE c2 :=
                    { open_state := by rw [hst2]; exact hwf1.open_state
                      wf_tx := htx2
                      wf_rx := hrx2
                      sack_inv := sackBoardInv_of_empty lwE c2 hsack0
                      sack_sync := fun _ => hsack0
                      early_inv := by rw [hrecv2]; exact hwf1.early_inv
                      send_cycle := by rw [hiss2]; exact hwf1.send_cycle
                      send_iss_una := by rw [hiss2, huna2]; exact hwf1.send_iss_una
                      send_una_nxt := by rw [huna2, hnxt2]
                      send_nxt_max := by rw [hnxt2, hmax2]; exact Nat.le_of_lt hgtv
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
                          (fun h => by rw [h]; have := hwf1.send_cycle; have := hwf1.send_iss_una; omega),
                        hrec2.elim (fun h => by rw [h]; exact hwf1.cong_wf.2.2)
                          (fun h => by rw [h]; have := hwf1.send_max_lim; omega)⟩
                      tx_cache := by unfold TxChecksumAndMtuOk; rw [hends2, htxb2, htxm2]; exact hwf1.tx_cache }
                  exact Or.inr ⟨hwf2, by rw [hdef2, hc1eq], fun h => by rw [hack2, hc1eq]; exact h⟩
            · simp only [hgt, ↓reduceIte]
              obtain ⟨c2, hc2, hc2eq, hdef2, hsync2⟩ := refresh_cold_mask_sack_sync_spec bR bM eR eM
                { c1 with timers := { c1.timers with retransmit := seq.FAR },
                          ecn := { c1.ecn with timer_hold := false } }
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
                  tx_cache := by unfold TxChecksumAndMtuOk; rw [hc2eq]; exact hwf1.tx_cache }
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
        set ack_due := (c2.timers.ack <= now) && (c2.timers.ack < seq.FAR)
        set b5 := if ack_due = true then true else c2.ack_owed
        set i1 := if ack_due = true then seq.FAR else c2.timers.ack
        have hack_step : (if ack_due = true then ok (true, seq.FAR) else ok (c2.ack_owed, c2.timers.ack)) = ok (b5, i1) := by
          by_cases ha : ack_due = true <;> simp only [ha, Bool.false_eq_true, ↓reduceIte, b5, i1]
        obtain ⟨uns2, huns2, -⟩ := conn_unsent_spec bR bM eR eM { c2 with ack_owed := b5, timers := { c2.timers with ack := i1 } }
        simp only [hack_step, bind_ok, uncurry_apply_pair]
        rw [huns2, bind_ok]
        have hfin_st : ∀ (s : conn.State) (b6 : Bool), s = c2.state →
            ∃ c', (do
              let i3 ←
                if ((c2.timers.persist <= now) && (c2.timers.persist < seq.FAR)) &&
                    (((uns2 = 0#u64) || (c2.send.next != c2.send.una)) || b6)
                then ok seq.FAR else ok c2.timers.persist
              let t ← conn.Timers.settle { c2.timers with persist := i3, ack := i1 }
              ok { c2 with state := s, ack_owed := b5, timers := t }) = ok c' ∧
            OpenArrivePost lwB lwE c c' ∧ c'.now.val = max now.val c.now.val := by
          intro s b6 hs; subst hs
          set pers_due := ((c2.timers.persist <= now) && (c2.timers.persist < seq.FAR)) &&
            (((uns2 = 0#u64) || (c2.send.next != c2.send.una)) || b6)
          set i3 := if pers_due = true then seq.FAR else c2.timers.persist
          have hpers_step : (if pers_due = true then ok seq.FAR else ok c2.timers.persist) = ok i3 := by
            by_cases hp : pers_due = true <;> simp only [hp, Bool.false_eq_true, ↓reduceIte, i3]
          obtain ⟨t', ht', ht'eq, hwake'⟩ := timers_settle_spec { c2.timers with persist := i3, ack := i1 }
          rw [hpers_step, bind_ok, ht', bind_ok]
          refine ⟨{ c2 with ack_owed := b5, timers := t' }, rfl,
            ⟨htx2, hrx2, htxc, hrxc, hec, hsc, hsync2, hrttc2, hrttb2, hgen2, hends2, hrep2, ?_⟩, hnow2⟩
          rcases hdisj2 with hcl2 | ⟨hwf2, hdef2, hack2⟩
          · exact Or.inl hcl2
          · refine Or.inr ⟨openRowWf_with_meta hwf2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,
              hdef2, fun h => by dsimp only [b5]; split <;> [rfl; exact hack2 h], Or.inl ?_⟩
            show t'.wake.val = min t'.retransmit.val (min t'.ack.val (min t'.time_wait.val (min t'.persist.val t'.idle.val)))
            rw [ht'eq]; exact hwake'
        cases hst2 : c2.state <;> simp only [bind_ok, uncurry_apply_pair] <;> exact hfin_st _ _ hst2.symm
  · simp only [hw, Bool.false_eq_true, ↓reduceIte]
    exact ⟨{ c with now := now' }, rfl,
      ⟨hwf.wf_tx, hwf.wf_rx, rfl, rfl, rfl, rfl, hwf.sack_sync, hwf.rtt_cfg, hwf.rtt_b,
       rfl, rfl, fun h => h,
       Or.inr ⟨openRowWf_with_meta hwf rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,
         rfl, fun h => h, Or.inr rfl⟩⟩, hnow'v⟩

/-! ## `arrive.Conn.arrive_ack` (for `IsOpenDataState` rows) -/

private def ArriveAckOpenPost {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful bR bM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (st : arrive.Step) (c' : conn.Conn B E) : Prop :=
  (st = .Go ∨ st = .Drop) ∧
  OpenRowWf lwB lwE c' ∧
  (lwB.view c'.send.buffer.storage).length = (lwB.view c.send.buffer.storage).length ∧
  (lwB.view c'.recv.buffer.storage).length = (lwB.view c.recv.buffer.storage).length ∧
  (lwE.view c'.recv.early.rows).length = (lwE.view c.recv.early.rows).length ∧
  (lwE.view c'.sacked.rows).length = (lwE.view c.sacked.rows).length ∧
  c'.recv = c.recv ∧
  c'.agreed = c.agreed ∧
  c'.reset = c.reset ∧
  c'.owes = c.owes ∧
  c'.generation = c.generation ∧
  c'.ends = c.ends ∧
  c'.now = c.now ∧
  c'.reports = c.reports ∧
  c'.ts_recent = c.ts_recent ∧
  c'.last_ack_sent = c.last_ack_sent ∧
  (c'.state = c.state ∨ (c.state = .FinWait1 ∧ c'.state = .FinWait2)) ∧
  (c.ack_owed = true → c'.ack_owed = true) ∧
  (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) =
    (c.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
  c'.timers.ack = c.timers.ack ∧
  c'.timers.time_wait = c.timers.time_wait ∧
  c'.timers.persist = c.timers.persist ∧
  (c'.timers.wake.val =
    min c'.timers.retransmit.val
      (min c'.timers.ack.val
        (min c'.timers.time_wait.val (min c'.timers.persist.val c'.timers.idle.val))) ∨
   c'.timers = c.timers)

theorem sackColdSync_of_coldMaskSound {B E : Type} {c : conn.Conn B E}
    (hcm : ColdMaskSound c) : SackColdSync c := by
  intro hz
  by_cases h0 : c.sacked.len.val = 0
  · exact UScalar.eq_of_val_eq h0
  · exfalso
    have hpos : 0 < c.sacked.len.val := Nat.pos_of_ne_zero h0
    have hrx : coldRx c = true := by unfold coldRx; simp [hpos]
    have hval0 : (c.cold_mask.val &&& conn.COLD_RX.val) = 0 := by
      have h0u8 : (0#u8).val = 0 := rfl
      have := congrArg UScalar.val hz; simpa only [UScalar.val_and, h0u8] using this
    exact hcm.2 hrx hval0

/-- `take_window` on an open row: the result differs from the input only in
SND.WND, SND.WL1, SND.WL2 and the fields `zwp_acked` sets, keeps SND.WND within
2^30, and either differs only in the window fields or (the shrink left SND.WND
zero and `zwp_acked` ran) keeps the deferred cold bits and is `ColdMaskSound`. -/
private theorem take_window_open_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (pos una ack w : U64) (hua : una.val ≤ ack.val)
    (hw : w.val ≤ 1073741824) (hcw : c.send.window.val ≤ 1073741824) :
    ∃ c3, arrive.Conn.take_window bR bM eR eM c pos una ack w = ok c3 ∧
      c3 = { c with
        send := { c.send with window := c3.send.window, wl1 := c3.send.wl1, wl2 := c3.send.wl2 }
        cold_mask := c3.cold_mask, probe_answered := c3.probe_answered,
        outstanding_since := c3.outstanding_since, retrans := c3.retrans } ∧
      c3.send.window.val ≤ 1073741824 ∧
      (c3 = { c with send := { c.send with window := c3.send.window, wl1 := c3.send.wl1, wl2 := c3.send.wl2 } } ∨
       (c3.send.window = 0#u64 ∧
        (c3.cold_mask.val &&& conn.COLD_DEFERRED.val) = (c.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
        ColdMaskSound c3)) := by
  obtain ⟨c1, hc1, hc1eq⟩ := TcpLayerTopCloseArriveAckSpec.update_window_scaled_spec bR bM eR eM c pos ack w
  obtain ⟨hkept, hshr⟩ := TcpLayerTopCloseArriveAckSpec.take_window_spec bR bM eR eM c c1 pos una ack w hua hc1
  dsimp only at hc1eq
  by_cases hnew : (TcpProtoSpec.lt32 (UInt32.ofNat c.send.wl1.val) (UInt32.ofNat pos.val) ||
      (decide (UInt32.ofNat c.send.wl1.val = UInt32.ofNat pos.val) &&
        TcpProtoSpec.le32 (UInt32.ofNat c.send.wl2.val) (UInt32.ofNat ack.val))) = true
  · simp only [hnew, ↓reduceIte] at hc1eq
    subst c1
    exact ⟨_, hkept ⟨rfl, rfl⟩, rfl, hw, Or.inl rfl⟩
  · simp only [hnew, Bool.false_eq_true, ↓reduceIte] at hc1eq
    subst c1
    by_cases hk : c.send.wl1 = pos ∧ c.send.wl2 = ack
    · exact ⟨c, hkept hk, rfl, hcw, Or.inl rfl⟩
    · obtain ⟨wv, hwv, hnz, hz⟩ := hshr hk
      by_cases hw0 : wv.val = 0
      · obtain ⟨c3, hc3, hc3eq, hdef, -, hcms⟩ :=
          alive_zwp_acked_spec bR bM eR eM { c with send := { c.send with window := wv } }
        have hs : c3.send = { c.send with window := wv } := by rw [hc3eq]
        refine ⟨c3, (hz hw0).trans hc3, ?_, by rw [hs]; show wv.val ≤ 1073741824; omega,
          Or.inr ⟨by rw [hs]; exact UScalar.eq_of_val_eq (by rw [hw0]; rfl), hdef, hcms⟩⟩
        conv_lhs => rw [hc3eq]
        rw [hs]
      · exact ⟨_, hnz hw0, rfl, by show wv.val ≤ 1073741824; omega, Or.inl rfl⟩

private theorem arrive_ack_after_step2_spec {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful bR bM) (lwE : PoolProofs.Lawful eR eM)
    (c c2 : conn.Conn B E) (seg : arrive.Seg) (ack mw una0 off : U64)
    (hwf : OpenRowWf lwB lwE c)
    (hmw_lt : mw.val ≤ 1073725440) (hoff : off.val ≤ 1073741824)
    (hwf_tx2 : RingWf lwB c2.send.buffer)
    (hst_tx2 : (lwB.view c2.send.buffer.storage).length = (lwB.view c.send.buffer.storage).length)
    (hinv2 : SackBoardInv lwE c2)
    (hcap2 : (lwE.view c2.sacked.rows).length = (lwE.view c.sacked.rows).length)
    (hsync2 : SackColdSync c2)
    (hiss2 : c2.send.iss = c.send.iss) (huna2 : c.send.una.val ≤ c2.send.una.val)
    (hunanxt2 : c2.send.una.val ≤ c2.send.next.val) (hnxtmax2 : c2.send.next.val ≤ c2.send.max.val)
    (hmax2 : c2.send.max = c.send.max) (hwin2 : c2.send.window = c.send.window)
    (hmw2 : c2.send.max_window = mw) (_hfin2 : c2.send.fin = c.send.fin)
    (hrecv2 : c2.recv = c.recv) (hag2 : c2.agreed = c.agreed) (hst2 : c2.state = c.state)
    (hrst2 : c2.reset = c.reset) (howes2 : c2.owes = c.owes) (hacko2 : c2.ack_owed = c.ack_owed)
    (hgen2 : c2.generation = c.generation) (hends2 : c2.ends = c.ends) (hnow2 : c2.now = c.now)
    (hrep2 : c2.reports = c.reports) (htsr2 : c2.ts_recent = c.ts_recent) (hlas2 : c2.last_ack_sent = c.last_ack_sent)
    (hrttcfg2 : c2.rtt_config = c.rtt_config) (hrttb2 : (RttProofs.tcp c2.rtt).Bounded)
    (hcg2 : CongestionWf c2.congestion c2.cc.cubic) (htxc2 : TxChecksumAndMtuOk c2)
    (hdef2 : (c2.cold_mask.val &&& conn.COLD_DEFERRED.val) = (c.cold_mask.val &&& conn.COLD_DEFERRED.val))
    (hacktm2 : c2.timers.ack = c.timers.ack) (htwtm2 : c2.timers.time_wait = c.timers.time_wait)
    (hpertm2 : c2.timers.persist = c.timers.persist) (_hidletm2 : c2.timers.idle = c.timers.idle)
    (hwaketm2 : c2.timers.wake.val =
      min c2.timers.retransmit.val
        (min c2.timers.ack.val (min c2.timers.time_wait.val (min c2.timers.persist.val c2.timers.idle.val))) ∨
      c2.timers = c.timers) :
    ∃ st c',
      (do
        let self4 ←
          if (una0 <= ack) && (ack <= c2.send.max) then do
            let i2 ← seq.lift_seq c2.recv.next seg.seq
            arrive.Conn.take_window bR bM eR eM
              { c2 with has_rx_ack_window := true, last_rx_ack_window := seg.window } i2 una0 ack off
          else ok { c2 with has_rx_ack_window := true, last_rx_ack_window := seg.window }
        let self5 ←
          if (c2.send.window = 0#u64) || (self4.send.window = 0#u64) then
            alive.Conn.zwp_acked bR bM eR eM self4
          else ok self4
        let b5 ← alive.Conn.idle_on bR bM eR eM self5
        let self6 ← if b5 then alive.Conn.arm_idle bR bM eR eM self5 else ok self5
        arrive.Conn.after_ack bR bM eR eM self6) = ok (st, c') ∧
      ArriveAckOpenPost lwB lwE c st c' := by
  have hlim : seq.LIMIT.val = 4611686018427387904 := by unfold seq.LIMIT; decide
  have hnext_lt : c.recv.next.val < 2 ^ 62 := by have := hwf.recv_nxt_lim; omega
  set c2w : conn.Conn B E := { c2 with has_rx_ack_window := true, last_rx_ack_window := seg.window }
  have hstep3 : ∃ c3,
      (if (una0 <= ack) && (ack <= c2.send.max) then do
         let i2 ← seq.lift_seq c2.recv.next seg.seq
         arrive.Conn.take_window bR bM eR eM c2w i2 una0 ack off
       else ok c2w) = ok c3 ∧
      c3 = { c2w with
        send := { c2w.send with window := c3.send.window, wl1 := c3.send.wl1, wl2 := c3.send.wl2 }
        cold_mask := c3.cold_mask, probe_answered := c3.probe_answered,
        outstanding_since := c3.outstanding_since, retrans := c3.retrans } ∧
      c3.send.window.val ≤ 1073741824 ∧
      (c3 = { c2w with send := { c2w.send with window := c3.send.window, wl1 := c3.send.wl1, wl2 := c3.send.wl2 } } ∨
       (c3.send.window = 0#u64 ∧
        (c3.cold_mask.val &&& conn.COLD_DEFERRED.val) = (c2w.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
        ColdMaskSound c3)) := by
    by_cases huw : ((una0 <= ack) && (ack <= c2.send.max)) = true
    · simp only [huw, ↓reduceIte]
      have hua : una0.val ≤ ack.val := by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at huw; exact huw.1
      obtain ⟨pos, hpos, -⟩ := ok_of_spec (lift_seq_spec c2.recv.next seg.seq (by rw [hrecv2]; exact hnext_lt))
      obtain ⟨c3, hc3, hc3eq, hwin3, hcase⟩ :=
        take_window_open_spec bR bM eR eM c2w pos una0 ack off hua hoff
          (by dsimp only [c2w]; rw [hwin2]; exact hwf.send_win)
      rw [hpos, bind_ok, hc3]
      exact ⟨c3, rfl, hc3eq, hwin3, hcase⟩
    · simp only [huw, Bool.false_eq_true, ↓reduceIte]
      exact ⟨c2w, rfl, rfl, by dsimp only [c2w]; rw [hwin2]; exact hwf.send_win, Or.inl rfl⟩
  obtain ⟨c3, hc3, hc3eq, hwin3, hc3case⟩ := hstep3
  rw [hc3, bind_ok]
  have hstep_zwp : ∃ c3z,
      (if (c2.send.window = 0#u64) || (c3.send.window = 0#u64) then
         alive.Conn.zwp_acked bR bM eR eM c3
       else ok c3) = ok c3z ∧
      c3z = { c3 with
        cold_mask := c3z.cold_mask, probe_answered := c3z.probe_answered,
        outstanding_since := c3z.outstanding_since, retrans := c3z.retrans } ∧
      (c3z.cold_mask.val &&& conn.COLD_DEFERRED.val) = (c.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      SackColdSync c3z := by
    have hdef3 : (c3.cold_mask.val &&& conn.COLD_DEFERRED.val) =
        (c.cold_mask.val &&& conn.COLD_DEFERRED.val) := by
      rcases hc3case with h | ⟨-, h, -⟩
      · rw [h]; exact hdef2
      · exact h.trans hdef2
    by_cases hz : ((c2.send.window = 0#u64) || (c3.send.window = 0#u64)) = true
    · simp only [hz, ↓reduceIte]
      obtain ⟨c3z, hc3z, hc3zeq, hdefz, -, hcmz⟩ := alive_zwp_acked_spec bR bM eR eM c3
      exact ⟨c3z, hc3z, hc3zeq, by rw [hdefz]; exact hdef3, sackColdSync_of_coldMaskSound hcmz⟩
    · simp only [hz, Bool.false_eq_true, ↓reduceIte]
      have hw3 : c3.send.window ≠ 0#u64 := by
        simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hz; exact hz.2
      rcases hc3case with h | ⟨h0, -⟩
      · exact ⟨c3, rfl, rfl, hdef3, fun hz0 => by rw [h] at hz0 ⊢; exact hsync2 hz0⟩
      · exact absurd h0 hw3
  obtain ⟨c3z, hc3z, hc3zeq, hdef3z, hsync3z⟩ := hstep_zwp
  rw [hc3z, bind_ok, alive_idle_on_spec, bind_ok]
  have hafter_c4 : ∀ (c4 : conn.Conn B E),
      c4 = { c3z with timers := c4.timers, keep_alive_at := c4.keep_alive_at, user_timeout_at := c4.user_timeout_at } →
      c4.timers.ack = c.timers.ack → c4.timers.time_wait = c.timers.time_wait →
      c4.timers.persist = c.timers.persist →
      (c4.timers.wake.val =
        min c4.timers.retransmit.val
          (min c4.timers.ack.val (min c4.timers.time_wait.val (min c4.timers.persist.val c4.timers.idle.val))) ∨
       c4.timers = c.timers) →
      ∃ st c', arrive.Conn.after_ack bR bM eR eM c4 = ok (st, c') ∧ ArriveAckOpenPost lwB lwE c st c' := by
    intro c4 hc4eq hacktm4 htwtm4 hpertm4 hwaketm4
    have hc4_st : c4.state = c.state := by rw [hc4eq, hc3zeq, hc3eq]; exact hst2
    have hstep5 : ∃ c5, arrive.Conn.after_ack bR bM eR eM c4 = ok (.Go, c5) ∧
        c5 = { c4 with state := c5.state, changed := c5.changed, timers := c5.timers,
                       keep_alive_at := c5.keep_alive_at, user_timeout_at := c5.user_timeout_at } ∧
        (c5.state = c.state ∨ (c.state = .FinWait1 ∧ c5.state = .FinWait2)) ∧
        c5.timers.ack = c.timers.ack ∧ c5.timers.time_wait = c.timers.time_wait ∧
        c5.timers.persist = c.timers.persist ∧
        (c5.timers.wake.val =
          min c5.timers.retransmit.val
            (min c5.timers.ack.val (min c5.timers.time_wait.val (min c5.timers.persist.val c5.timers.idle.val))) ∨
         c5.timers = c.timers) := by
      unfold arrive.Conn.after_ack
      cases hfin : c4.send.fin with
      | None =>
        simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
        have he : ({ c4 with send := { c4.send with fin := .None } } : conn.Conn B E) = c4 := by rw [← hfin]
        rw [he]
        exact ⟨c4, rfl, rfl, Or.inl hc4_st, hacktm4, htwtm4, hpertm4, hwaketm4⟩
      | Queued =>
        simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
        have he : ({ c4 with send := { c4.send with fin := .Queued } } : conn.Conn B E) = c4 := by rw [← hfin]
        rw [he]
        exact ⟨c4, rfl, rfl, Or.inl hc4_st, hacktm4, htwtm4, hpertm4, hwaketm4⟩
      | Sent at_ =>
        simp only [bind_ok, uncurry_apply_pair]
        have he : ({ c4 with send := { c4.send with fin := .Sent at_ } } : conn.Conn B E) = c4 := by rw [← hfin]
        by_cases hgt : c4.send.una > at_
        · simp only [hgt, ↓reduceIte]
          cases hs4 : c4.state with
          | Established | FinWait2 | CloseWait =>
            dsimp only
            rw [← hs4, he]
            exact ⟨c4, rfl, rfl, Or.inl hc4_st, hacktm4, htwtm4, hpertm4, hwaketm4⟩
          | FinWait1 =>
            have hc_fw1 : c.state = .FinWait1 := hc4_st.symm.trans hs4
            rw [alive_idle_on_spec, bind_ok]
            cases hi4' : c4.idle with
            | Off =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              refine ⟨_, rfl, ?_, Or.inr ⟨hc_fw1, rfl⟩, hacktm4, htwtm4, hpertm4, hwaketm4⟩
              rw [← hfin, ← hi4']
            | On =>
              simp only [↓reduceIte]
              obtain ⟨t5, ka5, ut5, harm5, hrt5, hack5, htw5, hper5, -, hwake5, -, -⟩ :=
                alive_arm_idle_spec bR bM eR eM
                  { c4 with state := .FinWait2, send := { c4.send with fin := .Sent at_ } }
              rw [← hi4', harm5, bind_ok]
              refine ⟨_, rfl, ?_, Or.inr ⟨hc_fw1, rfl⟩, by rw [hack5]; exact hacktm4,
                by rw [htw5]; exact htwtm4, by rw [hper5]; exact hpertm4,
                Or.inl (by show t5.wake.val = _; rw [hrt5, hack5, htw5, hper5]; exact hwake5)⟩
              rw [← hfin]
          | Closed | Listen | SynSent | SynReceived | Closing | LastAck | TimeWait =>
            have ho := hwf.open_state; rw [← hc4_st, hs4] at ho; simp [IsOpenDataState] at ho
        · simp only [hgt, ↓reduceIte, he]
          exact ⟨c4, rfl, rfl, Or.inl hc4_st, hacktm4, htwtm4, hpertm4, hwaketm4⟩
    obtain ⟨c5, hc5, hc5eq, hst5, hacktm5, htwtm5, hpertm5, hwaketm5⟩ := hstep5
    have hopen5 : IsOpenDataState c5.state := by
      rcases hst5 with h | ⟨_, h⟩
      · rw [h]; exact hwf.open_state
      · rw [h]; trivial
    have hsend_same : c5.send = c3.send := by rw [hc5eq, hc4eq, hc3zeq]
    have hsend_buf : c5.send.buffer = c2.send.buffer := by rw [hsend_same, hc3eq]
    refine ⟨.Go, c5, hc5, Or.inl rfl, ?_, by rw [hsend_buf]; exact hst_tx2,
      by rw [hc5eq, hc4eq, hc3zeq, hc3eq, hrecv2], by rw [hc5eq, hc4eq, hc3zeq, hc3eq, hrecv2],
      by rw [hc5eq, hc4eq, hc3zeq, hc3eq]; exact hcap2,
      by rw [hc5eq, hc4eq, hc3zeq, hc3eq]; exact hrecv2, by rw [hc5eq, hc4eq, hc3zeq, hc3eq]; exact hag2,
      by rw [hc5eq, hc4eq, hc3zeq, hc3eq]; exact hrst2, by rw [hc5eq, hc4eq, hc3zeq, hc3eq]; exact howes2,
      by rw [hc5eq, hc4eq, hc3zeq, hc3eq]; exact hgen2, by rw [hc5eq, hc4eq, hc3zeq, hc3eq]; exact hends2,
      by rw [hc5eq, hc4eq, hc3zeq, hc3eq]; exact hnow2, by rw [hc5eq, hc4eq, hc3zeq, hc3eq]; exact hrep2,
      by rw [hc5eq, hc4eq, hc3zeq, hc3eq]; exact htsr2, by rw [hc5eq, hc4eq, hc3zeq, hc3eq]; exact hlas2,
      hst5, fun h => by rw [hc5eq, hc4eq, hc3zeq, hc3eq, hacko2]; exact h,
      by rw [hc5eq, hc4eq]; exact hdef3z, hacktm5, htwtm5, hpertm5, hwaketm5⟩
    refine
      { open_state := hopen5
        wf_tx := by rw [hsend_buf]; exact hwf_tx2
        wf_rx := by rw [hc5eq, hc4eq, hc3zeq, hc3eq, hrecv2]; exact hwf.wf_rx
        sack_inv := by unfold SackBoardInv; rw [hc5eq, hc4eq, hc3zeq, hc3eq]; exact hinv2
        sack_sync := by intro hz; rw [hc5eq, hc4eq] at hz ⊢; exact hsync3z hz
        early_inv := by rw [hc5eq, hc4eq, hc3zeq, hc3eq, hrecv2]; exact hwf.early_inv
        send_cycle := by rw [hsend_same, hc3eq]; dsimp only [c2w]; rw [hiss2]; exact hwf.send_cycle
        send_iss_una := by rw [hsend_same, hc3eq]; dsimp only [c2w]; rw [hiss2]; have := hwf.send_iss_una; omega
        send_una_nxt := by rw [hsend_same, hc3eq]; dsimp only [c2w]; exact hunanxt2
        send_nxt_max := by rw [hsend_same, hc3eq]; dsimp only [c2w]; exact hnxtmax2
        send_max_lim := by rw [hsend_same, hc3eq]; dsimp only [c2w]; rw [hmax2]; exact hwf.send_max_lim
        send_span := by rw [hsend_same, hc3eq]; dsimp only [c2w]; rw [hmax2]; have := hwf.send_span; omega
        send_win := by rw [hsend_same]; exact hwin3
        send_max_win := by rw [hsend_same, hc3eq, hmw2]; exact hmw_lt
        send_shift := by rw [hc5eq, hc4eq, hc3zeq, hc3eq, hag2]; exact hwf.send_shift
        recv_shift := by rw [hc5eq, hc4eq, hc3zeq, hc3eq, hag2]; exact hwf.recv_shift
        recv_cycle := by rw [hc5eq, hc4eq, hc3zeq, hc3eq, hrecv2]; exact hwf.recv_cycle
        recv_irs_nxt := by rw [hc5eq, hc4eq, hc3zeq, hc3eq, hrecv2]; exact hwf.recv_irs_nxt
        recv_nxt_edge := by rw [hc5eq, hc4eq, hc3zeq, hc3eq, hrecv2]; exact hwf.recv_nxt_edge
        recv_win := by rw [hc5eq, hc4eq, hc3zeq, hc3eq, hrecv2]; exact hwf.recv_win
        recv_nxt_lim := by rw [hc5eq, hc4eq, hc3zeq, hc3eq, hrecv2]; exact hwf.recv_nxt_lim
        rtt_cfg := by rw [hc5eq, hc4eq, hc3zeq, hc3eq, hrttcfg2]; exact hwf.rtt_cfg
        rtt_b := by rw [hc5eq, hc4eq, hc3zeq, hc3eq]; exact hrttb2
        cong_wf := by rw [hc5eq, hc4eq, hc3zeq, hc3eq]; exact hcg2
        tx_cache := by unfold TxChecksumAndMtuOk; rw [hc5eq, hc4eq, hc3zeq, hc3eq]; exact htxc2 }
  cases hi : c3z.idle with
  | Off =>
    simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]
    exact hafter_c4 c3z rfl (by rw [hc3zeq, hc3eq]; exact hacktm2) (by rw [hc3zeq, hc3eq]; exact htwtm2)
      (by rw [hc3zeq, hc3eq]; exact hpertm2) (by rw [hc3zeq, hc3eq]; exact hwaketm2)
  | On =>
    simp only [↓reduceIte]
    obtain ⟨t4, ka4, ut4, hi4, hrt4, hack4, htw4, hper4, -, hwake4, -, -⟩ :=
      alive_arm_idle_spec bR bM eR eM c3z
    rw [hi4, bind_ok]
    exact hafter_c4 _ rfl (by rw [hack4, hc3zeq, hc3eq]; exact hacktm2)
      (by rw [htw4, hc3zeq, hc3eq]; exact htwtm2) (by rw [hper4, hc3zeq, hc3eq]; exact hpertm2)
      (Or.inl (by show t4.wake.val = _; rw [hrt4, hack4, htw4, hper4]; exact hwake4))

private theorem accept_ack_open_spec {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful bR bM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (seg : arrive.Seg)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sack_len : U8) (ack : U64)
    (hwf : OpenRowWf lwB lwE c) :
    ∃ st c', arrive.Conn.accept_ack bR bM eR eM c seg sack sack_len ack = ok (st, c') ∧
      ArriveAckOpenPost lwB lwE c st c' := by
    unfold arrive.Conn.accept_ack
    have hlim : seq.LIMIT.val = 4611686018427387904 := by unfold seq.LIMIT; decide
    have huna_lt : c.send.una.val < 2 ^ 62 := by have := hwf.send_una_nxt; have := hwf.send_nxt_max; have := hwf.send_max_lim; omega
    obtain ⟨offered, hoff, hoffv, -⟩ := ok_of_spec
      (UScalar.ShiftLeft_spec (core.convert.num.FromU64U16.from seg.window) c.agreed.send_shift
        (UScalar.size .U64) (by simp only [UScalarTy.numBits]; have := hwf.send_shift; omega) rfl)
    have hoff_lt : offered.val ≤ 1073725440 := by
      have hsz : UScalar.size .U64 = 2 ^ 64 := by simp only [UScalar.size, UScalarTy.numBits]
      have hfw : (core.convert.num.FromU64U16.from seg.window).val = seg.window.val :=
        core.convert.num.FromU64U16.from_val_eq _
      have hw16 : seg.window.val < 65536 := by have := seg.window.hBounds; simpa using this
      have hpow : 2 ^ c.agreed.send_shift.val ≤ 16384 := by
        have := Nat.pow_le_pow_right (n := 2) (by decide) hwf.send_shift; omega
      have hmul : seg.window.val * 2 ^ c.agreed.send_shift.val ≤ 65535 * 16384 :=
        Nat.mul_le_mul (by omega) hpow
      rw [hoffv, hsz, hfw, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
      omega
    set mw := if offered > c.send.max_window then offered else c.send.max_window
    have hmw : (if offered > c.send.max_window then ok offered else ok c.send.max_window) = ok mw := by
      by_cases h : offered > c.send.max_window <;> simp only [h, ↓reduceIte, mw]
    have hmw_lt : mw.val ≤ 1073725440 := by
      dsimp only [mw]; split
      · exact hoff_lt
      · exact hwf.send_max_win
    set c_mw : conn.Conn B E := { c with send := { c.send with max_window := mw } }
    have hrun_sack : ∀ (sk : conn.Sack) (b2 : Bool), c.agreed.sack = sk →
        ∃ c0,
          (if (sack_len > 0#u8) && b2 then
             arrive.Conn.ingest_sack_blocks bR bM eR eM
               { c with state := c.state, agreed := { c.agreed with sack := sk }, send := { c.send with max_window := mw } }
               sack sack_len
           else ok { c with state := c.state, agreed := { c.agreed with sack := sk }, send := { c.send with max_window := mw } }) = ok c0 ∧
          c0 = { c_mw with sacked := c0.sacked, cold_mask := c0.cold_mask } ∧
          SackBoardInv lwE c0 ∧
          (lwE.view c0.sacked.rows).length = (lwE.view c.sacked.rows).length ∧
          (c0.cold_mask.val &&& conn.COLD_DEFERRED.val) = (c.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
          SackColdSync c0 := by
      intro sk b2 hsk
      have harg : ({ c with state := c.state, agreed := { c.agreed with sack := sk }, send := { c.send with max_window := mw } } : conn.Conn B E) = c_mw := by
        dsimp only [c_mw]; rw [← hsk]
      rw [harg]
      by_cases hcond : (decide (sack_len > 0#u8) && b2) = true
      · simp only [hcond, ↓reduceIte]
        obtain ⟨c0, hc0, hc0eq, hinv0, hcap0, hdef0, hsync0⟩ :=
          arrive_ingest_sack_sync_spec lwE c_mw sack sack_len hwf.sack_inv huna_lt
        exact ⟨c0, hc0, hc0eq, hinv0, hcap0, hdef0, hsync0⟩
      · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
        exact ⟨c_mw, rfl, rfl, hwf.sack_inv, rfl, rfl, hwf.sack_sync⟩
    have hrun_ece : ∀ (c0 : conn.Conn B E) (e : conn.Ecn) (b3 : Bool),
        c0 = { c_mw with sacked := c0.sacked, cold_mask := c0.cold_mask } →
        SackBoardInv lwE c0 →
        (lwE.view c0.sacked.rows).length = (lwE.view c.sacked.rows).length →
        (c0.cold_mask.val &&& conn.COLD_DEFERRED.val) = (c.cold_mask.val &&& conn.COLD_DEFERRED.val) →
        SackColdSync c0 →
        c0.agreed.ecn = e →
        ∃ c1,
          (if b3 && ((seg.flags &&& arrive.ECE) != 0#u8) then
             arrive.Conn.handle_ece bR bM eR eM { c0 with agreed := { c0.agreed with ecn := e } }
           else ok { c0 with agreed := { c0.agreed with ecn := e } }) = ok c1 ∧
          c1 = { c_mw with
            sacked := c0.sacked, congestion := c1.congestion, ecn := c1.ecn,
            cc := { c_mw.cc with cubic := c1.cc.cubic }, timers := c1.timers, cold_mask := c1.cold_mask } ∧
          SackBoardInv lwE c1 ∧
          (lwE.view c1.sacked.rows).length = (lwE.view c.sacked.rows).length ∧
          CongestionWf c1.congestion c1.cc.cubic ∧
          (c1.cold_mask.val &&& conn.COLD_DEFERRED.val) = (c.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
          SackColdSync c1 ∧
          c1.timers.ack = c.timers.ack ∧ c1.timers.time_wait = c.timers.time_wait ∧
          c1.timers.persist = c.timers.persist ∧ c1.timers.idle = c.timers.idle ∧
          (c1.timers.wake.val =
            min c1.timers.retransmit.val
              (min c1.timers.ack.val (min c1.timers.time_wait.val (min c1.timers.persist.val c1.timers.idle.val))) ∨
           c1.timers = c.timers) := by
      intro c0 e b3 hc0eq hinv0 hcap0 hdef0 hsync0 he
      have harg : ({ c0 with agreed := { c0.agreed with ecn := e } } : conn.Conn B E) = c0 := by
        have : ({ c0.agreed with ecn := e } : conn.Agreed) = c0.agreed := by rw [← he]
        rw [this]
      rw [harg]
      by_cases hcond : (b3 && ((seg.flags &&& arrive.ECE) != 0#u8)) = true
      · simp only [hcond, ↓reduceIte]
        obtain ⟨c1, hc1, hc1eq, hcw1, hdef1, hsync1, hack1, htw1, hper1, hidle1, htm1⟩ :=
          arrive_handle_ece_spec bR bM eR eM c0 (by rw [hc0eq]; exact hwf.cong_wf.1)
        refine ⟨c1, hc1, by rw [hc1eq, hc0eq],
          by unfold SackBoardInv; rw [hc1eq]; exact hinv0, by rw [hc1eq]; exact hcap0,
          hcw1 (by rw [hc0eq]; exact hwf.cong_wf), by rw [hdef1, hdef0], hsync1 hsync0,
          by rw [hack1, hc0eq], by rw [htw1, hc0eq], by rw [hper1, hc0eq], by rw [hidle1, hc0eq], ?_⟩
        rcases htm1 with ht | ⟨-, hw⟩
        · exact Or.inr (by rw [ht, hc0eq])
        · exact Or.inl hw
      · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
        exact ⟨c0, rfl, by rw [hc0eq], hinv0, hcap0, by rw [hc0eq]; exact hwf.cong_wf, hdef0, hsync0,
          by rw [hc0eq], by rw [hc0eq], by rw [hc0eq], by rw [hc0eq], Or.inr (by rw [hc0eq])⟩
    have hrun_adv : ∀ (c1 : conn.Conn B E) (eb : Bool),
        c1 = { c_mw with
          sacked := c1.sacked, congestion := c1.congestion, ecn := c1.ecn,
          cc := { c_mw.cc with cubic := c1.cc.cubic }, timers := c1.timers, cold_mask := c1.cold_mask } →
        SackBoardInv lwE c1 →
        (lwE.view c1.sacked.rows).length = (lwE.view c.sacked.rows).length →
        CongestionWf c1.congestion c1.cc.cubic →
        (c1.cold_mask.val &&& conn.COLD_DEFERRED.val) = (c.cold_mask.val &&& conn.COLD_DEFERRED.val) →
        SackColdSync c1 →
        c1.timers.ack = c.timers.ack → c1.timers.time_wait = c.timers.time_wait →
        c1.timers.persist = c.timers.persist → c1.timers.idle = c.timers.idle →
        (c1.timers.wake.val =
          min c1.timers.retransmit.val
            (min c1.timers.ack.val (min c1.timers.time_wait.val (min c1.timers.persist.val c1.timers.idle.val))) ∨
         c1.timers = c.timers) →
        c1.send.una.val ≤ ack.val → ack.val ≤ c1.send.max.val →
        ∃ c2, arrive.Conn.advance_una_inner bR bM eR eM c1 ack seg.stamps eb = ok c2 ∧
          RingWf lwB c2.send.buffer ∧
          (lwB.view c2.send.buffer.storage).length = (lwB.view c.send.buffer.storage).length ∧
          SackBoardInv lwE c2 ∧
          (lwE.view c2.sacked.rows).length = (lwE.view c.sacked.rows).length ∧
          SackColdSync c2 ∧
          c2.send.iss = c.send.iss ∧ c.send.una.val ≤ c2.send.una.val ∧
          c2.send.una.val ≤ c2.send.next.val ∧ c2.send.next.val ≤ c2.send.max.val ∧
          c2.send.max = c.send.max ∧ c2.send.window = c.send.window ∧
          c2.send.max_window = mw ∧ c2.send.fin = c.send.fin ∧
          c2.recv = c.recv ∧ c2.agreed = c.agreed ∧ c2.state = c.state ∧
          c2.reset = c.reset ∧ c2.owes = c.owes ∧ c2.ack_owed = c.ack_owed ∧
          c2.generation = c.generation ∧ c2.ends = c.ends ∧ c2.now = c.now ∧
          c2.reports = c.reports ∧ c2.ts_recent = c.ts_recent ∧ c2.last_ack_sent = c.last_ack_sent ∧
          c2.rtt_config = c.rtt_config ∧ (RttProofs.tcp c2.rtt).Bounded ∧
          CongestionWf c2.congestion c2.cc.cubic ∧ TxChecksumAndMtuOk c2 ∧
          (c2.cold_mask.val &&& conn.COLD_DEFERRED.val) = (c.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
          c2.timers.ack = c.timers.ack ∧ c2.timers.time_wait = c.timers.time_wait ∧
          c2.timers.persist = c.timers.persist ∧ c2.timers.idle = c.timers.idle ∧
          (c2.timers.wake.val =
            min c2.timers.retransmit.val
              (min c2.timers.ack.val (min c2.timers.time_wait.val (min c2.timers.persist.val c2.timers.idle.val))) ∨
           c2.timers = c.timers) := by
      intro c1 eb hc1eq hinv1 hcap1 hcg1 hdef1 hsync1 hack1 htw1 hper1 hidle1 hwake1 hack_lo hack_hi
      have hc1_send : c1.send = c_mw.send := by rw [hc1eq]
      have hc1_recv : c1.recv = c.recv := by rw [hc1eq]
      have hc1_ag : c1.agreed = c.agreed := by rw [hc1eq]
      have hc1_st : c1.state = c.state := by rw [hc1eq]
      have hc1_rtt : c1.rtt = c.rtt := by rw [hc1eq]
      have hc1_rtt_cfg : c1.rtt_config = c.rtt_config := by rw [hc1eq]
      obtain ⟨c2, hc2, hc2eq, hnxt2, hwf2, hst2, -, -, hinv2, hcap2, hsync2, hrtt2, hcg2,
        hdef2, -, hack2, htw2, hper2, hidle2, hwake2⟩ :=
        arrive_advance_una_inner_spec lwB lwE c1 ack seg.stamps eb
          (by rw [hc1_send]; exact hwf.wf_tx) hinv1 hsync1
          ⟨by rw [hc1_send]; exact hwf.send_iss_una, by rw [hc1_send]; exact hwf.send_una_nxt,
           by rw [hc1_send]; exact hwf.send_nxt_max, by rw [hc1_send]; exact hwf.send_max_lim⟩
          (by rw [hc1_send]; exact hwf.send_span)
          hack_lo hack_hi hcg1.1
          (by rw [hc1_rtt_cfg]; exact hwf.rtt_cfg)
          (by rw [hc1_rtt]; exact hwf.rtt_b)
      refine ⟨c2, hc2, hwf2, by rw [hst2, hc1_send], hinv2, by rw [hcap2, hcap1], hsync2,
        by rw [hc2eq, hc1_send], by rw [hc2eq]; dsimp only; rw [hc1_send] at hack_lo; exact hack_lo,
        by rw [hc2eq]; dsimp only; rw [hnxt2]; omega,
        by rw [hc2eq]; dsimp only; rw [hnxt2, hc1_send]; dsimp only [c_mw]; have := hwf.send_nxt_max; rw [hc1_send] at hack_hi; dsimp only [c_mw] at hack_hi; omega,
        by rw [hc2eq, hc1_send], by rw [hc2eq, hc1_send], by rw [hc2eq, hc1_send], by rw [hc2eq, hc1_send],
        by rw [hc2eq, hc1_recv], by rw [hc2eq, hc1_ag], by rw [hc2eq, hc1_st],
        by rw [hc2eq, hc1eq], by rw [hc2eq, hc1eq], by rw [hc2eq, hc1eq],
        by rw [hc2eq, hc1eq], by rw [hc2eq, hc1eq], by rw [hc2eq, hc1eq],
        by rw [hc2eq, hc1eq], by rw [hc2eq, hc1eq], by rw [hc2eq, hc1eq],
        by rw [hc2eq, hc1_rtt_cfg], hrtt2, hcg2 hcg1,
        by unfold TxChecksumAndMtuOk; rw [hc2eq, hc1eq]; exact hwf.tx_cache,
        by rw [hdef2, hdef1], by rw [hack2, hack1], by rw [htw2, htw1],
        by rw [hper2, hper1], by rw [hidle2, hidle1],
        hwake2.elim Or.inl (fun h => by rw [h]; exact hwake1)⟩
    have hdup_or_noop : ∀ (c1 : conn.Conn B E) (eb : Bool),
        c1 = { c_mw with
          sacked := c1.sacked, congestion := c1.congestion, ecn := c1.ecn,
          cc := { c_mw.cc with cubic := c1.cc.cubic }, timers := c1.timers, cold_mask := c1.cold_mask } →
        SackBoardInv lwE c1 →
        (lwE.view c1.sacked.rows).length = (lwE.view c.sacked.rows).length →
        CongestionWf c1.congestion c1.cc.cubic →
        (c1.cold_mask.val &&& conn.COLD_DEFERRED.val) = (c.cold_mask.val &&& conn.COLD_DEFERRED.val) →
        SackColdSync c1 →
        c1.timers.ack = c.timers.ack → c1.timers.time_wait = c.timers.time_wait →
        c1.timers.persist = c.timers.persist → c1.timers.idle = c.timers.idle →
        (c1.timers.wake.val =
          min c1.timers.retransmit.val
            (min c1.timers.ack.val (min c1.timers.time_wait.val (min c1.timers.persist.val c1.timers.idle.val))) ∨
         c1.timers = c.timers) →
        ∃ st c',
          (do
            let self3 ←
              if (((ack = c1.send.una) && (seg.text = 0#usize)) && (¬ ((seg.flags &&& arrive.FIN) != 0#u8))) && (c1.send.max > c1.send.una) then
                arrive.Conn.duplicate bR bM eR eM c1 seg.window eb
              else ok c1
            let self4 ←
              if (c1.send.una <= ack) && (ack <= self3.send.max) then do
                let i2 ← seq.lift_seq self3.recv.next seg.seq
                arrive.Conn.take_window bR bM eR eM
                  { self3 with has_rx_ack_window := true, last_rx_ack_window := seg.window } i2 c1.send.una ack offered
              else ok { self3 with has_rx_ack_window := true, last_rx_ack_window := seg.window }
            let self5 ←
              if (self3.send.window = 0#u64) || (self4.send.window = 0#u64) then
                alive.Conn.zwp_acked bR bM eR eM self4
              else ok self4
            let b5 ← alive.Conn.idle_on bR bM eR eM self5
            let self6 ← if b5 then alive.Conn.arm_idle bR bM eR eM self5 else ok self5
            arrive.Conn.after_ack bR bM eR eM self6) = ok (st, c') ∧ ArriveAckOpenPost lwB lwE c st c' := by
      intro c1 eb hc1eq hinv1 hcap1 hcg1 hdef1 hsync1 hack1 htw1 hper1 hidle1 hwake1
      have hc1_send : c1.send = c_mw.send := by rw [hc1eq]
      have hc1_recv : c1.recv = c.recv := by rw [hc1eq]
      have hc1_ag : c1.agreed = c.agreed := by rw [hc1eq]
      have hc1_st : c1.state = c.state := by rw [hc1eq]
      have hc1_rtt : c1.rtt = c.rtt := by rw [hc1eq]
      have hc1_rtt_cfg : c1.rtt_config = c.rtt_config := by rw [hc1eq]
      by_cases hdup : ((((ack = c1.send.una) && (seg.text = 0#usize)) && (¬ ((seg.flags &&& arrive.FIN) != 0#u8))) && (c1.send.max > c1.send.una)) = true
      · simp only [hdup, ↓reduceIte]
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hdup
        have hgt_max : c1.send.una.val < c1.send.max.val := hdup.2
        obtain ⟨c2, hc2, hc2eq, hdef2, hsync2, hcg2⟩ :=
          arrive_duplicate_spec lwE c1 seg.window eb hinv1
            (Nat.le_of_lt hgt_max)
            (by rw [hc1_send]; dsimp only [c_mw]; have := hwf.send_span; omega)
            hcg1.1 (by rw [hc1_ag]; exact hwf.send_shift)
        have hcyc_lt : seq.CYCLE.val < c1.send.max.val := by
          rw [hc1_send] at hgt_max ⊢; dsimp only [c_mw] at hgt_max ⊢; have := hwf.send_cycle; have := hwf.send_iss_una; omega
        have hmax_le : c1.send.max.val ≤ seq.LIMIT.val := by
          rw [hc1_send]; dsimp only [c_mw]; exact Nat.le_of_lt hwf.send_max_lim
        rw [hc2, bind_ok]
        exact arrive_ack_after_step2_spec lwB lwE c c2 seg ack mw c1.send.una offered hwf hmw_lt (by omega)
          (by rw [hc2eq, hc1_send]; exact hwf.wf_tx) (by rw [hc2eq, hc1_send])
          (by unfold SackBoardInv; rw [hc2eq]; exact hinv1)
          (by rw [hc2eq]; exact hcap1) (hsync2 hsync1)
          (by rw [hc2eq, hc1_send]) (by rw [hc2eq, hc1_send])
          (by rw [hc2eq, hc1_send]; exact hwf.send_una_nxt) (by rw [hc2eq, hc1_send]; exact hwf.send_nxt_max)
          (by rw [hc2eq, hc1_send]) (by rw [hc2eq, hc1_send]) (by rw [hc2eq, hc1_send]) (by rw [hc2eq, hc1_send])
          (by rw [hc2eq, hc1_recv]) (by rw [hc2eq, hc1_ag]) (by rw [hc2eq, hc1_st])
          (by rw [hc2eq, hc1eq]) (by rw [hc2eq, hc1eq]) (by rw [hc2eq, hc1eq])
          (by rw [hc2eq, hc1eq]) (by rw [hc2eq, hc1eq]) (by rw [hc2eq, hc1eq])
          (by rw [hc2eq, hc1eq]) (by rw [hc2eq, hc1eq]) (by rw [hc2eq, hc1eq])
          (by rw [hc2eq, hc1_rtt_cfg]) (by rw [hc2eq, hc1_rtt]; exact hwf.rtt_b)
          (hcg2 hcyc_lt hmax_le hcg1)
          (by unfold TxChecksumAndMtuOk; rw [hc2eq, hc1eq]; exact hwf.tx_cache)
          (by rw [hdef2, hdef1]) (by rw [hc2eq]; exact hack1) (by rw [hc2eq]; exact htw1)
          (by rw [hc2eq]; exact hper1) (by rw [hc2eq]; exact hidle1) (by rw [hc2eq]; exact hwake1)
      · simp only [hdup, Bool.false_eq_true, ↓reduceIte, bind_ok]
        exact arrive_ack_after_step2_spec lwB lwE c c1 seg ack mw c1.send.una offered hwf hmw_lt (by omega)
          (by rw [hc1_send]; exact hwf.wf_tx) (by rw [hc1_send])
          hinv1 hcap1 hsync1
          (by rw [hc1_send]) (by rw [hc1_send])
          (by rw [hc1_send]; exact hwf.send_una_nxt) (by rw [hc1_send]; exact hwf.send_nxt_max)
          (by rw [hc1_send]) (by rw [hc1_send]) (by rw [hc1_send]) (by rw [hc1_send])
          hc1_recv hc1_ag hc1_st
          (by rw [hc1eq]) (by rw [hc1eq]) (by rw [hc1eq])
          (by rw [hc1eq]) (by rw [hc1eq]) (by rw [hc1eq])
          (by rw [hc1eq]) (by rw [hc1eq]) (by rw [hc1eq])
          hc1_rtt_cfg (by rw [hc1_rtt]; exact hwf.rtt_b) hcg1
          (by unfold TxChecksumAndMtuOk; rw [hc1eq]; exact hwf.tx_cache)
          hdef1 hack1 htw1 hper1 hidle1 hwake1
    have hos := hwf.open_state
    cases hst : c.state with
    | Closed | Listen | SynSent | SynReceived | Closing | LastAck | TimeWait =>
      simp [IsOpenDataState, hst] at hos
    | Established | FinWait1 | FinWait2 | CloseWait =>
      simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, lift, hoff, hmw]
      cases hsk : c.agreed.sack <;>
        (simp only [bind_ok, uncurry_apply_pair, ← hst];
         obtain ⟨c0, hc0, hc0eq, hinv0, hcap0, hdef0, hsync0⟩ := hrun_sack _ _ hsk;
         rw [hc0, bind_ok];
         cases hecn : c0.agreed.ecn <;>
           (simp only [bind_ok, uncurry_apply_pair, arrive_has_spec];
            obtain ⟨c1, hc1, hc1eq, hinv1, hcap1, hcg1, hdef1, hsync1, hack1, htw1, hper1, hidle1, hwake1⟩ :=
              hrun_ece c0 _ _ hc0eq hinv0 hcap0 hdef0 hsync0 hecn;
            rw [hc1, bind_ok];
            have hc1_sacked : c1.sacked = c0.sacked := by rw [hc1eq]
            have hc1eq' : c1 = { c_mw with
              sacked := c1.sacked, congestion := c1.congestion, ecn := c1.ecn,
              cc := { c_mw.cc with cubic := c1.cc.cubic }, timers := c1.timers, cold_mask := c1.cold_mask } := by
              rw [hc1_sacked]; exact hc1eq
            by_cases hadv : ((c1.send.una < ack) && (ack <= c1.send.max)) = true
            · simp only [hadv, ↓reduceIte]
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hadv
              obtain ⟨c2, hc2, hwf_tx2, hst_tx2, hinv2, hcap2, hsync2, hiss2, huna2, hunanxt2, hnxtmax2, hmax2,
                hwin2, hmw2, hfin2, hrecv2, hag2, hst2, hrst2, howes2, hacko2, hgen2, hends2, hnow2, hrep2,
                htsr2, hlas2, hrttcfg2, hrttb2, hcg2, htxc2, hdef2, hacktm2, htwtm2, hpertm2, hidletm2, hwaketm2⟩ :=
                hrun_adv c1 _ hc1eq' hinv1 hcap1 hcg1 hdef1 hsync1 hack1 htw1 hper1 hidle1 hwake1 (Nat.le_of_lt hadv.1) hadv.2
              rw [hc2, bind_ok]
              exact arrive_ack_after_step2_spec lwB lwE c c2 seg ack mw c1.send.una offered hwf hmw_lt (by omega)
                hwf_tx2 hst_tx2 hinv2 hcap2 hsync2 hiss2 huna2 hunanxt2 hnxtmax2 hmax2
                hwin2 hmw2 hfin2 hrecv2 hag2 hst2 hrst2 howes2 hacko2 hgen2 hends2 hnow2 hrep2
                htsr2 hlas2 hrttcfg2 hrttb2 hcg2 htxc2 hdef2 hacktm2 htwtm2 hpertm2 hidletm2 hwaketm2
            · simp only [hadv, Bool.false_eq_true, ↓reduceIte, arrive_has_spec, bind_ok]
              exact hdup_or_noop c1 _ hc1eq' hinv1 hcap1 hcg1 hdef1 hsync1 hack1 htw1 hper1 hidle1 hwake1))

theorem arrive_ack_with_open_spec {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful bR bM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (seg : arrive.Seg)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sack_len : U8)
    (hwf : OpenRowWf lwB lwE c) :
    ∃ st c', arrive.Conn.arrive_ack_with bR bM eR eM c seg sack sack_len = ok (st, c') ∧
      (st = .Go ∨ st = .Drop) ∧
      OpenRowWf lwB lwE c' ∧
      (lwB.view c'.send.buffer.storage).length = (lwB.view c.send.buffer.storage).length ∧
      (lwB.view c'.recv.buffer.storage).length = (lwB.view c.recv.buffer.storage).length ∧
      (lwE.view c'.recv.early.rows).length = (lwE.view c.recv.early.rows).length ∧
      (lwE.view c'.sacked.rows).length = (lwE.view c.sacked.rows).length ∧
      c'.recv = c.recv ∧
      c'.agreed = c.agreed ∧
      c'.reset = c.reset ∧
      c'.owes = c.owes ∧
      c'.generation = c.generation ∧
      c'.ends = c.ends ∧
      c'.now = c.now ∧
      c'.reports = c.reports ∧
      c'.ts_recent = c.ts_recent ∧
      c'.last_ack_sent = c.last_ack_sent ∧
      (c'.state = c.state ∨ (c.state = .FinWait1 ∧ c'.state = .FinWait2)) ∧
      (c.ack_owed = true → c'.ack_owed = true) ∧
      (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) =
        (c.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      c'.timers.ack = c.timers.ack ∧
      c'.timers.time_wait = c.timers.time_wait ∧
      c'.timers.persist = c.timers.persist ∧
      (c'.timers.wake.val =
        min c'.timers.retransmit.val
          (min c'.timers.ack.val
            (min c'.timers.time_wait.val (min c'.timers.persist.val c'.timers.idle.val))) ∨
       c'.timers = c.timers) := by
  change ∃ st c', arrive.Conn.arrive_ack_with bR bM eR eM c seg sack sack_len = ok (st, c') ∧ ArriveAckOpenPost lwB lwE c st c'
  have hlim : seq.LIMIT.val = 4611686018427387904 := by unfold seq.LIMIT; decide
  have huna_lt : c.send.una.val < 2 ^ 62 := by have := hwf.send_una_nxt; have := hwf.send_nxt_max; have := hwf.send_max_lim; omega
  obtain ⟨ack, hack, -⟩ := ok_of_spec (lift_seq_spec c.send.una seg.ack huna_lt)
  obtain ⟨low, hlow, -⟩ := ok_of_spec (sub0_spec c.send.una c.send.max_window)
  by_cases hbad : ((ack < low) || (ack > c.send.max)) = true
  · unfold arrive.Conn.arrive_ack_with
    rw [hack, bind_ok, hlow, bind_ok]
    simp only [hbad, ↓reduceIte]
    exact ⟨.Drop, { c with ack_owed := true }, rfl, Or.inr rfl,
      openRowWf_with_meta hwf rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Or.inl rfl,
      fun _ => rfl, rfl, rfl, rfl, rfl, Or.inr rfl⟩
  · have hin : ((ack < low) || (ack > c.send.max)) = false := Bool.eq_false_iff.mpr hbad
    obtain ⟨hkeep, htake⟩ :=
      TcpLayerTopCloseArriveAckOfSynSpec.arrive_ack_with_accept_spec bR bM eR eM c seg sack sack_len
        ack low hack hlow hin (open_ne_synr hwf.open_state)
    by_cases hsyn : c.send.una = c.send.iss ∧ c.send.una.val < ack.val
    · -- The ACK of our SYN: `ack_of_syn` takes the window first.
      obtain ⟨pos, hpos, -⟩ := ok_of_spec
        (lift_seq_spec c.recv.next seg.seq (by have := hwf.recv_nxt_lim; omega))
      obtain ⟨wnd, hwnd, hwndv⟩ :=
        TcpLayerTopCloseArriveAckOfSynSpec.window_shift_spec seg.window c.agreed.send_shift hwf.send_shift
      obtain ⟨cm, -, hdef1, hcms1, hrun⟩ := htake hsyn wnd pos hpos hwnd
      have hmwv := TcpLayerTopCloseArriveAckOfSynSpec.max_if_val wnd c.send.max_window
      have hwnd_le : wnd.val ≤ 1073725440 := by
        have hw16 : seg.window.val < 65536 := by have := seg.window.hBounds; simpa using this
        have hpow : 2 ^ c.agreed.send_shift.val ≤ 16384 := by
          have := Nat.pow_le_pow_right (n := 2) (by decide) hwf.send_shift; omega
        have hmul : seg.window.val * 2 ^ c.agreed.send_shift.val ≤ 65535 * 16384 :=
          Nat.mul_le_mul (by omega) hpow
        omega
      have hwf1 : OpenRowWf lwB lwE
          { c with
            cold_mask := cm
            send := { c.send with
              window := wnd, wl1 := pos, wl2 := ack,
              max_window := if wnd > c.send.max_window then wnd else c.send.max_window } } :=
        { open_state := hwf.open_state
          wf_tx := hwf.wf_tx
          wf_rx := hwf.wf_rx
          sack_inv := hwf.sack_inv
          sack_sync := sackColdSync_of_coldMaskSound hcms1
          early_inv := hwf.early_inv
          send_cycle := hwf.send_cycle
          send_iss_una := hwf.send_iss_una
          send_una_nxt := hwf.send_una_nxt
          send_nxt_max := hwf.send_nxt_max
          send_max_lim := hwf.send_max_lim
          send_span := hwf.send_span
          send_win := by show wnd.val ≤ 1073741824; omega
          send_max_win := by
            show (if wnd > c.send.max_window then wnd else c.send.max_window).val ≤ 1073725440
            have := hwf.send_max_win; omega
          send_shift := hwf.send_shift
          recv_shift := hwf.recv_shift
          recv_cycle := hwf.recv_cycle
          recv_irs_nxt := hwf.recv_irs_nxt
          recv_nxt_edge := hwf.recv_nxt_edge
          recv_win := hwf.recv_win
          recv_nxt_lim := hwf.recv_nxt_lim
          rtt_cfg := hwf.rtt_cfg
          rtt_b := hwf.rtt_b
          cong_wf := hwf.cong_wf
          tx_cache := hwf.tx_cache }
      obtain ⟨st, c', hacc, hpost⟩ := accept_ack_open_spec lwB lwE _ seg sack sack_len ack hwf1
      refine ⟨st, c', hrun.trans hacc, ?_⟩
      obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18,
        a19, rest⟩ := hpost
      exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18,
        a19.trans hdef1, rest⟩
    · obtain ⟨st, c', hacc, hpost⟩ := accept_ack_open_spec lwB lwE c seg sack sack_len ack hwf
      exact ⟨st, c', (hkeep hsyn).trans hacc, hpost⟩

/-! ## `arrive.Conn.arrive_open_general_with`, `arrive_open_general`, `arrive_open`, `arrive_open_with`, `arrive_row_with` -/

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
  have hnext_lt : c.recv.next.val < 2 ^ 62 := by have := hwf.recv_nxt_lim; omega
  obtain ⟨pos, hpos, -⟩ := ok_of_spec (lift_seq_spec c.recv.next sequence hnext_lt)
  rw [hpos, bind_ok]
  by_cases heq : pos = c.recv.next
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
    have hin : ∃ b : Bool, seq.in_window c.recv.next win pos = ok b := by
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
          (by rw [hc1eq]) (by rw [hc1eq]) (by rw [hc1eq]) (by rw [hc1eq])
      by_cases ha : c1.ack_owed = true
      · simp only [ha, ↓reduceIte]
        exact ⟨_, rfl, ⟨hopen1.wf_tx, hopen1.wf_rx, by rw [hc1eq], by rw [hc1eq], by rw [hc1eq],
          by rw [hc1eq], hopen1.sack_sync, hopen1.rtt_cfg, hopen1.rtt_b, by rw [hc1eq], by rw [hc1eq],
          fun h => by rw [hc1eq]; exact h,
          Or.inr ⟨openRowWf_with_meta hopen1 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,
            by rw [hc1eq], fun _ => rfl, Or.inr (by rw [hc1eq])⟩⟩, by rw [hc1eq]⟩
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
  have hnext_lt : c.recv.next.val < 2 ^ 62 := by have := hwf.recv_nxt_lim; omega
  obtain ⟨pos, hpos, -⟩ := ok_of_spec (lift_seq_spec c.recv.next seg.seq hnext_lt)
  rw [hpos, bind_ok]
  have hos := hwf.open_state
  have hchal : ∀ s, s = c.state →
      ∃ c', (do
        let self1 ← conn.Conn.owe_challenge_ack bR bM eR eM { c with state := s }
        if self1.ack_owed then ok (true, { self1 with owes := true }) else ok (true, self1)) = ok (true, c') ∧
      OpenArrivePost lwB lwE c c' ∧ c'.now = c.now := by
    intro s hs
    have heta : ({ c with state := s } : conn.Conn B E) = c := by rw [hs]
    rw [heta]
    obtain ⟨c1, hc1, hc1eq, hack1⟩ := conn_owe_challenge_ack_spec bR bM eR eM c
    rw [hc1, bind_ok]
    have hopen1 : OpenRowWf lwB lwE c1 :=
      openRowWf_with_meta hwf (by rw [hc1eq]) (by rw [hc1eq]) (by rw [hc1eq]) (by rw [hc1eq])
        (by rw [hc1eq]) (by rw [hc1eq]) (by rw [hc1eq]) (by rw [hc1eq]) (by rw [hc1eq])
        (by rw [hc1eq]) (by rw [hc1eq]) (by rw [hc1eq]) (by rw [hc1eq])
    by_cases ha : c1.ack_owed = true
    · simp only [ha, ↓reduceIte]
      exact ⟨_, rfl, ⟨hopen1.wf_tx, hopen1.wf_rx, by rw [hc1eq], by rw [hc1eq], by rw [hc1eq],
        by rw [hc1eq], hopen1.sack_sync, hopen1.rtt_cfg, hopen1.rtt_b, by rw [hc1eq], by rw [hc1eq],
        fun h => by rw [hc1eq]; exact h,
        Or.inr ⟨openRowWf_with_meta hopen1 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,
          by rw [hc1eq], fun _ => rfl, Or.inr (by rw [hc1eq])⟩⟩, by rw [hc1eq]⟩
    · simp only [ha, Bool.false_eq_true, ↓reduceIte]
      exact ⟨c1, rfl, ⟨hopen1.wf_tx, hopen1.wf_rx, by rw [hc1eq], by rw [hc1eq], by rw [hc1eq],
        by rw [hc1eq], hopen1.sack_sync, hopen1.rtt_cfg, hopen1.rtt_b, by rw [hc1eq], by rw [hc1eq],
        fun h => by rw [hc1eq]; exact h,
        Or.inr ⟨hopen1, by rw [hc1eq], hack1, Or.inr (by rw [hc1eq])⟩⟩, by rw [hc1eq]⟩
  cases hst : c.state with
  | Closed | Listen | SynSent | SynReceived | Closing | LastAck | TimeWait =>
    simp [IsOpenDataState, hst] at hos
  | Established | FinWait1 | FinWait2 | CloseWait =>
    simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
    exact hchal _ hst.symm

private theorem fast_ts_update_spec {B E : Type} (c : conn.Conn B E) (stamps : Option (U32 × U32)) :
    ∃ (ts' : U32) (rc' : conn.RecvCold),
      (do
        let (s2, b6) ←
          match c.agreed.stamps with
          | conn.Stamps.Off => ok (conn.Stamps.Off, false)
          | conn.Stamps.On => ok (conn.Stamps.On, true)
        let (i14, r, rc) ←
          if b6 then
            match stamps with
            | none => ok (c.ts_recent, c.recv, c.recv_cold)
            | some p =>
              do
              let (value, _) := p
              let (i15, rc1) ←
                if c.recv.next <= c.last_ack_sent then
                  do
                  let b7 ← seq.le32 c.ts_recent value
                  let (i16, i17) ←
                    if b7 then ok (value, c.now)
                    else
                      do
                      let i18 ← seq.sub0 c.now c.recv_cold.ts_recent_at
                      let i19 ← arrive.TS_IDLE_LIMIT_MS
                      if i18 > i19 then ok (value, c.now)
                      else ok (c.ts_recent, c.recv_cold.ts_recent_at)
                  ok (i16, { c.recv_cold with ts_recent_at := i17 })
                else ok (c.ts_recent, c.recv_cold)
              ok (i15, c.recv, rc1)
          else ok (c.ts_recent, c.recv, c.recv_cold)
        ok (s2, i14, r, rc)) = ok (c.agreed.stamps, ts', c.recv, rc') := by
  cases hst : c.agreed.stamps with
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
                if c.recv.next <= c.last_ack_sent then
                  do
                  let b7 ← seq.le32 c.ts_recent value
                  let (i16, i17) ←
                    if b7 then ok (value, c.now)
                    else
                      do
                      let i18 ← seq.sub0 c.now c.recv_cold.ts_recent_at
                      let i19 ← arrive.TS_IDLE_LIMIT_MS
                      if i18 > i19 then ok (value, c.now)
                      else ok (c.ts_recent, c.recv_cold.ts_recent_at)
                  ok (i16, { c.recv_cold with ts_recent_at := i17 })
                else ok (c.ts_recent, c.recv_cold)
              ok (i15, c.recv, rc1))
          ok (conn.Stamps.On, i14, r, rc)) = ok (conn.Stamps.On, ts', c.recv, rc')
      by_cases hle : c.recv.next <= c.last_ack_sent
      · simp only [hle, ↓reduceIte]
        have hle32 : ∃ b : Bool, seq.le32 c.ts_recent value = ok b := by
          unfold seq.le32; simp only [lift, bind_ok]; exact ⟨_, rfl⟩
        obtain ⟨b7, hb7⟩ := hle32
        rw [hb7, bind_ok]
        cases b7 with
        | true => simp only [↓reduceIte, bind_ok, uncurry_apply_pair]; exact ⟨_, _, rfl⟩
        | false =>
          obtain ⟨i18, hi18, -⟩ := ok_of_spec (sub0_spec c.now c.recv_cold.ts_recent_at)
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
    OpenArrivePost lwB lwE c { c' with ack_owed := true } := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := hp
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, ?_⟩
  rcases h13 with hcl | ⟨hwf, hdef, _, hwk⟩
  · exact Or.inl hcl
  · exact Or.inr ⟨openRowWf_with_meta hwf rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,
      hdef, fun _ => rfl, hwk⟩

theorem arrive_open_general_with_nofin_spec {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful bR bM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (seg : arrive.Seg) (bytes : Slice U8)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sack_len : U8) (ce : Bool)
    (hwf : OpenRowWf lwB lwE c)
    (hno_fin : (seg.flags &&& arrive.FIN) = 0#u8)
    (hseg : seg.at.val + seg.text.val ≤ bytes.length)
    (htxt : seg.text.val ≤ 65535) :
    ∃ c', arrive.Conn.arrive_open_general_with bR bM eR eM c seg bytes sack sack_len ce = ok (.None, c') ∧
      OpenArrivePost lwB lwE c c' ∧
      c'.now = c.now := by
  unfold arrive.Conn.arrive_open_general_with
  rw [arrive_has_spec, bind_ok]
  by_cases hrst : ((seg.flags &&& arrive.RST) != 0#u8) = true
  · simp only [hrst, ↓reduceIte]
    obtain ⟨c1, hc1, hpost1, hnow1⟩ := arrive_reset_open_spec lwB lwE c seg.seq hwf
    rw [hc1, bind_ok]
    exact ⟨c1, rfl, hpost1, hnow1⟩
  · simp only [hrst, Bool.false_eq_true, ↓reduceIte]
    have hlim : seq.LIMIT.val = 4611686018427387904 := by unfold seq.LIMIT; decide
    have hcyc : seq.CYCLE.val = 4294967296 := by unfold seq.CYCLE; decide
    have hnext_ge : 4294967296 ≤ c.recv.next.val := by have := hwf.recv_cycle; have := hwf.recv_irs_nxt; omega
    have hnext_lt : c.recv.next.val < 2 ^ 62 := by have := hwf.recv_nxt_lim; omega
    have hafter_st : ∀ (s : conn.Stamps) (b1 : Bool), s = c.agreed.stamps →
        ∃ c',
          (if b1 && core.option.Option.is_none seg.stamps then
            ok (arrive.Reply.None, { c with agreed := { c.agreed with stamps := s } })
          else do
            let length ← arrive.segment_length seg
            let paws ← arrive.Conn.paws_rejects bR bM eR eM { c with agreed := { c.agreed with stamps := s } } seg
            let window ← conn.Conn.receive_window bR bM eR eM { c with agreed := { c.agreed with stamps := s } }
            let is_acc ← arrive.acceptable c.recv.next window seg.seq length
            let lifted_seq ← seq.lift_seq c.recv.next seg.seq
            let b3 ← arrive.has seg.flags arrive.SYN
            let b4 ← arrive.has seg.flags arrive.ACK
            let b5 ← arrive.has seg.flags arrive.URG
            let i ← lift (core.num.U64.saturating_add c.recv.next 1#u64)
            if paws || ((¬ is_acc) && (¬ (((window = 0#u64) && (¬ b3)) &&
              (((lifted_seq = c.recv.next) && (b4 || b5)) || ((lifted_seq = i) && b4))))) then
              if paws then
                ok (arrive.Reply.None, { c with owes := true, ack_owed := true, agreed := { c.agreed with stamps := s } })
              else do
                let challenge : conn.Conn B E :=
                  { c with owes := true, ack_owed := true, agreed := { c.agreed with stamps := s } }
                let mask ← lift (arrive.SYN ||| arrive.ACK)
                let flags ← lift (seg.flags &&& mask)
                let synAck ← lift (arrive.SYN ||| arrive.ACK)
                let crossed ←
                  if flags = synAck then
                    arrive.Conn.crossing_syn_ack_timestamp bR bM eR eM challenge seg
                  else ok challenge
                let self1 ← arrive.Conn.time_wait_again bR bM eR eM crossed seg.flags seg.seq seg.text
                ok (arrive.Reply.None, self1)
            else do
              let (self1, syn_handled) ←
                if b3 then do
                  let (syn_handled1, self2) ← arrive.Conn.arrive_open_syn bR bM eR eM
                    { c with agreed := { c.agreed with stamps := s } } seg
                  ok (self2, syn_handled1)
                else ok ({ c with agreed := { c.agreed with stamps := s } }, false)
              if syn_handled then ok (arrive.Reply.None, self1)
              else if b4 then do
                let (reply, self2) ← arrive.Conn.arrive_ack_with bR bM eR eM self1 seg sack sack_len
                let b6 ← match reply with
                  | arrive.Step.Go => ok true | arrive.Step.Drop => ok false | arrive.Step.Reset _ => ok false
                if b6 then do
                  let self3 ← alive.Conn.heard bR bM eR eM self2 self2.now
                  let self4 ←
                    if is_acc then do
                      let (s1, b7) ← match self3.agreed.stamps with
                        | conn.Stamps.Off => ok (conn.Stamps.Off, false) | conn.Stamps.On => ok (conn.Stamps.On, true)
                      if b7 then arrive.Conn.note_timestamp bR bM eR eM { self3 with agreed := { self3.agreed with stamps := s1 } } seg
                      else ok { self3 with agreed := { self3.agreed with stamps := s1 } }
                    else ok self3
                  let (e, b7) ← match self4.agreed.ecn with
                    | conn.Ecn.Off => ok (conn.Ecn.Off, false) | conn.Ecn.On => ok (conn.Ecn.On, true)
                  let b8 ← arrive.has seg.flags arrive.CWR
                  let es ← if b7 && b8 then ok { self4.ecn with ece_owed := false } else ok self4.ecn
                  let b9 ← match e with | conn.Ecn.Off => ok false | conn.Ecn.On => ok true
                  let self5 ←
                    if ce && b9 then
                      conn.Conn.refresh_cold_mask bR bM eR eM
                        { self4 with agreed := { self4.agreed with ecn := e }, ecn := { es with ece_owed := true } }
                    else ok { self4 with agreed := { self4.agreed with ecn := e }, ecn := es }
                  let self6 ← arrive.Conn.arrive_text bR bM eR eM self5 seg bytes
                  let self7 ←
                    if is_acc then ok self6
                    else if length > 0#u64 then do
                      let (s1, b10) ← match self6.state with
                        | conn.State.Closed => ok (conn.State.Closed, true)
                        | conn.State.Listen => ok (conn.State.Listen, false)
                        | conn.State.SynSent => ok (conn.State.SynSent, false)
                        | conn.State.SynReceived => ok (conn.State.SynReceived, false)
                        | conn.State.Established => ok (conn.State.Established, false)
                        | conn.State.FinWait1 => ok (conn.State.FinWait1, false)
                        | conn.State.FinWait2 => ok (conn.State.FinWait2, false)
                        | conn.State.CloseWait => ok (conn.State.CloseWait, false)
                        | conn.State.Closing => ok (conn.State.Closing, false)
                        | conn.State.LastAck => ok (conn.State.LastAck, false)
                        | conn.State.TimeWait => ok (conn.State.TimeWait, false)
                      let b11 ← if b10 then ok self6.ack_owed else ok true
                      ok { self6 with state := s1, ack_owed := b11 }
                    else ok self6
                  let (s1, b10) ← match self7.state with
                    | conn.State.Closed => ok (conn.State.Closed, true)
                    | conn.State.Listen => ok (conn.State.Listen, false)
                    | conn.State.SynSent => ok (conn.State.SynSent, false)
                    | conn.State.SynReceived => ok (conn.State.SynReceived, false)
                    | conn.State.Established => ok (conn.State.Established, false)
                    | conn.State.FinWait1 => ok (conn.State.FinWait1, false)
                    | conn.State.FinWait2 => ok (conn.State.FinWait2, false)
                    | conn.State.CloseWait => ok (conn.State.CloseWait, false)
                    | conn.State.Closing => ok (conn.State.Closing, false)
                    | conn.State.LastAck => ok (conn.State.LastAck, false)
                    | conn.State.TimeWait => ok (conn.State.TimeWait, false)
                  if b10 then ok (arrive.Reply.None, { self7 with state := s1 })
                  else do
                    let i1 ← conn.Conn.unsent bR bM eR eM { self7 with state := s1 }
                    let (f, b11) ← match self7.send.fin with
                      | conn.Fin.None => ok (conn.Fin.None, true)
                      | conn.Fin.Queued => ok (conn.Fin.Queued, false)
                      | conn.Fin.Sent _ => ok (self7.send.fin, false)
                    let (r, b12) ← match self7.resend with
                      | conn.Resend.No => ok (conn.Resend.No, true)
                      | conn.Resend.First => ok (conn.Resend.First, false)
                      | conn.Resend.Lost => ok (conn.Resend.Lost, false)
                    let (ka, b13) ← match self7.keep_alive_owed with
                      | conn.KeepAlive.No => ok (conn.KeepAlive.No, false)
                      | conn.KeepAlive.Owed => ok (conn.KeepAlive.Owed, true)
                    if ((((self7.ack_owed || (i1 > 0#u64)) || (¬ b11)) || (¬ b12)) || b13) ||
                        (self7.send.next = self7.send.iss) then
                      ok (arrive.Reply.None,
                        { self7 with state := s1, owes := true, resend := r, keep_alive_owed := ka, send := { self7.send with fin := f } })
                    else
                      ok (arrive.Reply.None,
                        { self7 with state := s1, resend := r, keep_alive_owed := ka, send := { self7.send with fin := f } })
                else do
                  let b7 ← if self2.ack_owed then ok true else ok self2.owes
                  match reply with
                  | arrive.Step.Go => ok (arrive.Reply.None, { self2 with owes := b7 })
                  | arrive.Step.Drop => ok (arrive.Reply.None, { self2 with owes := b7 })
                  | arrive.Step.Reset r => ok (r, { self2 with owes := b7 })
              else do
                let (e, b6) ← match self1.agreed.ecn with
                  | conn.Ecn.Off => ok (conn.Ecn.Off, false) | conn.Ecn.On => ok (conn.Ecn.On, true)
                if ce && b6 then do
                  let self2 ← conn.Conn.refresh_cold_mask bR bM eR eM
                    { self1 with agreed := { self1.agreed with ecn := e }, ecn := { self1.ecn with ece_owed := true } }
                  ok (arrive.Reply.None, self2)
                else ok (arrive.Reply.None, { self1 with agreed := { self1.agreed with ecn := e } })) = ok (.None, c') ∧
          OpenArrivePost lwB lwE c c' ∧ c'.now = c.now := by
      intro s b1 hs
      have heta_c : ({ c with agreed := { c.agreed with stamps := s } } : conn.Conn B E) = c := by rw [hs]
      rw [heta_c]
      by_cases hdrop_ts : (b1 && core.option.Option.is_none seg.stamps) = true
      · simp only [hdrop_ts, ↓reduceIte]
        exact ⟨c, rfl, ⟨hwf.wf_tx, hwf.wf_rx, rfl, rfl, rfl, rfl, hwf.sack_sync, hwf.rtt_cfg, hwf.rtt_b,
          rfl, rfl, fun h => h, Or.inr ⟨hwf, rfl, fun h => h, Or.inr rfl⟩⟩, rfl⟩
      · simp only [hdrop_ts, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨len, hlen, -, hlen_le⟩ := arrive_segment_length_spec seg htxt
        obtain ⟨paws, hpaws⟩ := arrive_paws_rejects_spec bR bM eR eM c seg
        obtain ⟨rwin, hrwin, hrwinv⟩ := receive_window_spec bR bM eR eM c
        obtain ⟨acc, hacc, -⟩ := ok_of_spec
          (acceptable_spec c.recv.next rwin seg.seq len hnext_ge hnext_lt
            (by rw [hrwinv]; exact hwf.recv_win) (by omega))
        obtain ⟨lseq, hlseq, -⟩ := ok_of_spec (lift_seq_spec c.recv.next seg.seq hnext_lt)
        rw [hlen, bind_ok, hpaws, bind_ok, hrwin, bind_ok, hacc, bind_ok, hlseq, bind_ok,
          arrive_has_spec, bind_ok, arrive_has_spec, bind_ok, arrive_has_spec, bind_ok, lift, bind_ok]
        set b3 := (seg.flags &&& arrive.SYN) != 0#u8
        set b4 := (seg.flags &&& arrive.ACK) != 0#u8
        set b5 := (seg.flags &&& arrive.URG) != 0#u8
        set nxt1 := core.num.U64.saturating_add c.recv.next 1#u64
        by_cases hrej : (paws || (decide (¬ acc = true) && decide (¬ (((decide (rwin = 0#u64) && decide (¬ b3 = true)) &&
            ((decide (lseq = c.recv.next) && (b4 || b5)) || (decide (lseq = nxt1) && b4))) = true)))) = true
        · simp only [hrej, ↓reduceIte]
          have hpost_ack : OpenArrivePost lwB lwE c { c with owes := true, ack_owed := true, agreed := { c.agreed with stamps := s } } := by
            have heta_o : ({ c with owes := true, ack_owed := true, agreed := { c.agreed with stamps := s } } : conn.Conn B E) =
                { c with owes := true, ack_owed := true } := by rw [hs]
            rw [heta_o]
            exact ⟨hwf.wf_tx, hwf.wf_rx, rfl, rfl, rfl, rfl, hwf.sack_sync, hwf.rtt_cfg, hwf.rtt_b,
              rfl, rfl, fun h => h,
              Or.inr ⟨openRowWf_with_meta hwf rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,
                rfl, fun _ => rfl, Or.inr rfl⟩⟩
          by_cases hp : paws = true
          · simp only [hp, ↓reduceIte]; exact ⟨_, rfl, hpost_ack, rfl⟩
          · simp only [hp, Bool.false_eq_true, ↓reduceIte]
            have inactive := TcpLayerArrive.crossing_timestamp_inactive bR bM eR eM
              { c with owes := true, ack_owed := true, agreed := { c.agreed with stamps := s } }
              seg (Or.inl (open_ne_synr hwf.open_state))
            simp only [lift, bind_ok, inactive, ite_self]
            have hne_tw_a : ({ c with owes := true, ack_owed := true, agreed := { c.agreed with stamps := s } } : conn.Conn B E).state ≠ .TimeWait :=
              open_ne_tw hwf.open_state
            rw [arrive_time_wait_again_ne_spec bR bM eR eM _ _ _ _ hne_tw_a, bind_ok]
            exact ⟨_, rfl, hpost_ack, rfl⟩
        · simp only [hrej, Bool.false_eq_true, ↓reduceIte]
          by_cases hsyn : b3 = true
          · simp only [hsyn, ↓reduceIte]
            obtain ⟨c1, hc1, hpost1, hnow1⟩ := arrive_open_syn_open_spec lwB lwE c seg hwf
            simp only [hc1, bind_ok, uncurry_apply_pair, ↓reduceIte]
            exact ⟨c1, rfl, hpost1, hnow1⟩
          · simp only [hsyn, Bool.false_eq_true, ↓reduceIte, bind_ok, uncurry_apply_pair]
            by_cases hack : b4 = true
            · simp only [hack, ↓reduceIte]
              obtain ⟨st1, c2, ha2, hst1, hwf2, htx2, hrx2, he2, hs2, -, -, -, -, hgen2, hends2,
                hnow2, hrep2, -, -, -, hacko2, hdef2, -, -, -, hwake2⟩ :=
                arrive_ack_with_open_spec lwB lwE c seg sack sack_len hwf
              simp only [ha2, bind_ok, uncurry_apply_pair]
              rcases hst1 with rfl | rfl
              · simp only [bind_ok, ↓reduceIte]
                obtain ⟨c3, hc3, hc3eq, -, -, -, -, hwake3⟩ := alive_heard_wake_spec bR bM eR eM c2 c2.now
                rw [hc3, bind_ok]
                have hwf3 : OpenRowWf lwB lwE c3 :=
                  openRowWf_with_meta hwf2 (by rw [hc3eq]) (by rw [hc3eq]) (by rw [hc3eq]) (by rw [hc3eq])
                    (by rw [hc3eq]) (by rw [hc3eq]) (by rw [hc3eq]) (by rw [hc3eq]) (by rw [hc3eq])
                    (by rw [hc3eq]) (by rw [hc3eq]) (by rw [hc3eq]) (by rw [hc3eq])
                have htm3 : c3.timers.wake.val =
                    min c3.timers.retransmit.val (min c3.timers.ack.val (min c3.timers.time_wait.val (min c3.timers.persist.val c3.timers.idle.val))) ∨
                    c3.timers = c.timers :=
                  hwake3.elim Or.inl (fun h => by rw [h]; exact hwake2)
                have hstep4 : ∃ c4,
                    (if acc = true then do
                      let (s1, b7) ← match c3.agreed.stamps with
                        | conn.Stamps.Off => ok (conn.Stamps.Off, false) | conn.Stamps.On => ok (conn.Stamps.On, true)
                      if b7 then arrive.Conn.note_timestamp bR bM eR eM { c3 with agreed := { c3.agreed with stamps := s1 } } seg
                      else ok { c3 with agreed := { c3.agreed with stamps := s1 } }
                    else ok c3) = ok c4 ∧
                    c4 = { c3 with ts_recent := c4.ts_recent, recv_cold := c4.recv_cold } := by
                  by_cases ha_acc : acc = true
                  · simp only [ha_acc, ↓reduceIte]
                    cases hts3 : c3.agreed.stamps with
                    | Off =>
                      simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
                      have : ({ c3 with agreed := { c3.agreed with stamps := .Off } } : conn.Conn B E) = c3 := by rw [← hts3]
                      rw [this]; exact ⟨c3, rfl, rfl⟩
                    | On =>
                      simp only [bind_ok, uncurry_apply_pair, ↓reduceIte]
                      have : ({ c3 with agreed := { c3.agreed with stamps := .On } } : conn.Conn B E) = c3 := by rw [← hts3]
                      rw [this]
                      obtain ⟨c4, hc4, hc4eq⟩ := arrive_note_timestamp_spec bR bM eR eM c3 seg
                        (by have := hwf3.recv_nxt_lim; omega)
                      exact ⟨c4, hc4, by rw [hc4eq]⟩
                  · simp only [ha_acc, Bool.false_eq_true, ↓reduceIte]; exact ⟨c3, rfl, rfl⟩
                obtain ⟨c4, hc4, hc4eq⟩ := hstep4
                rw [hc4, bind_ok]
                have hwf4 : OpenRowWf lwB lwE c4 :=
                  openRowWf_with_meta hwf3 (by rw [hc4eq]) (by rw [hc4eq]) (by rw [hc4eq]) (by rw [hc4eq])
                    (by rw [hc4eq]) (by rw [hc4eq]) (by rw [hc4eq]) (by rw [hc4eq]) (by rw [hc4eq])
                    (by rw [hc4eq]) (by rw [hc4eq]) (by rw [hc4eq]) (by rw [hc4eq])
                have hbind_cont {α β γ : Type} {r0 : γ} {m : Result α} {f : α → Result (γ × β)}
                    {P : α → Prop} {Q : β → Prop}
                    (hm : ∃ a, m = ok a ∧ P a) (hf : ∀ a, P a → ∃ b, f a = ok (r0, b) ∧ Q b) :
                    ∃ b, Std.bind m f = ok (r0, b) ∧ Q b := by
                  obtain ⟨a, ha, hpa⟩ := hm; rw [ha, bind_ok]; exact hf a hpa
                refine hbind_cont
                  (P := fun x : conn.Ecn × Bool => x.1 = c4.agreed.ecn ∧
                    x.2 = match c4.agreed.ecn with | .Off => false | .On => true) ?_ ?_
                · cases he : c4.agreed.ecn <;> exact ⟨_, rfl, by simp [he], by simp [he]⟩
                rintro ⟨e_ecn, b7⟩ ⟨he_eq, hb7_eq⟩; dsimp only at he_eq hb7_eq; subst he_eq
                simp only [uncurry_apply_pair, arrive_has_spec, bind_ok]
                set es := if (b7 && ((seg.flags &&& arrive.CWR) != 0#u8)) = true then { c4.ecn with ece_owed := false } else c4.ecn
                rw [show (if (b7 && ((seg.flags &&& arrive.CWR) != 0#u8)) = true then ok { c4.ecn with ece_owed := false } else ok c4.ecn) = ok es by
                  dsimp only [es]; split <;> rfl, bind_ok]
                refine hbind_cont (P := fun b9 : Bool => b9 = b7) ?_ ?_
                · cases he : c4.agreed.ecn <;> exact ⟨_, rfl, by simp [hb7_eq, he]⟩
                intro b9 hb9; subst hb9
                refine hbind_cont
                  (P := fun c5 =>
                    c5 = { c4 with ecn := c5.ecn, cold_mask := c5.cold_mask } ∧
                    (c5.cold_mask.val &&& conn.COLD_DEFERRED.val) = (c4.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
                    SackColdSync c5) ?_ ?_
                · cases hceb : (ce && b9) with
                  | true =>
                    simp only [↓reduceIte]
                    obtain ⟨c5, hc5, hc5eq, hdef5, hsync5⟩ :=
                      refresh_cold_mask_sack_sync_spec bR bM eR eM { c4 with ecn := { es with ece_owed := true } }
                    exact ⟨c5, hc5, by rw [hc5eq], hdef5, hsync5⟩
                  | false =>
                    simp only [Bool.false_eq_true, ↓reduceIte]
                    exact ⟨_, rfl, rfl, rfl, hwf4.sack_sync⟩
                rintro c5 ⟨hc5eq, hdef5, hsync5⟩
                have hwf5 : OpenRowWf lwB lwE c5 :=
                  { hwf4 with
                    open_state := by rw [hc5eq]; exact hwf4.open_state
                    wf_tx := by rw [hc5eq]; exact hwf4.wf_tx
                    wf_rx := by rw [hc5eq]; exact hwf4.wf_rx
                    sack_inv := by unfold SackBoardInv; rw [hc5eq]; exact hwf4.sack_inv
                    sack_sync := hsync5
                    early_inv := by rw [hc5eq]; exact hwf4.early_inv
                    send_cycle := by rw [hc5eq]; exact hwf4.send_cycle
                    send_iss_una := by rw [hc5eq]; exact hwf4.send_iss_una
                    send_una_nxt := by rw [hc5eq]; exact hwf4.send_una_nxt
                    send_nxt_max := by rw [hc5eq]; exact hwf4.send_nxt_max
                    send_max_lim := by rw [hc5eq]; exact hwf4.send_max_lim
                    send_span := by rw [hc5eq]; exact hwf4.send_span
                    send_win := by rw [hc5eq]; exact hwf4.send_win
                    send_max_win := by rw [hc5eq]; exact hwf4.send_max_win
                    send_shift := by rw [hc5eq]; exact hwf4.send_shift
                    recv_shift := by rw [hc5eq]; exact hwf4.recv_shift
                    recv_cycle := by rw [hc5eq]; exact hwf4.recv_cycle
                    recv_irs_nxt := by rw [hc5eq]; exact hwf4.recv_irs_nxt
                    recv_nxt_edge := by rw [hc5eq]; exact hwf4.recv_nxt_edge
                    recv_win := by rw [hc5eq]; exact hwf4.recv_win
                    recv_nxt_lim := by rw [hc5eq]; exact hwf4.recv_nxt_lim
                    rtt_cfg := by rw [hc5eq]; exact hwf4.rtt_cfg
                    rtt_b := by rw [hc5eq]; exact hwf4.rtt_b
                    cong_wf := by rw [hc5eq]; exact hwf4.cong_wf
                    tx_cache := by unfold TxChecksumAndMtuOk; rw [hc5eq]; exact hwf4.tx_cache }
                obtain ⟨c6, hc6, hpost6_5, hnow6_5⟩ := arrive_text_nofin_open_spec lwB lwE c5 seg bytes hwf5 hno_fin hseg
                rw [hc6, bind_ok]
                have hpost6 : OpenArrivePost lwB lwE c c6 := by
                  obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13⟩ := hpost6_5
                  refine ⟨t1, t2, by rw [t3, hc5eq, hc4eq, hc3eq]; exact htx2,
                    by rw [t4, hc5eq, hc4eq, hc3eq]; exact hrx2,
                    by rw [t5, hc5eq, hc4eq, hc3eq]; exact he2,
                    by rw [t6, hc5eq, hc4eq, hc3eq]; exact hs2, t7, t8, t9,
                    by rw [t10, hc5eq, hc4eq, hc3eq]; exact hgen2,
                    by rw [t11, hc5eq, hc4eq, hc3eq]; exact hends2,
                    fun h => t12 (by rw [hc5eq, hc4eq, hc3eq, hrep2]; exact h), ?_⟩
                  rcases t13 with hcl6 | ⟨hwf6, hdef6, hack6, hwake6⟩
                  · exact Or.inl hcl6
                  · refine Or.inr ⟨hwf6, by rw [hdef6, hdef5, hc4eq, hc3eq]; exact hdef2,
                      fun h => hack6 (by rw [hc5eq, hc4eq, hc3eq]; exact hacko2 h), ?_⟩
                    rcases hwake6 with hw | hw
                    · exact Or.inl hw
                    · rw [hw, hc5eq, hc4eq]; exact htm3
                have hnow6 : c6.now = c.now := by rw [hnow6_5, hc5eq, hc4eq, hc3eq]; exact hnow2
                have hstep7 : ∃ c7,
                    (if acc = true then ok c6
                     else if len > 0#u64 then do
                       let (s1, b10) ← match c6.state with
                         | conn.State.Closed => ok (conn.State.Closed, true)
                         | conn.State.Listen => ok (conn.State.Listen, false)
                         | conn.State.SynSent => ok (conn.State.SynSent, false)
                         | conn.State.SynReceived => ok (conn.State.SynReceived, false)
                         | conn.State.Established => ok (conn.State.Established, false)
                         | conn.State.FinWait1 => ok (conn.State.FinWait1, false)
                         | conn.State.FinWait2 => ok (conn.State.FinWait2, false)
                         | conn.State.CloseWait => ok (conn.State.CloseWait, false)
                         | conn.State.Closing => ok (conn.State.Closing, false)
                         | conn.State.LastAck => ok (conn.State.LastAck, false)
                         | conn.State.TimeWait => ok (conn.State.TimeWait, false)
                       let b11 ← if b10 then ok c6.ack_owed else ok true
                       ok { c6 with state := s1, ack_owed := b11 }
                     else ok c6) = ok c7 ∧
                    OpenArrivePost lwB lwE c c7 ∧ c7.now = c.now := by
                  by_cases ha_acc : acc = true
                  · simp only [ha_acc, ↓reduceIte]; exact ⟨c6, rfl, hpost6, hnow6⟩
                  · simp only [ha_acc, Bool.false_eq_true, ↓reduceIte]
                    by_cases hlp : len > 0#u64
                    · simp only [hlp, ↓reduceIte]
                      cases hst6 : c6.state with
                      | Closed =>
                        simp only [bind_ok, uncurry_apply_pair, ↓reduceIte]
                        have : ({ c6 with state := .Closed, ack_owed := c6.ack_owed } : conn.Conn B E) = c6 := by rw [← hst6]
                        rw [this]; exact ⟨c6, rfl, hpost6, hnow6⟩
                      | Listen | SynSent | SynReceived | Established | FinWait1 | FinWait2 | CloseWait | Closing | LastAck | TimeWait =>
                        simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
                        have : ({ c6 with state := c6.state, ack_owed := true } : conn.Conn B E) = { c6 with ack_owed := true } := rfl
                        rw [← hst6, this]; exact ⟨_, rfl, openArrivePost_with_ack_owed hpost6, hnow6⟩
                    · simp only [hlp, ↓reduceIte]; exact ⟨c6, rfl, hpost6, hnow6⟩
                obtain ⟨c7, hc7, hpost7, hnow7⟩ := hstep7
                rw [hc7, bind_ok]
                rcases hpost7.2.2.2.2.2.2.2.2.2.2.2.2 with hcl7 | ⟨hwf7, -⟩
                · rw [hcl7]; simp only [bind_ok, uncurry_apply_pair, ↓reduceIte]
                  have : ({ c7 with state := .Closed } : conn.Conn B E) = c7 := by rw [← hcl7]
                  rw [this]; exact ⟨c7, rfl, hpost7, hnow7⟩
                · obtain ⟨u7, hu7, -⟩ := conn_unsent_spec bR bM eR eM c7
                  have hos7 := hwf7.open_state
                  cases hs7 : c7.state with
                  | Closed | Listen | SynSent | SynReceived | Closing | LastAck | TimeWait =>
                    simp [IsOpenDataState, hs7] at hos7
                  | Established | FinWait1 | FinWait2 | CloseWait =>
                    simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
                    have heta7 : ({ c7 with state := c7.state } : conn.Conn B E) = c7 := rfl
                    rw [← hs7, heta7, hu7, bind_ok]
                    cases hf : c7.send.fin <;> cases hr : c7.resend <;> cases hk : c7.keep_alive_owed <;>
                      (simp only [bind_ok, uncurry_apply_pair];
                       have ho : ({ c7 with state := c7.state, owes := true, resend := c7.resend, keep_alive_owed := c7.keep_alive_owed, send := { c7.send with fin := c7.send.fin } } : conn.Conn B E) = { c7 with owes := true } := rfl;
                       have hn : ({ c7 with state := c7.state, resend := c7.resend, keep_alive_owed := c7.keep_alive_owed, send := { c7.send with fin := c7.send.fin } } : conn.Conn B E) = c7 := rfl;
                       split
                       · rw [← hf, ← hr, ← hk, ho]; exact ⟨_, rfl, openArrivePost_with_owes hpost7 true, hnow7⟩
                       · rw [← hf, ← hr, ← hk, hn]; exact ⟨c7, rfl, hpost7, hnow7⟩)
              · simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
                set b7 := if c2.ack_owed then true else c2.owes
                have hb7 : (if c2.ack_owed then ok true else ok c2.owes) = ok b7 := by
                  dsimp only [b7]; cases c2.ack_owed <;> simp only [Bool.false_eq_true, ↓reduceIte]
                rw [hb7, bind_ok]
                exact ⟨{ c2 with owes := b7 }, rfl,
                  ⟨hwf2.wf_tx, hwf2.wf_rx, htx2, hrx2, he2, hs2, hwf2.sack_sync, hwf2.rtt_cfg, hwf2.rtt_b,
                   hgen2, hends2, fun h => by rw [hrep2]; exact h,
                   Or.inr ⟨openRowWf_with_meta hwf2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,
                     hdef2, hacko2, hwake2⟩⟩, hnow2⟩
            · simp only [hack, Bool.false_eq_true, ↓reduceIte]
              cases hecn : c.agreed.ecn with
              | Off =>
                simp only [bind_ok, uncurry_apply_pair, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
                have : ({ c with agreed := { c.agreed with ecn := .Off } } : conn.Conn B E) = c := by rw [← hecn]
                rw [this]
                exact ⟨c, rfl, ⟨hwf.wf_tx, hwf.wf_rx, rfl, rfl, rfl, rfl, hwf.sack_sync, hwf.rtt_cfg, hwf.rtt_b,
                  rfl, rfl, fun h => h, Or.inr ⟨hwf, rfl, fun h => h, Or.inr rfl⟩⟩, rfl⟩
              | On =>
                simp only [bind_ok, uncurry_apply_pair, Bool.and_true]
                cases ce with
                | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte]
                  have : ({ c with agreed := { c.agreed with ecn := .On } } : conn.Conn B E) = c := by rw [← hecn]
                  rw [this]
                  exact ⟨c, rfl, ⟨hwf.wf_tx, hwf.wf_rx, rfl, rfl, rfl, rfl, hwf.sack_sync, hwf.rtt_cfg, hwf.rtt_b,
                    rfl, rfl, fun h => h, Or.inr ⟨hwf, rfl, fun h => h, Or.inr rfl⟩⟩, rfl⟩
                | true =>
                  simp only [↓reduceIte]
                  have harg : ({ c with agreed := { c.agreed with ecn := .On }, ecn := { c.ecn with ece_owed := true } } : conn.Conn B E) =
                      { c with ecn := { c.ecn with ece_owed := true } } := by rw [← hecn]
                  rw [harg]
                  obtain ⟨c2, hc2, hc2eq, hdef2, hsync2⟩ :=
                    refresh_cold_mask_sack_sync_spec bR bM eR eM { c with ecn := { c.ecn with ece_owed := true } }
                  rw [hc2, bind_ok]
                  have hwf2 : OpenRowWf lwB lwE c2 :=
                    { hwf with
                      open_state := by rw [hc2eq]; exact hwf.open_state
                      wf_tx := by rw [hc2eq]; exact hwf.wf_tx
                      wf_rx := by rw [hc2eq]; exact hwf.wf_rx
                      sack_inv := by unfold SackBoardInv; rw [hc2eq]; exact hwf.sack_inv
                      sack_sync := hsync2
                      early_inv := by rw [hc2eq]; exact hwf.early_inv
                      send_cycle := by rw [hc2eq]; exact hwf.send_cycle
                      send_iss_una := by rw [hc2eq]; exact hwf.send_iss_una
                      send_una_nxt := by rw [hc2eq]; exact hwf.send_una_nxt
                      send_nxt_max := by rw [hc2eq]; exact hwf.send_nxt_max
                      send_max_lim := by rw [hc2eq]; exact hwf.send_max_lim
                      send_span := by rw [hc2eq]; exact hwf.send_span
                      send_win := by rw [hc2eq]; exact hwf.send_win
                      send_max_win := by rw [hc2eq]; exact hwf.send_max_win
                      send_shift := by rw [hc2eq]; exact hwf.send_shift
                      recv_shift := by rw [hc2eq]; exact hwf.recv_shift
                      recv_cycle := by rw [hc2eq]; exact hwf.recv_cycle
                      recv_irs_nxt := by rw [hc2eq]; exact hwf.recv_irs_nxt
                      recv_nxt_edge := by rw [hc2eq]; exact hwf.recv_nxt_edge
                      recv_win := by rw [hc2eq]; exact hwf.recv_win
                      recv_nxt_lim := by rw [hc2eq]; exact hwf.recv_nxt_lim
                      rtt_cfg := by rw [hc2eq]; exact hwf.rtt_cfg
                      rtt_b := by rw [hc2eq]; exact hwf.rtt_b
                      cong_wf := by rw [hc2eq]; exact hwf.cong_wf
                      tx_cache := by unfold TxChecksumAndMtuOk; rw [hc2eq]; exact hwf.tx_cache }
                  exact ⟨c2, rfl, ⟨hwf2.wf_tx, hwf2.wf_rx, by rw [hc2eq], by rw [hc2eq], by rw [hc2eq], by rw [hc2eq],
                    hsync2, hwf2.rtt_cfg, hwf2.rtt_b, by rw [hc2eq], by rw [hc2eq], fun h => by rw [hc2eq]; exact h,
                    Or.inr ⟨hwf2, hdef2, fun h => by rw [hc2eq]; exact h, Or.inr (by rw [hc2eq])⟩⟩, by rw [hc2eq]⟩
    cases hts : c.agreed.stamps <;>
      (simp only [bind_ok, uncurry_apply_pair]; exact hafter_st _ _ hts.symm)

theorem arrive_open_general_nofin_spec {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful bR bM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (seg : arrive.Seg) (bytes : Slice U8)
    (hwf : OpenRowWf lwB lwE c)
    (hno_fin : (seg.flags &&& arrive.FIN) = 0#u8)
    (hseg : seg.at.val + seg.text.val ≤ bytes.length)
    (htxt : seg.text.val ≤ 65535) :
    ∃ c', arrive.Conn.arrive_open_general bR bM eR eM c seg bytes = ok (.None, c') ∧
      OpenArrivePost lwB lwE c c' ∧
      c'.now = c.now := by
  unfold arrive.Conn.arrive_open_general
  exact arrive_open_general_with_nofin_spec lwB lwE c seg bytes _ 0#u8 false hwf hno_fin hseg htxt

private theorem arrive_open_fast_rx_step {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful bR bM) (lwE : PoolProofs.Lawful eR eM)
    (c c1 c2 : conn.Conn B E) (seg : arrive.Seg) (bytes : Slice U8) (mw : U64)
    (hwf : OpenRowWf lwB lwE c)
    (hseg : seg.at.val + seg.text.val ≤ bytes.length)
    (he0 : c.recv.early.len = 0#usize)
    (htxt_le_win : seg.text.val ≤ c.recv.edge.val - c.recv.next.val)
    (htxt_le_rm : seg.text.val ≤ (lwB.view c.recv.buffer.storage).length - c.recv.buffer.len.val)
    (hmw_lt : mw.val ≤ 1073725440)
    (hc1eq : c1 = { c with has_rx_ack_window := true, last_rx_ack_window := seg.window, send := { c.send with max_window := mw, window := c1.send.window, wl1 := c1.send.wl1, wl2 := c1.send.wl2 } })
    (hwin1 : c1.send.window.val ≤ 1073741824)
    (hc2eq : c2 = { c1 with ts_recent := c2.ts_recent, recv_cold := c2.recv_cold }) :
    ∃ (i14 : Usize) (sl : Slice U8) (taken : Usize) (r : ring.Ring B) (i16 : U64) (c3 : conn.Conn B E),
      seg.at + seg.text = ok i14 ∧
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) bytes { start := seg.at, «end» := i14 } = ok sl ∧
      ring.Ring.write bR bM c2.recv.buffer sl = ok (taken, r) ∧
      c2.recv.next + UScalar.cast .U64 taken = ok i16 ∧
      arrive.Conn.text_taken bR bM eR eM { c2 with changed := true, recv := { c2.recv with next := i16, buffer := r } } = ok c3 ∧
      (c3.recv.next >= seq.LIMIT →
        ∃ c4, arrive.Conn.reset bR bM eR eM c3 = ok c4 ∧ OpenArrivePost lwB lwE c c4 ∧ c4.now = c.now) ∧
      (¬ (c3.recv.next >= seq.LIMIT) → OpenArrivePost lwB lwE c c3 ∧ c3.now = c.now) := by
  have hlen_le_us : bytes.length ≤ Usize.max := by
    have := (Slice.len bytes).hBounds; rw [Slice.len_val] at this
    rw [Usize.max_def]; simp only [Usize.numBits] at *; omega
  obtain ⟨i14, hi14, hi14v⟩ := ok_of_spec
    (UScalar.add_spec (x := seg.at) (y := seg.text) (by rw [usize_max_eq]; omega))
  obtain ⟨sl, hsl, -, hsl_len⟩ := ok_of_spec
    (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
      { start := seg.at, «end» := i14 } bytes
      (by change seg.at.val ≤ i14.val; omega)
      (by change i14.val ≤ bytes.length; omega))
  dsimp only at hsl_len
  have hsl_len' : sl.length = seg.text.val := by rw [hsl_len]; omega
  have hc2_base : c2 = { c with has_rx_ack_window := true, last_rx_ack_window := seg.window, ts_recent := c2.ts_recent, recv_cold := c2.recv_cold, send := { c.send with max_window := mw, window := c1.send.window, wl1 := c1.send.wl1, wl2 := c1.send.wl2 } } := by
    rw [hc2eq, hc1eq]
  have hc2_rx : c2.recv = c.recv := by rw [hc2_base]
  obtain ⟨taken, r, hwr, hwf_r, hcap_r, htv, -, -, -⟩ :=
    ring_write_spec lwB c2.recv.buffer sl (by rw [hc2_rx]; exact hwf.wf_rx)
  have htv_eq : taken.val = seg.text.val := by rw [htv, hsl_len', hc2_rx]; omega
  obtain ⟨i16, hi16, hi16v⟩ := ok_of_spec
    (UScalar.add_spec (x := c2.recv.next) (y := UScalar.cast .U64 taken)
      (by rw [u64_scalar_max_val, cast_usize_u64, hc2_rx]; have := open_hi_u64 hwf; rw [u64_max_val] at this; omega))
  let c2' : conn.Conn B E := { c2 with changed := true, recv := { c2.recv with next := i16, buffer := r } }
  obtain ⟨c3, hc3, hc3eq, hack3, -, -, -, -, hwake3, -⟩ := arrive_text_taken_spec bR bM eR eM c2'
  have hc3_base : c3 = { c with changed := c3.changed, ack_owed := c3.ack_owed, has_rx_ack_window := true, last_rx_ack_window := seg.window, timers := c3.timers, ts_recent := c2.ts_recent, recv_cold := c2.recv_cold, send := { c.send with max_window := mw, window := c1.send.window, wl1 := c1.send.wl1, wl2 := c1.send.wl2 }, recv := { c.recv with next := i16, buffer := r, unacknowledged := c3.recv.unacknowledged } } := by
    rw [hc3eq]; dsimp only [c2']; rw [hc2_base]
  have hsl_idx : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) bytes { start := seg.at, «end» := i14 } = ok sl := by
    rw [Slice.index_SliceIndexRangeUsizeSliceInst]; exact hsl
  refine ⟨i14, sl, taken, r, i16, c3, hi14, hsl_idx, hwr, hi16, hc3, fun hlim_c => ?_, fun hnot_lim => ?_⟩
  · obtain ⟨c4, hc4, hst4, -, hsack4, hrep4, hwf_tx4, hwf_rx4, htx4, hrx4, he4, hs4,
      hrttc4, hrttb4, hgen4, hends4, hnow4⟩ :=
      arrive_reset_sync_full_spec lwB lwE c3 (by rw [hc3_base]; exact open_ne_synr hwf.open_state)
        (by rw [hc3_base]; exact hwf.wf_tx) (by rw [hc3_base]; exact hwf_r)
    exact ⟨c4, hc4, ⟨hwf_tx4, hwf_rx4, by rw [htx4, hc3_base], by rw [hrx4, hc3_base, hcap_r, hc2_rx],
      by rw [he4, hc3_base], by rw [hs4, hc3_base], fun _ => hsack4,
      by rw [hrttc4, hc3_base]; exact hwf.rtt_cfg, by rw [hrttb4, hc3_base]; exact hwf.rtt_b,
      by rw [hgen4, hc3_base], by rw [hends4, hc3_base], fun _ => hrep4, Or.inl hst4⟩,
      by rw [hnow4, hc3_base]⟩
  · have hlt_lim : c3.recv.next.val < seq.LIMIT.val := by have : ¬ seq.LIMIT.val ≤ c3.recv.next.val := hnot_lim; omega
    have hc3_nxt_val : c3.recv.next.val = c.recv.next.val + seg.text.val := by
      rw [hc3_base]; dsimp only; rw [hi16v, cast_usize_u64, hc2_rx, htv_eq]
    have hwf3 : OpenRowWf lwB lwE c3 :=
      { open_state := by rw [hc3_base]; exact hwf.open_state
        wf_tx := by rw [hc3_base]; exact hwf.wf_tx
        wf_rx := by rw [hc3_base]; exact hwf_r
        sack_inv := by unfold SackBoardInv; rw [hc3_base]; exact hwf.sack_inv
        sack_sync := by intro hz; rw [hc3_base] at hz ⊢; exact hwf.sack_sync hz
        early_inv := by
          have hclr := runsInv_clear lwE c3.recv.early c3.recv.next.val
            (min c3.recv.edge.val (c3.recv.next.val + ((lwB.view c3.recv.buffer.storage).length - c3.recv.buffer.len.val)))
          have he0' : c3.recv.early.len = 0#usize := by rw [hc3_base]; exact he0
          have : ({ c3.recv.early with len := 0#usize } : assemble.Runs E) = c3.recv.early := by rw [← he0']
          rwa [this] at hclr
        send_cycle := by rw [hc3_base]; exact hwf.send_cycle
        send_iss_una := by rw [hc3_base]; exact hwf.send_iss_una
        send_una_nxt := by rw [hc3_base]; exact hwf.send_una_nxt
        send_nxt_max := by rw [hc3_base]; exact hwf.send_nxt_max
        send_max_lim := by rw [hc3_base]; exact hwf.send_max_lim
        send_span := by rw [hc3_base]; exact hwf.send_span
        send_win := by rw [hc3_base]; exact hwin1
        send_max_win := by rw [hc3_base]; exact hmw_lt
        send_shift := by rw [hc3_base]; exact hwf.send_shift
        recv_shift := by rw [hc3_base]; exact hwf.recv_shift
        recv_cycle := by rw [hc3_base]; exact hwf.recv_cycle
        recv_irs_nxt := by
          have hirs : c3.recv.irs = c.recv.irs := by rw [hc3_base]
          rw [hirs, hc3_nxt_val]; have := hwf.recv_irs_nxt; omega
        recv_nxt_edge := by
          have hedge : c3.recv.edge = c.recv.edge := by rw [hc3_base]
          rw [hedge, hc3_nxt_val]; have := hwf.recv_nxt_edge; omega
        recv_win := by
          have hedge : c3.recv.edge = c.recv.edge := by rw [hc3_base]
          rw [hedge, hc3_nxt_val]; have := hwf.recv_win; omega
        recv_nxt_lim := hlt_lim
        rtt_cfg := by rw [hc3_base]; exact hwf.rtt_cfg
        rtt_b := by rw [hc3_base]; exact hwf.rtt_b
        cong_wf := by rw [hc3_base]; exact hwf.cong_wf
        tx_cache := by unfold TxChecksumAndMtuOk; rw [hc3_base]; exact hwf.tx_cache }
    have htm3 : c3.timers.wake.val =
        min c3.timers.retransmit.val
          (min c3.timers.ack.val (min c3.timers.time_wait.val (min c3.timers.persist.val c3.timers.idle.val))) ∨
        c3.timers = c.timers := by
      rcases hwake3 with hw | hw
      · exact Or.inl hw
      · right; rw [hw]; dsimp only [c2']; rw [hc2_base]
    exact ⟨⟨hwf3.wf_tx, hwf3.wf_rx, by rw [hc3_base], by rw [hc3_base, hcap_r, hc2_rx],
      by rw [hc3_base], by rw [hc3_base], hwf3.sack_sync, hwf3.rtt_cfg, hwf3.rtt_b,
      by rw [hc3_base], by rw [hc3_base], fun h => by rw [hc3_base]; exact h,
      Or.inr ⟨hwf3, by rw [hc3_base], fun h => hack3 (by dsimp only [c2']; rw [hc2_base]; exact h), htm3⟩⟩,
      by rw [hc3_base]⟩

theorem arrive_open_nofin_spec {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful bR bM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (seg : arrive.Seg) (bytes : Slice U8)
    (hwf : OpenRowWf lwB lwE c)
    (hno_fin : (seg.flags &&& arrive.FIN) = 0#u8)
    (hseg : seg.at.val + seg.text.val ≤ bytes.length)
    (htxt : seg.text.val ≤ 65535) :
    ∃ c', arrive.Conn.arrive_open bR bM eR eM c seg bytes = ok (.None, c') ∧
      OpenArrivePost lwB lwE c c' ∧
      c'.now = c.now := by
  unfold arrive.Conn.arrive_open
  obtain ⟨wnxt, hwnxt, -⟩ := TcpLayerArrive.wire_val c.recv.next
  obtain ⟨paws, hpaws⟩ := arrive_paws_rejects_fields_spec bR bM eR eM c seg.flags seg.stamps
  have hgen := arrive_open_general_nofin_spec lwB lwE c seg bytes hwf hno_fin hseg htxt
  have hos := hwf.open_state
  have heta_c : ({ c with state := c.state, idle := c.idle, agreed := { c.agreed with stamps := c.agreed.stamps }, send := { c.send with fin := c.send.fin } } : conn.Conn B E) = c := rfl
  cases hst : c.state with
  | Closed | Listen | SynSent | SynReceived | Closing | LastAck | TimeWait =>
    simp [IsOpenDataState, hst] at hos
  | FinWait1 | FinWait2 | CloseWait =>
    simp only [lift, bind_ok, uncurry_apply_pair, hwnxt]
    cases hf : c.send.fin <;> cases hid : c.idle <;> cases hts : c.agreed.stamps <;>
      (simp only [bind_ok, uncurry_apply_pair, Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte];
       rw [← hst, ← hf, ← hid, ← hts, heta_c, hpaws, bind_ok]; exact hgen)
  | Established =>
    simp only [lift, bind_ok, uncurry_apply_pair, hwnxt]
    cases hf : c.send.fin with
    | Queued | Sent _ =>
      cases hid : c.idle <;> cases hts : c.agreed.stamps <;>
        (simp only [bind_ok, uncurry_apply_pair, Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte];
         rw [← hst, ← hf, ← hid, ← hts, heta_c, hpaws, bind_ok]; exact hgen)
    | None =>
      cases hid : c.idle with
      | On =>
        cases hts : c.agreed.stamps <;>
          (simp only [bind_ok, uncurry_apply_pair, Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte];
           rw [← hst, ← hf, ← hid, ← hts, heta_c, hpaws, bind_ok]; exact hgen)
      | Off =>
        cases hts : c.agreed.stamps <;>
          (simp only [bind_ok, uncurry_apply_pair, Bool.true_and, Bool.and_true];
           rw [← hst, ← hf, ← hid, ← hts, heta_c, hpaws, bind_ok];
           split
           · rename_i hfast
             have he0 : c.recv.early.len = 0#usize := by
               simp only [Bool.and_eq_true, decide_eq_true_eq] at hfast; exact hfast.1.1.1.1.2
             by_cases htxt_pos : seg.text > 0#usize
             · simp only [htxt_pos, ↓reduceIte, lift, bind_ok]
               obtain ⟨wuna, hwuna, -⟩ := TcpLayerArrive.wire_val c.send.una
               obtain ⟨rwin, hrwin, hrwinv⟩ := receive_window_spec bR bM eR eM c
               obtain ⟨rm, hrm, hrmv⟩ := conn_room_spec eR eM lwB c hwf.wf_rx
               rw [hwuna, bind_ok, hrwin, bind_ok, hrm, bind_ok]
               by_cases hf1 : (((decide (seg.ack = wuna) && decide (c.send.una <= c.send.max)) &&
                   decide (UScalar.cast .U64 seg.text <= rwin)) && decide (UScalar.cast .U64 seg.text <= rm)) = true
               · simp only [hf1, ↓reduceIte, lift, bind_ok]
                 simp only [Bool.and_eq_true, decide_eq_true_eq] at hf1
                 have htxt_le_win : seg.text.val ≤ c.recv.edge.val - c.recv.next.val := by
                   have : (UScalar.cast .U64 seg.text).val ≤ rwin.val := hf1.1.2
                   rw [cast_usize_u64, hrwinv] at this; exact this
                 have htxt_le_rm : seg.text.val ≤ (lwB.view c.recv.buffer.storage).length - c.recv.buffer.len.val := by
                   have : (UScalar.cast .U64 seg.text).val ≤ rm.val := hf1.2
                   rw [cast_usize_u64, hrmv] at this; exact this
                 obtain ⟨offered, hoff, hoffv, -⟩ := ok_of_spec
                   (UScalar.ShiftLeft_spec (core.convert.num.FromU64U16.from seg.window) c.agreed.send_shift
                     (UScalar.size .U64) (by simp only [UScalarTy.numBits]; have := hwf.send_shift; omega) rfl)
                 have hoff_lt : offered.val ≤ 1073725440 := by
                   have hsz : UScalar.size .U64 = 2 ^ 64 := by simp only [UScalar.size, UScalarTy.numBits]
                   have hfw : (core.convert.num.FromU64U16.from seg.window).val = seg.window.val :=
                     core.convert.num.FromU64U16.from_val_eq _
                   have hw16 : seg.window.val < 65536 := by have := seg.window.hBounds; simpa using this
                   have hpow : 2 ^ c.agreed.send_shift.val ≤ 16384 := by
                     have := Nat.pow_le_pow_right (n := 2) (by decide) hwf.send_shift; omega
                   have hmul : seg.window.val * 2 ^ c.agreed.send_shift.val ≤ 65535 * 16384 := Nat.mul_le_mul (by omega) hpow
                   rw [hoffv, hsz, hfw, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega
                 set mw := if offered > c.send.max_window then offered else c.send.max_window
                 have hmw : (if offered > c.send.max_window then ok offered else ok c.send.max_window) = ok mw := by
                   by_cases h : offered > c.send.max_window <;> simp only [h, ↓reduceIte, mw]
                 have hmw_lt : mw.val ≤ 1073725440 := by dsimp only [mw]; split <;> [exact hoff_lt; exact hwf.send_max_win]
                 set c_mw : conn.Conn B E := { c with has_rx_ack_window := true, last_rx_ack_window := seg.window, send := { c.send with max_window := mw } }
                 have hc_mw_eq : c_mw = { c with has_rx_ack_window := true, last_rx_ack_window := seg.window, send := { c.send with max_window := mw } } := rfl
                 obtain ⟨c1, hc1, hc1eq, -, hwin1⟩ :=
                   arrive_update_window_spec bR bM eR eM c_mw c.recv.next c.send.una seg.window hwf.send_shift
                 have hwin1_le : c1.send.window.val ≤ 1073741824 := hwin1 (by rw [hc_mw_eq]; exact hwf.send_win)
                 have hc1eq' : c1 = { c with has_rx_ack_window := true, last_rx_ack_window := seg.window, send := { c.send with max_window := mw, window := c1.send.window, wl1 := c1.send.wl1, wl2 := c1.send.wl2 } } := by
                   rw [hc1eq, hc_mw_eq]
                 rw [hoff, bind_ok, hmw, bind_ok]
                 dsimp only [c_mw] at hc1
                 rw [hc1, bind_ok]
                 have hbind_cont {α β γ : Type} {r0 : γ} {m : Result α} {f : α → Result (γ × β)}
                     {P : α → Prop} {Q : β → Prop}
                     (hm : ∃ a, m = ok a ∧ P a) (hf : ∀ a, P a → ∃ b, f a = ok (r0, b) ∧ Q b) :
                     ∃ b, Std.bind m f = ok (r0, b) ∧ Q b := by
                   obtain ⟨a, ha, hpa⟩ := hm; rw [ha, bind_ok]; exact hf a hpa
                 have hc1_st : c1.agreed.stamps = c.agreed.stamps := by rw [hc1eq']
                 rw [hc1_st, hts]; simp only [bind_ok, uncurry_apply_pair]
                 refine hbind_cont (P := fun (x : U32 × _ × conn.RecvCold) => x.2.1 = c1.recv) ?_ ?_
                 · first
                   | (simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨_, rfl, rfl⟩)
                   | (simp only [↓reduceIte];
                      cases seg.stamps with
                      | none => exact ⟨_, rfl, rfl⟩
                      | some p =>
                        rcases p with ⟨val, echo⟩
                        change ∃ x, (do
                          let (i15, rc1) ← if c1.recv.next <= c1.last_ack_sent then do
                            let b7 ← seq.le32 c1.ts_recent val
                            let (i16, i17) ← if b7 then ok (val, c1.now) else do
                              let i18 ← seq.sub0 c1.now c1.recv_cold.ts_recent_at
                              let i19 ← arrive.TS_IDLE_LIMIT_MS
                              if i18 > i19 then ok (val, c1.now) else ok (c1.ts_recent, c1.recv_cold.ts_recent_at)
                            ok (i16, { c1.recv_cold with ts_recent_at := i17 })
                          else ok (c1.ts_recent, c1.recv_cold)
                          ok (i15, c1.recv, rc1)) = ok x ∧ x.2.1 = c1.recv
                        by_cases hle : c1.recv.next <= c1.last_ack_sent
                        · simp only [hle, ↓reduceIte]
                          have ⟨b7, hb7⟩ : ∃ b : Bool, seq.le32 c1.ts_recent val = ok b := by
                            unfold seq.le32; simp only [lift, bind_ok]; exact ⟨_, rfl⟩
                          rw [hb7, bind_ok]
                          cases b7 with
                          | true => simp only [↓reduceIte, bind_ok, uncurry_apply_pair]; exact ⟨_, rfl, rfl⟩
                          | false =>
                            obtain ⟨d, hd, -⟩ := ok_of_spec (sub0_spec c1.now c1.recv_cold.ts_recent_at)
                            obtain ⟨lim, hlim, -⟩ := arrive_ts_idle_limit_spec
                            simp only [Bool.false_eq_true, ↓reduceIte, hd, hlim, bind_ok]
                            by_cases hgt : d > lim
                            · simp only [hgt, ↓reduceIte, bind_ok, uncurry_apply_pair]; exact ⟨_, rfl, rfl⟩
                            · simp only [hgt, ↓reduceIte, bind_ok, uncurry_apply_pair]; exact ⟨_, rfl, rfl⟩
                        · simp only [hle, ↓reduceIte, bind_ok, uncurry_apply_pair]; exact ⟨_, rfl, rfl⟩)
                 rintro ⟨ts', r_ts, rc'⟩ hr_ts; dsimp only at hr_ts; subst hr_ts; simp only [uncurry_apply_pair]
                 set c1' : conn.Conn B E := { c1 with ts_recent := ts', recv_cold := rc' }
                 obtain ⟨i14, sl, taken, r, i16, c3, hi14, hsl, hwr, hi16, hc3, hlim_t, hlim_f⟩ :=
                   arrive_open_fast_rx_step lwB lwE c c1 c1' seg bytes mw hwf hseg he0 htxt_le_win htxt_le_rm hmw_lt hc1eq' hwin1_le rfl
                 have heta_st : ({ c1 with changed := true, ts_recent := ts', agreed := { c1.agreed with stamps := c.agreed.stamps }, recv := { c1.recv with next := i16, buffer := r }, recv_cold := rc' } : conn.Conn B E) =
                     { c1' with changed := true, recv := { c1'.recv with next := i16, buffer := r } } := by
                   dsimp only [c1']; rw [← hc1_st]
                 dsimp only [c1'] at hwr hi16
                 rw [← hts]
                 simp only [hi14, hsl, hwr, lift, hi16, heta_st, hc3, bind_ok, uncurry_apply_pair]
                 by_cases hlim_c : c3.recv.next >= seq.LIMIT
                 · simp only [hlim_c, ↓reduceIte]
                   obtain ⟨c4, hc4, hpost4, hnow4⟩ := hlim_t hlim_c
                   rw [hc4, bind_ok]; exact ⟨c4, rfl, hpost4, hnow4⟩
                 · simp only [hlim_c, ↓reduceIte]
                   obtain ⟨hpost3, hnow3⟩ := hlim_f hlim_c
                   obtain ⟨u3, hu3, -⟩ := conn_unsent_spec bR bM eR eM c3
                   rw [hu3, bind_ok]
                   have he_o : ({ c3 with owes := true, resend := c3.resend, keep_alive_owed := c3.keep_alive_owed } : conn.Conn B E) = { c3 with owes := true } := rfl
                   have he_n : ({ c3 with resend := c3.resend, keep_alive_owed := c3.keep_alive_owed } : conn.Conn B E) = c3 := rfl
                   cases hr : c3.resend <;> cases hk : c3.keep_alive_owed <;>
                     (simp only [bind_ok, uncurry_apply_pair];
                      split
                      · rw [← hr, ← hk, he_o]; exact ⟨{ c3 with owes := true }, rfl, openArrivePost_with_owes hpost3 true, hnow3⟩
                      · rw [← hr, ← hk, he_n]; exact ⟨c3, rfl, hpost3, hnow3⟩)
               · simp only [hf1, Bool.false_eq_true, ↓reduceIte]; exact hgen
             · simp only [htxt_pos, ↓reduceIte]
               have hlim : seq.LIMIT.val = 4611686018427387904 := by unfold seq.LIMIT; decide
               have huna_lt : c.send.una.val < 2 ^ 62 := by have := hwf.send_una_nxt; have := hwf.send_nxt_max; have := hwf.send_max_lim; omega
               obtain ⟨ack, hack, -⟩ := ok_of_spec (lift_seq_spec c.send.una seg.ack huna_lt)
               rw [hack, bind_ok]
               by_cases hf2 : ((c.send.una < ack) && (ack <= c.send.max)) = true
               · simp only [hf2, ↓reduceIte, lift, bind_ok]
                 simp only [Bool.and_eq_true, decide_eq_true_eq] at hf2
                 obtain ⟨offered, hoff, hoffv, -⟩ := ok_of_spec
                   (UScalar.ShiftLeft_spec (core.convert.num.FromU64U16.from seg.window) c.agreed.send_shift
                     (UScalar.size .U64) (by simp only [UScalarTy.numBits]; have := hwf.send_shift; omega) rfl)
                 have hoff_lt : offered.val ≤ 1073725440 := by
                   have hsz : UScalar.size .U64 = 2 ^ 64 := by simp only [UScalar.size, UScalarTy.numBits]
                   have hfw : (core.convert.num.FromU64U16.from seg.window).val = seg.window.val :=
                     core.convert.num.FromU64U16.from_val_eq _
                   have hw16 : seg.window.val < 65536 := by have := seg.window.hBounds; simpa using this
                   have hpow : 2 ^ c.agreed.send_shift.val ≤ 16384 := by
                     have := Nat.pow_le_pow_right (n := 2) (by decide) hwf.send_shift; omega
                   have hmul : seg.window.val * 2 ^ c.agreed.send_shift.val ≤ 65535 * 16384 := Nat.mul_le_mul (by omega) hpow
                   rw [hoffv, hsz, hfw, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega
                 set mw := if offered > c.send.max_window then offered else c.send.max_window
                 have hmw : (if offered > c.send.max_window then ok offered else ok c.send.max_window) = ok mw := by
                   by_cases h : offered > c.send.max_window <;> simp only [h, ↓reduceIte, mw]
                 have hmw_lt : mw.val ≤ 1073725440 := by dsimp only [mw]; split <;> [exact hoff_lt; exact hwf.send_max_win]
                 set c_mw : conn.Conn B E := { c with has_rx_ack_window := true, last_rx_ack_window := seg.window, send := { c.send with max_window := mw } }
                 have hc_mw_eq : c_mw = { c with has_rx_ack_window := true, last_rx_ack_window := seg.window, send := { c.send with max_window := mw } } := rfl
                 obtain ⟨c1, hc1, hc1eq, hnxt1, hwf_tx1, hst_tx1, -, -, hinv1, hcap1, hsync1, hrtt1, hcg1,
                   hdef1, -, -, -, -, -, hwake1⟩ :=
                   arrive_advance_una_spec lwB lwE c_mw ack seg.stamps
                     (by rw [hc_mw_eq]; exact hwf.wf_tx)
                     (by unfold SackBoardInv; rw [hc_mw_eq]; exact hwf.sack_inv)
                     (by intro hz; rw [hc_mw_eq] at hz ⊢; exact hwf.sack_sync hz)
                     ⟨by rw [hc_mw_eq]; exact hwf.send_iss_una, by rw [hc_mw_eq]; exact hwf.send_una_nxt,
                      by rw [hc_mw_eq]; exact hwf.send_nxt_max, by rw [hc_mw_eq]; exact hwf.send_max_lim⟩
                     (by rw [hc_mw_eq]; exact hwf.send_span)
                     (by rw [hc_mw_eq]; exact Nat.le_of_lt hf2.1) (by rw [hc_mw_eq]; exact hf2.2)
                     (by rw [hc_mw_eq]; exact hwf.cong_wf.1)
                     (by rw [hc_mw_eq]; exact hwf.rtt_cfg) (by rw [hc_mw_eq]; exact hwf.rtt_b)
                 obtain ⟨c2, hc2, hc2eq, hwin2, hc2case⟩ :=
                   take_window_open_spec bR bM eR eM c1 c1.recv.next c.send.una ack offered (Nat.le_of_lt hf2.1)
                     (by omega) (by rw [hc1eq, hc_mw_eq]; exact hwf.send_win)
                 rw [hoff, bind_ok, hmw, bind_ok]
                 dsimp only [c_mw] at hc1
                 rw [hc1, bind_ok, hc2, bind_ok]
                 have hbind_cont {α β γ : Type} {r0 : γ} {m : Result α} {f : α → Result (γ × β)}
                     {P : α → Prop} {Q : β → Prop}
                     (hm : ∃ a, m = ok a ∧ P a) (hf : ∀ a, P a → ∃ b, f a = ok (r0, b) ∧ Q b) :
                     ∃ b, Std.bind m f = ok (r0, b) ∧ Q b := by
                   obtain ⟨a, ha, hpa⟩ := hm; rw [ha, bind_ok]; exact hf a hpa
                 have hc2_st : c2.agreed.stamps = c.agreed.stamps := by rw [hc2eq, hc1eq, hc_mw_eq]
                 rw [hc2_st, hts]; simp only [bind_ok, uncurry_apply_pair]
                 refine hbind_cont (P := fun (x : U32 × _ × conn.RecvCold) => x.2.1 = c2.recv) ?_ ?_
                 · first
                   | (simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨_, rfl, rfl⟩)
                   | (simp only [↓reduceIte];
                      cases seg.stamps with
                      | none => exact ⟨_, rfl, rfl⟩
                      | some p =>
                        rcases p with ⟨val, echo⟩
                        change ∃ x, (do
                          let (i12, rc1) ← if c2.recv.next <= c2.last_ack_sent then do
                            let b7 ← seq.le32 c2.ts_recent val
                            let (i13, i14) ← if b7 then ok (val, c2.now) else do
                              let i15 ← seq.sub0 c2.now c2.recv_cold.ts_recent_at
                              let i16 ← arrive.TS_IDLE_LIMIT_MS
                              if i15 > i16 then ok (val, c2.now) else ok (c2.ts_recent, c2.recv_cold.ts_recent_at)
                            ok (i13, { c2.recv_cold with ts_recent_at := i14 })
                          else ok (c2.ts_recent, c2.recv_cold)
                          ok (i12, c2.recv, rc1)) = ok x ∧ x.2.1 = c2.recv
                        by_cases hle : c2.recv.next <= c2.last_ack_sent
                        · simp only [hle, ↓reduceIte]
                          have ⟨b7, hb7⟩ : ∃ b : Bool, seq.le32 c2.ts_recent val = ok b := by
                            unfold seq.le32; simp only [lift, bind_ok]; exact ⟨_, rfl⟩
                          rw [hb7, bind_ok]
                          cases b7 with
                          | true => simp only [↓reduceIte, bind_ok, uncurry_apply_pair]; exact ⟨_, rfl, rfl⟩
                          | false =>
                            obtain ⟨d, hd, -⟩ := ok_of_spec (sub0_spec c2.now c2.recv_cold.ts_recent_at)
                            obtain ⟨lim, hlim, -⟩ := arrive_ts_idle_limit_spec
                            simp only [Bool.false_eq_true, ↓reduceIte, hd, hlim, bind_ok]
                            by_cases hgt : d > lim
                            · simp only [hgt, ↓reduceIte, bind_ok, uncurry_apply_pair]; exact ⟨_, rfl, rfl⟩
                            · simp only [hgt, ↓reduceIte, bind_ok, uncurry_apply_pair]; exact ⟨_, rfl, rfl⟩
                        · simp only [hle, ↓reduceIte, bind_ok, uncurry_apply_pair]; exact ⟨_, rfl, rfl⟩)
                 rintro ⟨ts', r_ts, rc'⟩ hr_ts; dsimp only at hr_ts; subst hr_ts; simp only [uncurry_apply_pair]
                 set c3 : conn.Conn B E := { c2 with ts_recent := ts', recv_cold := rc' }
                 have hc3_rx : c3.recv = c.recv := by dsimp only [c3]; rw [hc2eq, hc1eq, hc_mw_eq]
                 have hnot_lim : ¬ (c2.recv.next >= seq.LIMIT) := by
                   have : c2.recv = c.recv := by rw [hc2eq, hc1eq, hc_mw_eq]
                   rw [this]; intro hge; have : seq.LIMIT.val ≤ c.recv.next.val := hge; have := hwf.recv_nxt_lim; omega
                 simp only [hnot_lim, ↓reduceIte]
                 have hf2_lo : c.send.una.val < ack.val := hf2.1
                 have hf2_hi : ack.val ≤ c.send.max.val := hf2.2
                 have hwf3 : OpenRowWf lwB lwE c3 :=
                   { open_state := by dsimp only [c3]; rw [hc2eq, hc1eq, hc_mw_eq]; exact hwf.open_state
                     wf_tx := by dsimp only [c3]; rw [hc2eq]; exact hwf_tx1
                     wf_rx := by rw [hc3_rx]; exact hwf.wf_rx
                     sack_inv := by unfold SackBoardInv; dsimp only [c3]; rw [hc2eq]; exact hinv1
                     sack_sync := by
                       rcases hc2case with h | ⟨-, -, hcm⟩
                       · intro hz; dsimp only [c3] at hz ⊢; rw [h] at hz ⊢; exact hsync1 hz
                       · have h2 := sackColdSync_of_coldMaskSound hcm
                         intro hz; dsimp only [c3] at hz ⊢; exact h2 hz
                     early_inv := by rw [hc3_rx]; exact hwf.early_inv
                     send_cycle := by dsimp only [c3]; rw [hc2eq, hc1eq, hc_mw_eq]; exact hwf.send_cycle
                     send_iss_una := by dsimp only [c3]; rw [hc2eq, hc1eq, hc_mw_eq]; dsimp only; have := hwf.send_iss_una; omega
                     send_una_nxt := by dsimp only [c3]; rw [hc2eq]; dsimp only; rw [hc1eq]; dsimp only; rw [hnxt1]; omega
                     send_nxt_max := by dsimp only [c3]; rw [hc2eq]; dsimp only; rw [hc1eq]; dsimp only; rw [hnxt1, hc_mw_eq]; dsimp only; have := hwf.send_nxt_max; omega
                     send_max_lim := by dsimp only [c3]; rw [hc2eq, hc1eq, hc_mw_eq]; exact hwf.send_max_lim
                     send_span := by dsimp only [c3]; rw [hc2eq, hc1eq, hc_mw_eq]; dsimp only; have := hwf.send_span; omega
                     send_win := by dsimp only [c3]; exact hwin2
                     send_max_win := by dsimp only [c3]; rw [hc2eq, hc1eq, hc_mw_eq]; exact hmw_lt
                     send_shift := by dsimp only [c3]; rw [hc2eq, hc1eq, hc_mw_eq]; exact hwf.send_shift
                     recv_shift := by dsimp only [c3]; rw [hc2eq, hc1eq, hc_mw_eq]; exact hwf.recv_shift
                     recv_cycle := by rw [hc3_rx]; exact hwf.recv_cycle
                     recv_irs_nxt := by rw [hc3_rx]; exact hwf.recv_irs_nxt
                     recv_nxt_edge := by rw [hc3_rx]; exact hwf.recv_nxt_edge
                     recv_win := by rw [hc3_rx]; exact hwf.recv_win
                     recv_nxt_lim := by rw [hc3_rx]; exact hwf.recv_nxt_lim
                     rtt_cfg := by dsimp only [c3]; rw [hc2eq, hc1eq, hc_mw_eq]; exact hwf.rtt_cfg
                     rtt_b := by dsimp only [c3]; rw [hc2eq]; exact hrtt1
                     cong_wf := by dsimp only [c3]; rw [hc2eq]; exact hcg1 (by rw [hc_mw_eq]; exact hwf.cong_wf)
                     tx_cache := by unfold TxChecksumAndMtuOk; dsimp only [c3]; rw [hc2eq, hc1eq, hc_mw_eq]; exact hwf.tx_cache }
                 have hpost3 : OpenArrivePost lwB lwE c c3 :=
                   ⟨hwf3.wf_tx, hwf3.wf_rx, by dsimp only [c3]; rw [hc2eq, hst_tx1, hc_mw_eq], by rw [hc3_rx], by rw [hc3_rx],
                    by dsimp only [c3]; rw [hc2eq, hcap1, hc_mw_eq], hwf3.sack_sync, hwf3.rtt_cfg, hwf3.rtt_b,
                    by dsimp only [c3]; rw [hc2eq, hc1eq, hc_mw_eq], by dsimp only [c3]; rw [hc2eq, hc1eq, hc_mw_eq],
                    fun h => by dsimp only [c3]; rw [hc2eq, hc1eq, hc_mw_eq]; exact h,
                    Or.inr ⟨hwf3, by
                        dsimp only [c3]
                        rcases hc2case with h | ⟨-, hd, -⟩
                        · rw [h, hdef1, hc_mw_eq]
                        · rw [hd, hdef1, hc_mw_eq],
                      fun h => by dsimp only [c3]; rw [hc2eq, hc1eq, hc_mw_eq]; exact h,
                      hwake1.elim (fun h => Or.inl (by dsimp only [c3]; rw [hc2eq]; exact h))
                        (fun h => Or.inr (by dsimp only [c3]; rw [hc2eq, h, hc_mw_eq]))⟩⟩
                 have hnow3 : c3.now = c.now := by dsimp only [c3]; rw [hc2eq, hc1eq, hc_mw_eq]
                 have heta_c3 : ({ c2 with ts_recent := ts', agreed := { c2.agreed with stamps := c.agreed.stamps }, recv := c2.recv, recv_cold := rc' } : conn.Conn B E) = c3 := by
                   dsimp only [c3]; rw [← hc2_st]
                 rw [← hts, heta_c3]
                 obtain ⟨u3, hu3, -⟩ := conn_unsent_spec bR bM eR eM c3
                 rw [hu3, bind_ok]
                 have he_o : ({ c2 with owes := true, resend := c2.resend, keep_alive_owed := c2.keep_alive_owed, ts_recent := ts', agreed := { c2.agreed with stamps := c.agreed.stamps }, recv := c2.recv, recv_cold := rc' } : conn.Conn B E) = { c3 with owes := true } := by
                   dsimp only [c3]; rw [← hc2_st]
                 have he_n : ({ c2 with resend := c2.resend, keep_alive_owed := c2.keep_alive_owed, ts_recent := ts', agreed := { c2.agreed with stamps := c.agreed.stamps }, recv := c2.recv, recv_cold := rc' } : conn.Conn B E) = c3 := by
                   dsimp only [c3]; rw [← hc2_st]
                 cases hr : c2.resend <;> cases hk : c2.keep_alive_owed <;>
                   (simp only [bind_ok, uncurry_apply_pair];
                    split
                    · rw [← hr, ← hk, he_o]; exact ⟨{ c3 with owes := true }, rfl, openArrivePost_with_owes hpost3 true, hnow3⟩
                    · rw [← hr, ← hk, he_n]; exact ⟨c3, rfl, hpost3, hnow3⟩)
               · simp only [hf2, Bool.false_eq_true, ↓reduceIte]; exact hgen
           · exact hgen)

theorem arrive_open_with_nofin_spec {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful bR bM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (decoded : fictionet_proto_tcp.segment.Decoded)
    (seg : arrive.Seg) (bytes : Slice U8) (ends : conn.Ends) (ce : Bool) (now : U64)
    (hwf : OpenRowWf lwB lwE c)
    (hno_fin : (seg.flags &&& arrive.FIN) = 0#u8)
    (hseg : seg.at.val + seg.text.val ≤ bytes.length)
    (htxt : seg.text.val ≤ 65535) :
    ∃ c', arrive.Conn.arrive_open_with bR bM eR eM c decoded seg bytes ends ce now = ok (.None, c') ∧
      OpenArrivePost lwB lwE c c' ∧
      c'.now = c.now := by
  unfold arrive.Conn.arrive_open_with
  rw [arrive_can_reopen_time_wait_ne bR bM eR eM c seg (open_ne_tw hwf.open_state), bind_ok]
  simp only [Bool.false_eq_true, ↓reduceIte, arrive_has_spec, bind_ok]
  have heta : ({ c with agreed := { c.agreed with sack := c.agreed.sack, ecn := c.agreed.ecn } } : conn.Conn B E) = c := rfl
  cases he : c.agreed.ecn <;> cases hsk : c.agreed.sack <;>
    (simp only [bind_ok, uncurry_apply_pair];
     rw [← he, ← hsk, heta];
     split
     · exact arrive_open_general_with_nofin_spec lwB lwE c seg bytes decoded.options.sack decoded.options.sack_len ce hwf hno_fin hseg htxt
     · exact arrive_open_nofin_spec lwB lwE c seg bytes hwf hno_fin hseg htxt)

theorem arrive_row_with_open_nofin_spec {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful bR bM) (lwE : PoolProofs.Lawful eR eM)
    (row : conn.Conn B E) (key : Array U8 32#usize) (decoded : fictionet_proto_tcp.segment.Decoded)
    (seg : arrive.Seg) (bytes : Slice U8)
    (net : fictionet_proto_tcp.segment.Network) (sp dp : U16) (ce : Bool) (now : U64)
    (hwf : OpenRowWf lwB lwE row)
    (hno_fin : (seg.flags &&& arrive.FIN) = 0#u8)
    (hseg : seg.at.val + seg.text.val ≤ bytes.length)
    (htxt : seg.text.val ≤ 65535) :
    ∃ reply row', arrive_row_with bR bM eR eM row key decoded seg bytes net sp dp ce now = ok (reply, row') ∧
      OpenArrivePost lwB lwE row row' ∧
      row'.now.val = max now.val row.now.val ∧
      (row'.state ≠ .Closed → reply = .None) := by
  unfold arrive_row_with
  set now' := if now > row.now then now else row.now
  have hnow' : (if now > row.now then ok now else ok row.now) = ok now' := by
    by_cases h : now > row.now <;> simp only [h, ↓reduceIte, now']
  have hnow'v : now'.val = max now.val row.now.val := by
    dsimp only [now']; by_cases h : now > row.now
    · have : row.now.val < now.val := h; simp only [h, ↓reduceIte]; omega
    · have : ¬ row.now.val < now.val := h; simp only [h, ↓reduceIte]; omega
  rw [hnow', bind_ok, seq_reached_spec, bind_ok]
  have htick_step : ∃ row1,
      (if ((row.timers.wake <= now) && (row.timers.wake < seq.FAR)) = true then
         output.Conn.tick bR bM eR eM { row with now := now' } now
       else ok { row with now := now' }) = ok row1 ∧
      OpenArrivePost lwB lwE row row1 ∧
      row1.now.val = max now.val row.now.val := by
    by_cases hw : ((row.timers.wake <= now) && (row.timers.wake < seq.FAR)) = true
    · simp only [hw, ↓reduceIte]
      have hwf_now : OpenRowWf lwB lwE { row with now := now' } :=
        openRowWf_with_meta hwf rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      obtain ⟨r1, hr1, hpost1, hnow1⟩ := output_tick_open_spec lwB lwE { row with now := now' } now hwf_now
      exact ⟨r1, hr1, hpost1, by rw [hnow1]; dsimp only; omega⟩
    · simp only [hw, Bool.false_eq_true, ↓reduceIte]
      exact ⟨{ row with now := now' }, rfl,
        ⟨hwf.wf_tx, hwf.wf_rx, rfl, rfl, rfl, rfl, hwf.sack_sync, hwf.rtt_cfg, hwf.rtt_b,
         rfl, rfl, fun h => h,
         Or.inr ⟨openRowWf_with_meta hwf rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,
           rfl, fun h => h, Or.inr rfl⟩⟩, hnow'v⟩
  obtain ⟨row1, hrow1, hpost1, hnow1⟩ := htick_step
  rw [hrow1, bind_ok]
  obtain ⟨htx1, hrx1, htxc1, hrxc1, hec1, hsc1, hsync1, hrttc1, hrttb1, hgen1, hends1, hrep1, hdisj1⟩ := hpost1
  rcases hdisj1 with hcl1 | ⟨hwf1, hdef1, hack1, hwake1⟩
  · rw [hcl1]
    obtain ⟨rep, hrep, -⟩ := arrive_reset_for_spec seg htxt
    rw [hrep, bind_ok]
    exact ⟨rep, row1, rfl, ⟨htx1, hrx1, htxc1, hrxc1, hec1, hsc1, hsync1, hrttc1, hrttb1,
      hgen1, hends1, hrep1, Or.inl hcl1⟩, hnow1, fun hne => absurd hcl1 hne⟩
  · have hbody : ∃ row3,
        (do let ends ← ends_of net sp dp
            arrive.Conn.arrive_open_with bR bM eR eM row1 decoded seg bytes ends ce now) = ok (.None, row3) ∧
        OpenArrivePost lwB lwE row row3 ∧
        row3.now.val = max now.val row.now.val := by
      obtain ⟨ends, hends_eq, -, -⟩ := ends_of_spec net sp dp
      obtain ⟨row3, hrow3, hpost3, hnow3⟩ :=
        arrive_open_with_nofin_spec lwB lwE row1 decoded seg bytes ends ce now hwf1 hno_fin hseg htxt
      rw [hends_eq, bind_ok, hrow3]
      obtain ⟨htx3, hrx3, htxc3, hrxc3, hec3, hsc3, hsync3, hrttc3, hrttb3, hgen3, hends3, hrep3, hdisj3⟩ := hpost3
      refine ⟨row3, rfl, ⟨htx3, hrx3, htxc3.trans htxc1, hrxc3.trans hrxc1, hec3.trans hec1,
        hsc3.trans hsc1, hsync3, hrttc3, hrttb3, hgen3.trans hgen1, hends3.trans hends1,
        fun h => hrep3 (hrep1 h), ?_⟩, by rw [hnow3]; exact hnow1⟩
      rcases hdisj3 with hcl3 | ⟨hwf3, hdef3, hack3, hwake3⟩
      · exact Or.inl hcl3
      · refine Or.inr ⟨hwf3, hdef3.trans hdef1, fun h => hack3 (hack1 h), ?_⟩
        rcases hwake3 with hw | hw
        · exact Or.inl hw
        · rw [hw]; exact hwake1
    have hos1 := hwf1.open_state
    cases hs1 : row1.state with
    | Closed | Listen | SynSent | SynReceived | Closing | LastAck | TimeWait =>
      simp [IsOpenDataState, hs1] at hos1
    | Established | FinWait1 | FinWait2 | CloseWait =>
      obtain ⟨row3, hrow3, hpost3, hnow3⟩ := hbody
      exact ⟨.None, row3, hrow3, hpost3, hnow3, fun _ => rfl⟩

/-! ## `Tcp.take_general`, `Tcp.take`, and `Tcp.take_with_ce` under Phase 2 arrival -/

/-- Host-level postcondition for `Tcp.take_general` / `Tcp.take` / `Tcp.take_with_ce`
under Phase 2 (`IsOpenDataState row.state`, `hasFin = false`). -/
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
      row' = { row with recv := { row.recv with buffer := { row.recv.buffer with storage := row'.recv.buffer.storage } } } ∧
      RingWf (bufLaw laws) row'.recv.buffer ∧
      ((bufLaw laws).view row'.recv.buffer.storage).length = ((bufLaw laws).view row.recv.buffer.storage).length ∧
      ringBytes (bufLaw laws) row'.recv.buffer = ringBytes (bufLaw laws) row.recv.buffer) ∨
   (arr = .Row at_ ∧
    ∃ row',
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows at_ = ok (some row') ∧
      OpenArrivePost (bufLaw laws) (runsLaw laws) row row' ∧
      row'.now.val = max (max now.val s.clock.val) row.now.val ∧
      (row'.reports.pending = true → row.reports.pending = true ∨ s'.reports_owed = true) ∧
      (row'.state ≠ .Closed → s'.owed = s.owed ∧ s'.owed_len = s.owed_len)))

/-- Writing a row's own state back into it leaves the row unchanged. -/
private theorem conn_with_state_self {B E : Type} (row : conn.Conn B E) (st : conn.State)
    (h : row.state = st) : ({ row with state := st } : conn.Conn B E) = row := by
  subst h; rfl

/-- Writing a row's own state back while setting `now` only sets `now`. -/
private theorem conn_with_state_now {B E : Type} (row : conn.Conn B E) (st : conn.State) (n : U64)
    (h : row.state = st) :
    ({ row with state := st, now := n } : conn.Conn B E) = { row with now := n } := by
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
      (closed = true ↔ row1.state = .Closed) ∧
      (closed = true →
        let r_now := if now1 > row.now then now1 else row.now
        output.Conn.tick
          mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
          mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
          { row with now := r_now } now1 = ok row1) ∧
      (closed = false →
        ∃ r_now, r_now = (if now1 > row.now then now1 else row.now) ∧
          (if ((row.timers.wake <= now1) && (row.timers.wake < seq.FAR)) || ((now1 = seq.FAR) && row.reopen.tw_at_far) then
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
    openRowWf_with_meta hwf rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have hstep : ∃ row1,
      (if ((row.timers.wake <= now1) && (row.timers.wake < seq.FAR)) = true then
         output.Conn.tick
           mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
           mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
           { row with now := now' } now1
       else if (now1 = seq.FAR) && row.reopen.tw_at_far then
         output.Conn.tick
           mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
           mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
           { row with now := now' } now1
       else ok { row with now := now' }) = ok row1 ∧
      OpenArrivePost (bufLaw laws) (runsLaw laws) row row1 ∧
      row1.now.val = max now1.val row.now.val ∧
      (row1.state = .Closed →
        output.Conn.tick
          mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
          mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
          { row with now := now' } now1 = ok row1) := by
    by_cases hw : ((row.timers.wake <= now1) && (row.timers.wake < seq.FAR)) = true
    · simp only [hw, ↓reduceIte]
      obtain ⟨r1, hr1, hpost1, hnow1⟩ := output_tick_open_spec (bufLaw laws) (runsLaw laws) { row with now := now' } now1 hwf_now
      exact ⟨r1, hr1, hpost1, by rw [hnow1]; dsimp only; omega, fun _ => hr1⟩
    · simp only [hw, Bool.false_eq_true, ↓reduceIte]
      by_cases htw : ((now1 = seq.FAR) && row.reopen.tw_at_far) = true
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
  set closed : Bool := match row1.state with | .Closed => true | _ => false with hclosed
  obtain ⟨s1, hs1def⟩ : ∃ s1 : Tcp M Bf Rn Rw Ow, s1 =
      if row1.reports.pending then { s with rows := back (some row1), reports_owed := true }
      else { s with rows := back (some row1) } := ⟨_, rfl⟩
  obtain ⟨s2, hs2def⟩ : ∃ s2 : Tcp M Bf Rn Rw Ow, s2 =
      if row1.retrans.negative_advice_owed then { s1 with advice_owed := true } else s1 := ⟨_, rfl⟩
  have hs2_f : s2.clock = s.clock ∧ s2.key = s.key ∧ s2.turn = s.turn ∧
      s2.owed = s.owed ∧ s2.owed_len = s.owed_len ∧ s2.owed_start = s.owed_start ∧
      s2.deferred_mask = s.deferred_mask ∧ s2.deferred_at = s.deferred_at ∧
      s2.rows = back (some row1) ∧
      (s.reports_owed = true → s2.reports_owed = true) ∧
      (row1.reports.pending = true → s2.reports_owed = true) := by
    subst hs2def hs1def
    cases row1.reports.pending <;> cases row1.retrans.negative_advice_owed <;>
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun h => by first | rfl | exact h,
        fun h => by first | rfl | exact absurd h (by decide)⟩
  -- `row` is an open data row, so it is not SYN-RECEIVED: the captured `was_syn_recv` is false
  -- and the `settle_listen` branch is never taken.
  have hopen : row.state = .Established ∨ row.state = .FinWait1 ∨ row.state = .FinWait2 ∨
      row.state = .CloseWait := by
    have h := hwf.open_state; revert h; cases row.state <;> simp [IsOpenDataState]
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
      cases hst1 : row1.state <;>
        (simp only [bind_ok, uncurry_apply_pair, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
         rw [conn_with_state_self row1 _ hst1]
         cases row1.reports.pending <;> cases row1.retrans.negative_advice_owed <;>
           simp only [Bool.false_eq_true, ↓reduceIte, bind_ok])
  have hcl_iff : closed = true ↔ row1.state = .Closed := by
    cases hst : row1.state <;> simp [closed, hst]
  obtain ⟨h2clk, h2key, h2turn, h2owed, h2olen, h2ost, h2dm, h2da, h2rows, h2rep_m, h2rep_p⟩ := hs2_f
  refine ⟨closed, s2, row1, htr, h2clk, h2key, h2turn, h2owed, h2olen, h2ost, h2dm, h2da,
    h2rep_m, h2rep_p,
    by rw [h2rows]; exact hcnt1,
    fun j hj => by rw [h2rows, hread1 j]; simp only [hj, ↓reduceIte],
    by rw [h2rows, hread1 at_]; simp,
    hpost1, hnow1, hcl_iff, fun hc => hcl_tick (hcl_iff.mp hc), fun _ => ⟨now', rfl, ?_⟩⟩
  by_cases hw : ((row.timers.wake <= now1) && (row.timers.wake < seq.FAR)) = true
  · simp only [hw, Bool.true_or, ↓reduceIte] at hrow1 ⊢; exact hrow1
  · simp only [hw, Bool.false_eq_true, Bool.false_or, ↓reduceIte] at hrow1 ⊢; exact hrow1

theorem tcp_take_general_phase2_spec {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (s : Tcp M Bf Rn Rw Ow) (net : fictionet_proto_tcp.segment.Network)
    (bytes : Slice U8) (sy : Syns) (ce : Bool) (now : U64)
    (decoded : fictionet_proto_tcp.segment.Decoded) (at_ : Usize) (row : conn.Conn Bf Rn)
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hign : syn_ignored decoded.fields.flags sy net = ok false)
    (hfind : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port = ok (some at_))
    (hslot : SlotSome mem s at_ row)
    (hno_fin : (decoded.fields.flags &&& arrive.FIN) = 0#u8)
    (hwf : OpenRowWf (bufLaw laws) (runsLaw laws) row)
    (howed_pos : 0 < ((owedLaw laws).view s.owed).length)
    (howed_ok : ((owedLaw laws).view s.owed).length ≤ Usize.max / 2)
    (howed_le : s.owed_len.val ≤ ((owedLaw laws).view s.owed).length)
    (howed_st : s.owed_start.val < ((owedLaw laws).view s.owed).length)
    (hno_tick_close : ∀ r0,
      let now1 := if now > s.clock then now else s.clock
      let rnow := if now1 > row.now then now1 else row.now
      output.Conn.tick
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        { row with now := rnow } now1 = ok r0 → r0.state ≠ .Closed) :
    ∃ arr s', Tcp.take_general mem s net bytes sy ce now = ok (arr, s') ∧
      Phase2TakePost mem laws s s' now at_ row arr := by
  unfold Tcp.take_general
  rw [tcp_step_clock_spec, bind_ok]
  simp only [uncurry_apply_pair]
  set now1 := if now > s.clock then now else s.clock
  set s1 : Tcp M Bf Rn Rw Ow := if now > s.clock then { s with clock := now } else s
  have hnow1v : now1.val = max now.val s.clock.val := by
    dsimp only [now1]; by_cases h : now > s.clock
    · have : s.clock.val < now.val := h; simp only [h, ↓reduceIte]; omega
    · have : ¬ s.clock.val < now.val := h; simp only [h, ↓reduceIte]; omega
  have hs1_clk : s1.clock.val = max now.val s.clock.val := by
    dsimp only [s1]; by_cases h : now > s.clock
    · have : s.clock.val < now.val := h; simp only [h, ↓reduceIte]; omega
    · have : ¬ s.clock.val < now.val := h; simp only [h, ↓reduceIte]; omega
  have hs1_rows : s1.rows = s.rows := by dsimp only [s1]; split <;> rfl
  have hs1_owed : s1.owed = s.owed ∧ s1.owed_len = s.owed_len ∧ s1.owed_start = s.owed_start := by
    dsimp only [s1]; split <;> exact ⟨rfl, rfl, rfl⟩
  have hs1_meta : s1.key = s.key ∧ s1.turn = s.turn ∧ s1.reports_owed = s.reports_owed ∧
      s1.deferred_mask = s.deferred_mask ∧ s1.deferred_at = s.deferred_at := by
    dsimp only [s1]; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨h20, h65, -, h4do, -⟩ := decode_received_ok_bounds net bytes decoded hdec
  obtain ⟨seg, hseg_eq, -, -, hseg_fl, -, -, -, hseg_txt, hseg_sum⟩ := arrive_seg_of_spec decoded bytes h4do h65
  have hfind1 : Tcp.find_for mem s1 net decoded.fields.source_port decoded.fields.destination_port = ok (some at_) :=
    find_for_congr mem s s1 net _ _ (by rw [hs1_rows]) (fun _ => by rw [hs1_rows]) (some at_) hfind
  rw [hdec, bind_ok]
  dsimp only
  rw [hseg_eq, bind_ok, hseg_fl, hign, bind_ok]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hbind_cont2 {α β γ : Type} {m : Result α} {f : α → Result (β × γ)}
      {P : α → Prop} {Q : β → γ → Prop}
      (hm : ∃ a, m = ok a ∧ P a) (hf : ∀ a, P a → ∃ b c, f a = ok (b, c) ∧ Q b c) :
      ∃ b c, Std.bind m f = ok (b, c) ∧ Q b c := by
    obtain ⟨a, ha, hpa⟩ := hm; rw [ha, bind_ok]; exact hf a hpa
  refine hbind_cont2 (P := fun x : Option (U32 × U32) × Bool × U32 => x.1 = seg.stamps) ?_ ?_
  · cases hst : seg.stamps with
    | none => exact ⟨_, rfl, rfl⟩
    | some p =>
      rcases p with ⟨v, e⟩
      change ∃ x, ok (some (v, e), true, v) = ok x ∧ x.1 = some (v, e)
      exact ⟨_, rfl, rfl⟩
  rintro ⟨ost, ts_pres, ts_ecr⟩ host; dsimp only at host; subst host
  simp only [uncurry_apply_pair, hfind1, bind_ok]
  have hslot1 : SlotSome mem s1 at_ row := by
    obtain ⟨n, hn, hlt, hr⟩ := hslot; exact ⟨n, by rw [hs1_rows]; exact hn, hlt, by rw [hs1_rows]; exact hr⟩
  obtain ⟨closed, s2, row_t, htick_call, hs2_clk, hs2_key, hs2_turn, hs2_owed, hs2_olen, hs2_ost,
    hs2_dm, hs2_da, hs2_rep_m, hs2_rep_p, hs2_cnt, hs2_other, hs2_at, hpost_t, hnow_t, hcl_iff, hcl_tick, -⟩ :=
    tcp_tick_row_for_take_open_spec mem laws s1 at_ row now1 hslot1 hwf
  have hclosed_f : closed = false := by
    cases hc : closed with
    | false => rfl
    | true => exact absurd (hcl_iff.mp hc) (hno_tick_close row_t (hcl_tick hc))
  have hne_cl_t : row_t.state ≠ .Closed := fun h => by have := hcl_iff.mpr h; rw [hclosed_f] at this; cases this
  obtain ⟨htxt, hrxt, htxct, hrxct, hect, hsct, hsynct, hrttct, hrttbt, hgent, hendst, hrept, hdisjt⟩ := hpost_t
  obtain ⟨hwf_t, hdef_t, hack_t, hwake_t⟩ := hdisjt.resolve_left hne_cl_t
  rw [htick_call, bind_ok]; simp only [uncurry_apply_pair, hclosed_f, Bool.false_eq_true, ↓reduceIte]
  rw [(owedLaw laws).as_ref s2.owed, bind_ok]
  obtain ⟨o, back, hrow_r, hmut_r⟩ := laws.rows.1 s2.rows at_
  rw [hs2_at] at hrow_r; obtain rfl := ok_inj hrow_r
  have hseg_eta : ({ seg with stamps := seg.stamps } : arrive.Seg) = seg := rfl
  obtain ⟨reply, row1, harw, hpost1, hnow_r1, hrep_none⟩ :=
    arrive_row_with_open_nofin_spec (bufLaw laws) (runsLaw laws) row_t s2.key decoded seg bytes net
      decoded.fields.source_port decoded.fields.destination_port ce now1 hwf_t
      (by rw [hseg_fl]; exact hno_fin) (by omega) (by omega)
  have hpost_comp : OpenArrivePost (bufLaw laws) (runsLaw laws) row row1 := by
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13⟩ := hpost1
    refine ⟨a1, a2, a3.trans htxct, a4.trans hrxct, a5.trans hect, a6.trans hsct,
      a7, a8, a9, a10.trans hgent, a11.trans hendst, fun h => a12 (hrept h), ?_⟩
    rcases a13 with hcl1 | ⟨hwf1, hdef1, hack1, hwake1⟩
    · exact Or.inl hcl1
    · refine Or.inr ⟨hwf1, hdef1.trans hdef_t, fun h => hack1 (hack_t h), ?_⟩
      rcases hwake1 with h1 | h1
      · exact Or.inl h1
      · rw [h1]; exact hwake_t
  have hnow_comp : row1.now.val = max (max now.val s.clock.val) row.now.val := by
    rw [hnow_r1, hnow_t, hnow1v]; omega
  obtain ⟨tos1, htos1⟩ := conn_tx_tos_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    row1 0#u64 0#u64 arrive.RST
  obtain ⟨hcnt_w, hread_w⟩ := laws.rows.2.1 s2.rows at_ row_t back hmut_r row1
  have hs4_facts : ∀ s4 : Tcp M Bf Rn Rw Ow,
      s4 = (if row1.reports.pending then { s2 with rows := back (some row1), reports_owed := true }
        else { s2 with rows := back (some row1) }) →
      s4.clock = s2.clock ∧ s4.key = s2.key ∧ s4.turn = s2.turn ∧
      s4.owed = s2.owed ∧ s4.owed_len = s2.owed_len ∧ s4.owed_start = s2.owed_start ∧
      s4.deferred_mask = s2.deferred_mask ∧ s4.deferred_at = s2.deferred_at ∧
      s4.rows = back (some row1) ∧
      (s2.reports_owed = true → s4.reports_owed = true) ∧
      (row1.reports.pending = true → s4.reports_owed = true) := by
    intro s4 hs4; subst hs4
    cases row1.reports.pending <;>
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun h => by first | rfl | exact h,
        fun h => by first | rfl | exact absurd h (by decide)⟩
  have hfin_none : ∀ s4 : Tcp M Bf Rn Rw Ow,
      s4 = (if row1.reports.pending then { s2 with rows := back (some row1), reports_owed := true }
        else { s2 with rows := back (some row1) }) →
      ∃ arr s',
        ok (Arrived.Row at_, s4) = ok (arr, s') ∧
        Phase2TakePost mem laws s s' now at_ row arr := by
    intro s4 hs4
    obtain ⟨h4clk, h4key, h4turn, h4owed, h4olen, h4ost, h4dm, h4da, h4rows, h4rep_m, h4rep_p⟩ :=
      hs4_facts s4 hs4
    exact ⟨.Row at_, s4, rfl, by rw [h4clk, hs2_clk]; exact hs1_clk,
      by rw [h4key, hs2_key]; exact hs1_meta.1,
      by rw [h4turn, hs2_turn]; exact hs1_meta.2.1, by rw [h4ost, hs2_ost]; exact hs1_owed.2.2,
      by rw [h4dm, hs2_dm]; exact hs1_meta.2.2.2.1, by rw [h4da, hs2_da]; exact hs1_meta.2.2.2.2,
      by rw [h4owed, hs2_owed, hs1_owed.1],
      by rw [h4owed, h4olen, hs2_owed, hs2_olen, hs1_owed.1, hs1_owed.2.1]; exact howed_le,
      fun h => h4rep_m (hs2_rep_m (by rw [hs1_meta.2.2.1]; exact h)),
      by rw [h4rows, hcnt_w, hs2_cnt, hs1_rows],
      fun j hj => by rw [h4rows, hread_w j]; simp only [hj, ↓reduceIte]; rw [hs2_other j hj, hs1_rows],
      Or.inr (Or.inr ⟨rfl, row1, by rw [h4rows, hread_w at_]; simp, hpost_comp, hnow_comp,
        fun h => Or.inr (h4rep_p h),
        fun _ => ⟨by rw [h4owed, hs2_owed, hs1_owed.1], by rw [h4olen, hs2_olen, hs1_owed.2.1]⟩⟩)⟩
  have hfin_some : ∀ (rst_tos : U8) (rst_hop : Option U8), reply ≠ .None →
      ∀ s4 : Tcp M Bf Rn Rw Ow,
      s4 = (if row1.reports.pending then { s2 with rows := back (some row1), reports_owed := true }
        else { s2 with rows := back (some row1) }) →
      ∃ arr s',
        (do
          let ends ← ends_of net decoded.fields.source_port decoded.fields.destination_port
          let s3 ← Tcp.owe_with_ts mem s4 ends reply rst_tos rst_hop ts_pres 0#u32 ts_ecr
          ok (Arrived.Row at_, s3)) = ok (arr, s') ∧
        Phase2TakePost mem laws s s' now at_ row arr := by
    intro rst_tos rst_hop hne_none s4 hs4
    obtain ⟨h4clk, h4key, h4turn, h4owed, h4olen, h4ost, h4dm, h4da, h4rows, h4rep_m, h4rep_p⟩ :=
      hs4_facts s4 hs4
    obtain ⟨ends, hends_eq, -, -⟩ := ends_of_spec net decoded.fields.source_port decoded.fields.destination_port
    obtain ⟨s3, hs3, hs3eq, how_cap3, how_le3, -, -⟩ := tcp_owe_with_ts_spec mem laws s4 ends reply rst_tos rst_hop ts_pres 0#u32 ts_ecr
      (by rw [h4owed, hs2_owed, hs1_owed.1]; exact howed_pos)
      (by rw [h4owed, hs2_owed, hs1_owed.1]; exact howed_ok)
      (by rw [h4owed, h4olen, hs2_owed, hs2_olen, hs1_owed.1, hs1_owed.2.1]; exact howed_le)
      (by rw [h4owed, h4ost, hs2_owed, hs2_ost, hs1_owed.1, hs1_owed.2.2]; exact howed_st)
    have h3 : s3.clock = s4.clock ∧ s3.key = s4.key ∧ s3.turn = s4.turn ∧
        s3.owed_start = s4.owed_start ∧ s3.deferred_mask = s4.deferred_mask ∧
        s3.deferred_at = s4.deferred_at ∧ s3.rows = s4.rows ∧ s3.reports_owed = s4.reports_owed := by
      rw [hs3eq]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨h3clk, h3key, h3turn, h3ost, h3dm, h3da, h3rows, h3rep⟩ := h3
    rw [hends_eq, bind_ok, hs3, bind_ok]
    exact ⟨.Row at_, s3, rfl, by rw [h3clk, h4clk, hs2_clk]; exact hs1_clk,
      by rw [h3key, h4key, hs2_key]; exact hs1_meta.1,
      by rw [h3turn, h4turn, hs2_turn]; exact hs1_meta.2.1,
      by rw [h3ost, h4ost, hs2_ost]; exact hs1_owed.2.2,
      by rw [h3dm, h4dm, hs2_dm]; exact hs1_meta.2.2.2.1,
      by rw [h3da, h4da, hs2_da]; exact hs1_meta.2.2.2.2,
      by rw [how_cap3, h4owed, hs2_owed, hs1_owed.1], how_le3,
      fun h => by rw [h3rep]; exact h4rep_m (hs2_rep_m (by rw [hs1_meta.2.2.1]; exact h)),
      by rw [h3rows, h4rows, hcnt_w, hs2_cnt, hs1_rows],
      fun j hj => by
        rw [h3rows, h4rows, hread_w j]; simp only [hj, ↓reduceIte]; rw [hs2_other j hj, hs1_rows],
      Or.inr (Or.inr ⟨rfl, row1, by rw [h3rows, h4rows, hread_w at_]; simp, hpost_comp,
        hnow_comp, fun h => Or.inr (by rw [h3rep]; exact h4rep_p h),
        fun hne => absurd (hrep_none hne) hne_none⟩)⟩
  have hslot2 : SlotSome mem s2 at_ row_t := by
    obtain ⟨n, hn, hlt, _⟩ := hslot1; exact ⟨n, by rw [hs2_cnt]; exact hn, hlt, hs2_at⟩
  -- `row_t` is an open data row, so it is not SYN-RECEIVED: the captured `was_syn_recv` is
  -- false and the `settle_listen` branch is never taken.
  have hopen_t : row_t.state = .Established ∨ row_t.state = .FinWait1 ∨
      row_t.state = .FinWait2 ∨ row_t.state = .CloseWait := by
    have h := hwf_t.open_state; revert h; cases row_t.state <;> simp [IsOpenDataState]
  by_cases hfull : s2.owed_len = Slice.len ((owedLaw laws).view s2.owed)
  · rw [ite_eq_left_iff.mpr (fun h => absurd hfull h)]
    simp only [← hseg_fl, hseg_eta]
    rw [row_would_owe_reset_open_data_spec mem s2 at_ row_t seg hslot2 hwf_t.open_state, bind_ok]
    simp only [Bool.false_eq_true, ↓reduceIte, hmut_r, bind_ok, uncurry_apply_pair]
    rcases hopen_t with hst0 | hst0 | hst0 | hst0
    all_goals
      simp only [hst0, bind_ok, uncurry_apply_pair]
      rw [conn_with_state_self row_t _ hst0]
      simp only [harw, bind_ok, uncurry_apply_pair]
      cases row1.state <;>
        (simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, htos1, uncurry_apply_pair, Bool.false_and]
         rw [bind_ite_ok]
         cases hrep_c : reply with
         | None => simp only [bind_ok, ↓reduceIte]; exact hfin_none _ rfl
         | _ =>
           simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]; rw [← hrep_c]
           exact hfin_some _ _ (by simp [hrep_c]) _ rfl)
  · simp only [hfull, ↓reduceIte, ← hseg_fl, hseg_eta, hmut_r, bind_ok, uncurry_apply_pair]
    rcases hopen_t with hst0 | hst0 | hst0 | hst0
    all_goals
      simp only [hst0, bind_ok, uncurry_apply_pair]
      rw [conn_with_state_self row_t _ hst0]
      simp only [harw, bind_ok, uncurry_apply_pair]
      cases row1.state <;>
        (simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, htos1, uncurry_apply_pair, Bool.false_and]
         rw [bind_ite_ok]
         cases hrep_c : reply with
         | None => simp only [bind_ok, ↓reduceIte]; exact hfin_none _ rfl
         | _ =>
           simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]; rw [← hrep_c]
           exact hfin_some _ _ (by simp [hrep_c]) _ rfl)

private theorem tcp_take_fast_rx_data_spec {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (s : Tcp M Bf Rn Rw Ow) (now : U64) (row : conn.Conn Bf Rn) (text : Usize)
    (hwf : OpenRowWf (bufLaw laws) (runsLaw laws) row)
    (he0 : row.recv.early.len = 0#usize)
    (htext_le : text.val ≤ 65535)
    (r_buf : ring.Ring Bf) (row2 : conn.Conn Bf Rn) (rnow mw : U64) (row1 : conn.Conn Bf Rn)
    (hrnowv : rnow.val = max (max now.val s.clock.val) row.now.val)
    (hmw_lt : mw.val ≤ 1073725440)
    (hwf_r : RingWf (bufLaw laws) r_buf)
    (hcap_r : ((bufLaw laws).view r_buf.storage).length = ((bufLaw laws).view row.recv.buffer.storage).length)
    (hlen_r : r_buf.len = row.recv.buffer.len)
    (htxt_le_win : text.val ≤ row.recv.edge.val - row.recv.next.val)
    (htxt_le_rm : text.val ≤ ((bufLaw laws).view row.recv.buffer.storage).length - row.recv.buffer.len.val)
    (hnxt_lt61 : row.recv.next.val < 2 ^ 61)
    (hrow1eq : row1 = { row with has_rx_ack_window := row1.has_rx_ack_window, last_rx_ack_window := row1.last_rx_ack_window, now := rnow, send := { row.send with max_window := mw, window := row1.send.window, wl1 := row1.send.wl1, wl2 := row1.send.wl2 }, recv := { row.recv with buffer := r_buf } })
    (hwin1_le : row1.send.window.val ≤ 1073741824)
    (hrow2eq : row2 = { row1 with ts_recent := row2.ts_recent, recv_cold := row2.recv_cold }) :
    ∃ (i38 : Usize) (i39 : U64) (row3 : conn.Conn Bf Rn),
      row2.recv.buffer.len + text = ok i38 ∧
      row2.recv.next + UScalar.cast .U64 text = ok i39 ∧
      arrive.Conn.text_taken
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        { row2 with changed := true, recv := { row2.recv with next := i39, buffer := { row2.recv.buffer with len := i38 } } } = ok row3 ∧
      OpenArrivePost (bufLaw laws) (runsLaw laws) row row3 ∧
      row3.now.val = max (max now.val s.clock.val) row.now.val ∧
      row3.reports.pending = row.reports.pending := by
  have hr2_base : row2 = { row with has_rx_ack_window := row1.has_rx_ack_window, last_rx_ack_window := row1.last_rx_ack_window, now := rnow, ts_recent := row2.ts_recent, recv_cold := row2.recv_cold, send := { row.send with max_window := mw, window := row1.send.window, wl1 := row1.send.wl1, wl2 := row1.send.wl2 }, recv := { row.recv with buffer := r_buf } } := by
    rw [hrow2eq, hrow1eq]
  have hr2_rx : row2.recv = { row.recv with buffer := r_buf } := by rw [hr2_base]
  have hlen2_eq : row2.recv.buffer.len = row.recv.buffer.len := by rw [hr2_rx]; exact hlen_r
  have hcap2_eq : ((bufLaw laws).view row2.recv.buffer.storage).length =
      ((bufLaw laws).view row.recv.buffer.storage).length := by rw [hr2_rx]; exact hcap_r
  have hcap_le_half : ((bufLaw laws).view row.recv.buffer.storage).length ≤ Usize.max / 2 := hwf.wf_rx.1
  have hlen_le_cap : row.recv.buffer.len.val ≤ ((bufLaw laws).view row.recv.buffer.storage).length := hwf.wf_rx.2.1
  obtain ⟨i38, hi38, hi38v⟩ := ok_of_spec
    (UScalar.add_spec (x := row2.recv.buffer.len) (y := text) (by rw [usize_max_eq, hlen2_eq]; omega))
  obtain ⟨i39, hi39, hi39v⟩ := ok_of_spec
    (UScalar.add_spec (x := row2.recv.next) (y := UScalar.cast .U64 text)
      (by rw [u64_scalar_max_val, cast_usize_u64, hr2_rx]; dsimp only; omega))
  have hlim : seq.LIMIT.val = 4611686018427387904 := by unfold seq.LIMIT; decide
  have hi39_lim : i39.val < seq.LIMIT.val := by rw [hi39v, cast_usize_u64, hr2_rx]; dsimp only; omega
  have hwf_rx_new : RingWf (bufLaw laws) { row2.recv.buffer with len := i38 } := by
    have hwf2_r : RingWf (bufLaw laws) row2.recv.buffer := by rw [hr2_rx]; exact hwf_r
    refine ⟨hwf2_r.1, by dsimp only; rw [hi38v, hlen2_eq, hcap2_eq]; omega,
      hwf2_r.2.2.1, fun hz => ⟨(hwf2_r.2.2.2 hz).1, by dsimp only; rw [hi38v, hlen2_eq]; rw [hcap2_eq] at hz; omega⟩⟩
  set row2' : conn.Conn Bf Rn :=
    { row2 with changed := true, recv := { row2.recv with next := i39, buffer := { row2.recv.buffer with len := i38 } } }
  obtain ⟨row3, hrow3, hrow3eq, hack3, -, -, -, -, hwake3, -⟩ := arrive_text_taken_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst row2'
  have hr3_base : row3 = { row with has_rx_ack_window := row1.has_rx_ack_window, last_rx_ack_window := row1.last_rx_ack_window, now := rnow, changed := row3.changed, ack_owed := row3.ack_owed, timers := row3.timers, ts_recent := row2.ts_recent, recv_cold := row2.recv_cold, send := { row.send with max_window := mw, window := row1.send.window, wl1 := row1.send.wl1, wl2 := row1.send.wl2 }, recv := { row.recv with next := i39, buffer := { r_buf with len := i38 }, unacknowledged := row3.recv.unacknowledged } } := by
    rw [hrow3eq]; dsimp only [row2']; rw [hr2_base]
  have hr3_wf : OpenRowWf (bufLaw laws) (runsLaw laws) row3 :=
    { open_state := by rw [hr3_base]; exact hwf.open_state
      wf_tx := by rw [hr3_base]; exact hwf.wf_tx
      wf_rx := by rw [hrow3eq]; exact hwf_rx_new
      sack_inv := by unfold SackBoardInv; rw [hr3_base]; exact hwf.sack_inv
      sack_sync := by intro hz; rw [hr3_base] at hz ⊢; exact hwf.sack_sync hz
      early_inv := by
        have hclr := runsInv_clear (runsLaw laws) row3.recv.early row3.recv.next.val
          (min row3.recv.edge.val (row3.recv.next.val + (((bufLaw laws).view row3.recv.buffer.storage).length - row3.recv.buffer.len.val)))
        have he0' : row3.recv.early.len = 0#usize := by rw [hr3_base]; exact he0
        have : ({ row3.recv.early with len := 0#usize } : assemble.Runs Rn) = row3.recv.early := by rw [← he0']
        rwa [this] at hclr
      send_cycle := by rw [hr3_base]; exact hwf.send_cycle
      send_iss_una := by rw [hr3_base]; exact hwf.send_iss_una
      send_una_nxt := by rw [hr3_base]; exact hwf.send_una_nxt
      send_nxt_max := by rw [hr3_base]; exact hwf.send_nxt_max
      send_max_lim := by rw [hr3_base]; exact hwf.send_max_lim
      send_span := by rw [hr3_base]; exact hwf.send_span
      send_win := by rw [hr3_base]; exact hwin1_le
      send_max_win := by rw [hr3_base]; exact hmw_lt
      send_shift := by rw [hr3_base]; exact hwf.send_shift
      recv_shift := by rw [hr3_base]; exact hwf.recv_shift
      recv_cycle := by rw [hr3_base]; exact hwf.recv_cycle
      recv_irs_nxt := by rw [hr3_base]; dsimp only; rw [hi39v, cast_usize_u64, hr2_rx]; dsimp only; have := hwf.recv_irs_nxt; omega
      recv_nxt_edge := by rw [hr3_base]; dsimp only; rw [hi39v, cast_usize_u64, hr2_rx]; dsimp only; have := hwf.recv_nxt_edge; omega
      recv_win := by rw [hr3_base]; dsimp only; rw [hi39v, cast_usize_u64, hr2_rx]; dsimp only; have := hwf.recv_win; omega
      recv_nxt_lim := by rw [hr3_base]; exact hi39_lim
      rtt_cfg := by rw [hr3_base]; exact hwf.rtt_cfg
      rtt_b := by rw [hr3_base]; exact hwf.rtt_b
      cong_wf := by rw [hr3_base]; exact hwf.cong_wf
      tx_cache := by unfold TxChecksumAndMtuOk; rw [hr3_base]; exact hwf.tx_cache }
  refine ⟨i38, i39, row3, hi38, hi39, hrow3,
    ⟨hr3_wf.wf_tx, hr3_wf.wf_rx,
     by rw [hr3_base], by rw [hr3_base]; exact hcap_r, by rw [hr3_base], by rw [hr3_base],
     hr3_wf.sack_sync, hr3_wf.rtt_cfg, hr3_wf.rtt_b, by rw [hr3_base], by rw [hr3_base],
     fun h => by rw [hr3_base]; exact h,
     Or.inr ⟨hr3_wf, by rw [hr3_base], fun h => hack3 (by dsimp only [row2']; rw [hr2_base]; exact h), ?_⟩⟩,
    by rw [hr3_base]; exact hrnowv, by rw [hr3_base]⟩
  rcases hwake3 with hw | hw
  · exact Or.inl hw
  · right; rw [hw]; dsimp only [row2']; rw [hr2_base]

private theorem tcp_take_fast_ack_post_spec {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (s : Tcp M Bf Rn Rw Ow) (now : U64) (row row0 row1 row2 row3 : conn.Conn Bf Rn)
    (rnow mw ack : U64)
    (hwf : OpenRowWf (bufLaw laws) (runsLaw laws) row)
    (hrnowv : rnow.val = max (max now.val s.clock.val) row.now.val)
    (hmw_lt : mw.val ≤ 1073725440)
    (hack_lo : row.send.una.val < ack.val) (hack_hi : ack.val ≤ row.send.max.val)
    (hrow0_eq : row0 = { row with has_rx_ack_window := row0.has_rx_ack_window, last_rx_ack_window := row0.last_rx_ack_window, now := rnow, send := { row.send with max_window := mw } })
    (hrow1eq : row1 = { row0 with changed := true, send := { row0.send with una := ack, next := row1.send.next, buffer := row1.send.buffer }, sacked := row1.sacked, congestion := row1.congestion, rtt := row1.rtt, retrans := row1.retrans, karn := row1.karn, timers := row1.timers, resend := row1.resend, outstanding_since := row1.outstanding_since, cold_mask := row1.cold_mask, reopen := row1.reopen, send_cold := row1.send_cold, cc := { row0.cc with cubic := row1.cc.cubic } })
    (hnxt1 : row1.send.next.val = max row0.send.next.val ack.val)
    (hwf_tx1 : RingWf (bufLaw laws) row1.send.buffer)
    (hst_tx1 : ((bufLaw laws).view row1.send.buffer.storage).length = ((bufLaw laws).view row0.send.buffer.storage).length)
    (hinv1 : SackBoardInv (runsLaw laws) row1)
    (hcap1 : ((runsLaw laws).view row1.sacked.rows).length = ((runsLaw laws).view row0.sacked.rows).length)
    (hsync1 : SackColdSync row1)
    (hrtt1 : (RttProofs.tcp row1.rtt).Bounded)
    (hcg1 : CongestionWf row0.congestion row0.cc.cubic → CongestionWf row1.congestion row1.cc.cubic)
    (hdef1 : (row1.cold_mask.val &&& conn.COLD_DEFERRED.val) = (row0.cold_mask.val &&& conn.COLD_DEFERRED.val))
    (hwake1 : row1.timers.wake.val = min row1.timers.retransmit.val (min row1.timers.ack.val (min row1.timers.time_wait.val (min row1.timers.persist.val row1.timers.idle.val))) ∨ row1.timers = row0.timers)
    (hrow2eq : row2 = { row1 with
      send := { row1.send with window := row2.send.window, wl1 := row2.send.wl1, wl2 := row2.send.wl2 }
      cold_mask := row2.cold_mask, probe_answered := row2.probe_answered,
      outstanding_since := row2.outstanding_since, retrans := row2.retrans })
    (hrow2case : row2 = { row1 with send := { row1.send with window := row2.send.window, wl1 := row2.send.wl1, wl2 := row2.send.wl2 } } ∨
      (row2.send.window = 0#u64 ∧
        (row2.cold_mask.val &&& conn.COLD_DEFERRED.val) = (row1.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
        ColdMaskSound row2))
    (hwin2_le : row2.send.window.val ≤ 1073741824)
    (hrow3eq : row3 = { row2 with ts_recent := row3.ts_recent, recv_cold := row3.recv_cold }) :
    OpenArrivePost (bufLaw laws) (runsLaw laws) row row3 ∧
    row3.now.val = max (max now.val s.clock.val) row.now.val ∧
    row3.reports.pending = row.reports.pending := by
  have hr3_rx : row3.recv = row.recv := by rw [hrow3eq, hrow2eq, hrow1eq, hrow0_eq]
  have hr3_wf : OpenRowWf (bufLaw laws) (runsLaw laws) row3 :=
    { open_state := by rw [hrow3eq, hrow2eq, hrow1eq, hrow0_eq]; exact hwf.open_state
      wf_tx := by rw [hrow3eq, hrow2eq]; exact hwf_tx1
      wf_rx := by rw [hr3_rx]; exact hwf.wf_rx
      sack_inv := by unfold SackBoardInv; rw [hrow3eq, hrow2eq]; exact hinv1
      sack_sync := by
        rcases hrow2case with h | ⟨-, -, hcm⟩
        · intro hz; rw [hrow3eq, h] at hz ⊢; exact hsync1 hz
        · have h2 := sackColdSync_of_coldMaskSound hcm
          intro hz; rw [hrow3eq] at hz ⊢; exact h2 hz
      early_inv := by rw [hr3_rx]; exact hwf.early_inv
      send_cycle := by rw [hrow3eq, hrow2eq, hrow1eq, hrow0_eq]; exact hwf.send_cycle
      send_iss_una := by rw [hrow3eq, hrow2eq, hrow1eq, hrow0_eq]; dsimp only; have := hwf.send_iss_una; omega
      send_una_nxt := by rw [hrow3eq, hrow2eq]; dsimp only; rw [hrow1eq]; dsimp only; rw [hnxt1]; omega
      send_nxt_max := by rw [hrow3eq, hrow2eq]; dsimp only; rw [hrow1eq]; dsimp only; rw [hnxt1, hrow0_eq]; dsimp only; have := hwf.send_nxt_max; omega
      send_max_lim := by rw [hrow3eq, hrow2eq, hrow1eq, hrow0_eq]; exact hwf.send_max_lim
      send_span := by rw [hrow3eq, hrow2eq, hrow1eq, hrow0_eq]; dsimp only; have := hwf.send_span; omega
      send_win := by rw [hrow3eq]; exact hwin2_le
      send_max_win := by rw [hrow3eq, hrow2eq, hrow1eq, hrow0_eq]; exact hmw_lt
      send_shift := by rw [hrow3eq, hrow2eq, hrow1eq, hrow0_eq]; exact hwf.send_shift
      recv_shift := by rw [hrow3eq, hrow2eq, hrow1eq, hrow0_eq]; exact hwf.recv_shift
      recv_cycle := by rw [hr3_rx]; exact hwf.recv_cycle
      recv_irs_nxt := by rw [hr3_rx]; exact hwf.recv_irs_nxt
      recv_nxt_edge := by rw [hr3_rx]; exact hwf.recv_nxt_edge
      recv_win := by rw [hr3_rx]; exact hwf.recv_win
      recv_nxt_lim := by rw [hr3_rx]; exact hwf.recv_nxt_lim
      rtt_cfg := by rw [hrow3eq, hrow2eq, hrow1eq, hrow0_eq]; exact hwf.rtt_cfg
      rtt_b := by rw [hrow3eq, hrow2eq]; exact hrtt1
      cong_wf := by rw [hrow3eq, hrow2eq]; exact hcg1 (by rw [hrow0_eq]; exact hwf.cong_wf)
      tx_cache := by unfold TxChecksumAndMtuOk; rw [hrow3eq, hrow2eq, hrow1eq, hrow0_eq]; exact hwf.tx_cache }
  exact ⟨⟨hr3_wf.wf_tx, hr3_wf.wf_rx, by rw [hrow3eq, hrow2eq, hst_tx1, hrow0_eq], by rw [hr3_rx], by rw [hr3_rx],
    by rw [hrow3eq, hrow2eq, hcap1, hrow0_eq], hr3_wf.sack_sync, hr3_wf.rtt_cfg, hr3_wf.rtt_b,
    by rw [hrow3eq, hrow2eq, hrow1eq, hrow0_eq], by rw [hrow3eq, hrow2eq, hrow1eq, hrow0_eq],
    fun h => by rw [hrow3eq, hrow2eq, hrow1eq, hrow0_eq]; exact h,
    Or.inr ⟨hr3_wf, by
        rcases hrow2case with h | ⟨-, hd, -⟩
        · rw [hrow3eq, h, hdef1, hrow0_eq]
        · rw [hrow3eq]; dsimp only; rw [hd, hdef1, hrow0_eq],
      fun h => by rw [hrow3eq, hrow2eq, hrow1eq, hrow0_eq]; exact h,
      hwake1.elim (fun h => Or.inl (by rw [hrow3eq, hrow2eq]; exact h))
        (fun h => Or.inr (by rw [hrow3eq, hrow2eq, h, hrow0_eq]))⟩⟩,
    by rw [hrow3eq, hrow2eq, hrow1eq, hrow0_eq]; exact hrnowv,
    by rw [hrow3eq, hrow2eq, hrow1eq, hrow0_eq]⟩

theorem tcp_take_phase2_spec {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (s : Tcp M Bf Rn Rw Ow) (net : fictionet_proto_tcp.segment.Network)
    (bytes : Slice U8) (sy : Syns) (now : U64)
    (decoded : fictionet_proto_tcp.segment.Decoded) (at_ : Usize) (row : conn.Conn Bf Rn)
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hign : syn_ignored decoded.fields.flags sy net = ok false)
    (hfind : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port = ok (some at_))
    (hslot : SlotSome mem s at_ row)
    (hno_fin : (decoded.fields.flags &&& arrive.FIN) = 0#u8)
    (hwf : OpenRowWf (bufLaw laws) (runsLaw laws) row)
    (howed_pos : 0 < ((owedLaw laws).view s.owed).length)
    (howed_ok : ((owedLaw laws).view s.owed).length ≤ Usize.max / 2)
    (howed_le : s.owed_len.val ≤ ((owedLaw laws).view s.owed).length)
    (howed_st : s.owed_start.val < ((owedLaw laws).view s.owed).length)
    (hno_tick_close : ∀ r0,
      let now1 := if now > s.clock then now else s.clock
      let rnow := if now1 > row.now then now1 else row.now
      output.Conn.tick
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        { row with now := rnow } now1 = ok r0 → r0.state ≠ .Closed) :
    ∃ arr s', Tcp.take mem s net bytes sy now = ok (arr, s') ∧
      Phase2TakePost mem laws s s' now at_ row arr := by
  unfold Tcp.take
  rw [tcp_step_clock_spec, bind_ok]
  simp only [uncurry_apply_pair]
  set now1 := if now > s.clock then now else s.clock
  set s1 : Tcp M Bf Rn Rw Ow := if now > s.clock then { s with clock := now } else s
  have hnow1v : now1.val = max now.val s.clock.val := by
    dsimp only [now1]; by_cases h : now > s.clock
    · have : s.clock.val < now.val := h; simp only [h, ↓reduceIte]; omega
    · have : ¬ s.clock.val < now.val := h; simp only [h, ↓reduceIte]; omega
  have hs1_clk : s1.clock.val = max now.val s.clock.val := by
    dsimp only [s1]; by_cases h : now > s.clock
    · have : s.clock.val < now.val := h; simp only [h, ↓reduceIte]; omega
    · have : ¬ s.clock.val < now.val := h; simp only [h, ↓reduceIte]; omega
  have hs1_rows : s1.rows = s.rows := by dsimp only [s1]; split <;> rfl
  have hs1_owed : s1.owed = s.owed ∧ s1.owed_len = s.owed_len ∧ s1.owed_start = s.owed_start := by
    dsimp only [s1]; split <;> exact ⟨rfl, rfl, rfl⟩
  have hs1_meta : s1.key = s.key ∧ s1.turn = s.turn ∧ s1.reports_owed = s.reports_owed ∧
      s1.deferred_mask = s.deferred_mask ∧ s1.deferred_at = s.deferred_at := by
    dsimp only [s1]; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  have htg_fallback : ∀ (s_alt : Tcp M Bf Rn Rw Ow),
      s_alt.clock = now1 → s_alt.key = s.key → s_alt.turn = s.turn →
      s_alt.owed = s.owed → s_alt.owed_len = s.owed_len → s_alt.owed_start = s.owed_start →
      s_alt.reports_owed = s.reports_owed → s_alt.deferred_mask = s.deferred_mask →
      s_alt.deferred_at = s.deferred_at →
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s_alt.rows =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows →
      (∀ j, mem.fictionet_corelayerRowsSelf_RowsConnInst.row s_alt.rows j =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j) →
      ∃ arr s', Tcp.take_general mem s_alt net bytes sy false now1 = ok (arr, s') ∧
        Phase2TakePost mem laws s s' now at_ row arr := by
    intro s_alt hclk hkey hturn how howlen howst hrep hdm hda hcnt hrow_eq
    have hfind_alt : Tcp.find_for mem s_alt net decoded.fields.source_port decoded.fields.destination_port = ok (some at_) :=
      find_for_congr mem s s_alt net _ _ hcnt hrow_eq (some at_) hfind
    have hslot_alt : SlotSome mem s_alt at_ row := by
      obtain ⟨n, hn, hlt, hr⟩ := hslot; exact ⟨n, by rw [hcnt]; exact hn, hlt, by rw [hrow_eq]; exact hr⟩
    obtain ⟨arr, s', htg, hpost⟩ := tcp_take_general_phase2_spec mem laws s_alt net bytes sy false now1
      decoded at_ row hdec hign hfind_alt hslot_alt hno_fin hwf
      (by rw [how]; exact howed_pos) (by rw [how]; exact howed_ok)
      (by rw [how, howlen]; exact howed_le) (by rw [how, howst]; exact howed_st)
      (by
        intro r0
        dsimp only
        intro htk
        have heq_now : (if now1 > s_alt.clock then now1 else s_alt.clock) = now1 := by
          rw [hclk]; split <;> rfl
        rw [heq_now] at htk
        exact hno_tick_close r0 htk)
    refine ⟨arr, s', htg, ?_⟩
    obtain ⟨p_clk, p_key, p_turn, p_st, p_dm, p_da, p_ocap, p_ole, p_rep, p_cnt, p_other, p_disj⟩ := hpost
    have hmax_idem : max now1.val s_alt.clock.val = max now.val s.clock.val := by rw [hclk, hnow1v]; omega
    refine ⟨by rw [p_clk, hmax_idem], by rw [p_key, hkey], by rw [p_turn, hturn], by rw [p_st, howst],
      by rw [p_dm, hdm], by rw [p_da, hda], by rw [p_ocap, how], p_ole,
      fun h => p_rep (by rw [hrep]; exact h), by rw [p_cnt, hcnt],
      fun j hj => by rw [p_other j hj, hrow_eq j], ?_⟩
    rcases p_disj with ⟨harr, h_o, h_ol, h_rep, hfull, h_at⟩ |
      ⟨harr, h_o, h_ol, h_rep, row', h_at, h_eq, h_wf, h_cap, h_rb⟩ |
      ⟨harr, row', h_at, h_post, h_now, h_rep, h_cl⟩
    · left
      exact ⟨harr, by rw [h_o, how], by rw [h_ol, howlen], by rw [h_rep, hrep],
        by rw [howlen, how] at hfull; exact hfull, h_at⟩
    · right; left; exact ⟨harr, by rw [h_o, how], by rw [h_ol, howlen], by rw [h_rep, hrep], row', h_at, h_eq, h_wf, h_cap, h_rb⟩
    · right; right; exact ⟨harr, row', h_at, h_post, by rw [h_now, hmax_idem], h_rep,
        fun hne => by obtain ⟨h1, h2⟩ := h_cl hne; exact ⟨by rw [h1, how], by rw [h2, howlen]⟩⟩
  have hs1_clk_eq : s1.clock = now1 := by dsimp only [s1, now1]; split <;> rfl
  obtain ⟨h20, h65, -, -, hports⟩ := decode_received_ok_bounds net bytes decoded hdec
  have hge20 : Slice.len bytes >= 20#usize := by
    have hlv : (Slice.len bytes).val = bytes.length := Slice.len_val _
    have h20v : (20#usize).val = 20 := rfl
    change 20#usize ≤ Slice.len bytes
    change (20#usize).val ≤ (Slice.len bytes).val
    omega
  simp only [hge20, ↓reduceIte]
  obtain ⟨w0, hw0⟩ := be32_spec bytes 0#usize (by have : (0#usize).val = 0 := rfl; omega)
  obtain ⟨i1, hi1, -⟩ := ok_of_spec (UScalar.ShiftRight_IScalar_spec (x := w0) (y := 16#i32) (by decide) (by simp only [UScalarTy.numBits]; decide))
  obtain ⟨hsp_eq, hdp_eq⟩ := hports w0 i1 hw0 hi1
  obtain ⟨seq_w, hseq_w⟩ := be32_spec bytes 4#usize (by have : (4#usize).val = 4 := rfl; omega)
  obtain ⟨ack_w, hack_w⟩ := be32_spec bytes 8#usize (by have : (8#usize).val = 8 := rfl; omega)
  obtain ⟨w3, hw3⟩ := be32_spec bytes 12#usize (by have : (12#usize).val = 12 := rfl; omega)
  obtain ⟨i3, hi3, hi3v, -⟩ := ok_of_spec (UScalar.ShiftRight_IScalar_spec (x := w3) (y := 28#i32) (by decide) (by simp only [UScalarTy.numBits]; decide))
  obtain ⟨i4, hi4, -⟩ := ok_of_spec (UScalar.ShiftRight_IScalar_spec (x := w3) (y := 16#i32) (by decide) (by simp only [UScalarTy.numBits]; decide))
  obtain ⟨w4, hw4⟩ := be32_spec bytes 16#usize (by have : (16#usize).val = 16 := rfl; omega)
  have hi3_lt16 : i3.val < 16 := by
    have hw3lt : w3.val < 2 ^ 32 := w3.bv.isLt
    have h28 : (28#i32).toNat = 28 := by decide
    rw [hi3v, Nat.shiftRight_eq_div_pow, h28]; omega
  simp only [hw0, hi1, lift, hseq_w, hack_w, hw3, hi3, hi4, hw4, bind_ok]
  set data_off := UScalar.cast .Usize i3
  have hdo_val : data_off.val = i3.val := by
    rw [UScalar.cast_val_eq]
    have hge := usize_max_ge; rw [Usize.max_def] at hge
    rcases System.Platform.numBits_eq with h | h <;>
      simp only [UScalarTy.numBits, Usize.numBits, h] at hge ⊢ <;>
      exact Nat.mod_eq_of_lt (by omega)
  have h4s : (4#usize).val = 4 := rfl
  obtain ⟨hdr_len, hhdr_len, hhdr_lenv⟩ := ok_of_spec
    (UScalar.mul_spec (x := data_off) (y := 4#usize) (by rw [usize_max_eq, hdo_val, h4s]; have := usize_max_ge; omega))
  simp only [hhdr_len, lift, bind_ok]
  set flags := UScalar.cast .U8 (i4 &&& 255#u32)
  set window := UScalar.cast .U16 (w3 &&& 65535#u32)
  by_cases hhdr_ok : (((decide (data_off = 5#usize) || decide (data_off = 8#usize)) &&
      decide (hdr_len <= Slice.len bytes)) &&
      decide ((flags &&& ((((((arrive.SYN ||| arrive.RST) ||| arrive.FIN) ||| arrive.URG) |||
        arrive.ECE) ||| arrive.CWR) ||| arrive.ACK)) = arrive.ACK)) = true
  · simp only [hhdr_ok, ↓reduceIte]
    have hfind1 : Tcp.find_for mem s1 net (UScalar.cast .U16 i1) (UScalar.cast .U16 (w0 &&& 65535#u32)) = ok (some at_) := by
      rw [hsp_eq, hdp_eq]
      exact find_for_congr mem s s1 net _ _ (by rw [hs1_rows]) (fun _ => by rw [hs1_rows]) (some at_) hfind
    rw [hfind1, bind_ok]
    obtain ⟨o, back, hrow_r, hmut_r⟩ := laws.rows.1 s1.rows at_
    obtain ⟨_, _, _, hrow_some⟩ := hslot
    rw [hs1_rows, hrow_some] at hrow_r; obtain rfl := ok_inj hrow_r
    simp only [hmut_r, bind_ok, uncurry_apply_pair]
    obtain ⟨wnxt, hwnxt, -⟩ := TcpLayerArrive.wire_val row.recv.next
    obtain ⟨hcnt_id, hread_id⟩ := laws.rows.2.1 s1.rows at_ row back hmut_r row
    have hfb_row : ∃ arr s', Tcp.take_general mem { s1 with rows := back (some row) } net bytes sy false now1 = ok (arr, s') ∧
        Phase2TakePost mem laws s s' now at_ row arr := by
      refine htg_fallback { s1 with rows := back (some row) } hs1_clk_eq hs1_meta.1 hs1_meta.2.1
        hs1_owed.1 hs1_owed.2.1 hs1_owed.2.2 hs1_meta.2.2.1 hs1_meta.2.2.2.1 hs1_meta.2.2.2.2
        (by rw [hcnt_id, hs1_rows]) (fun j => ?_)
      rw [hread_id j, hs1_rows]
      by_cases hje : j = at_
      · subst hje; simp [hrow_some]
      · simp [hje]
    have hhdr_le_bytes : hdr_len.val ≤ bytes.length := by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hhdr_ok
      have h : hdr_len.val ≤ (Slice.len bytes).val := hhdr_ok.1.2
      rwa [Slice.len_val] at h
    have htx_lt : row.tx_base_sum.val < 2 ^ 38 := by
      obtain ⟨⟨pc, hpc, hsum⟩, -⟩ := hwf.tx_cache
      have hpclt := pseudo_const_lt hpc
      have hlp : row.ends.local_port.val < 65536 := by have := row.ends.local_port.hBounds; simpa using this
      have hrp : row.ends.remote_port.val < 65536 := by have := row.ends.remote_port.hBounds; simpa using this
      omega
    have hf32 : ∀ x : U32, (core.convert.num.FromU64U32.from x).val < 2 ^ 32 := fun x => by
      rw [core.convert.num.FromU64U32.from_val_eq]; exact x.bv.isLt
    have hbl64 : (UScalar.cast .U64 (Slice.len bytes)).val = bytes.length := by
      rw [cast_usize_u64, Slice.len_val]
    obtain ⟨i20, hi20, hi20v⟩ := ok_of_spec
      (UScalar.add_spec (x := row.tx_base_sum) (y := UScalar.cast .U64 (Slice.len bytes))
        (by rw [u64_scalar_max_val, hbl64]; omega))
    have := hf32 seq_w; have := hf32 ack_w; have := hf32 w3; have := hf32 w4
    obtain ⟨i22, hi22, hi22v⟩ := ok_of_spec
      (UScalar.add_spec (x := i20) (y := core.convert.num.FromU64U32.from seq_w) (by rw [u64_scalar_max_val]; omega))
    obtain ⟨i24, hi24, hi24v⟩ := ok_of_spec
      (UScalar.add_spec (x := i22) (y := core.convert.num.FromU64U32.from ack_w) (by rw [u64_scalar_max_val]; omega))
    obtain ⟨i26, hi26, hi26v⟩ := ok_of_spec
      (UScalar.add_spec (x := i24) (y := core.convert.num.FromU64U32.from w3) (by rw [u64_scalar_max_val]; omega))
    obtain ⟨i28, hi28, hi28v⟩ := ok_of_spec
      (UScalar.add_spec (x := i26) (y := core.convert.num.FromU64U32.from w4) (by rw [u64_scalar_max_val]; omega))
    obtain ⟨text, htext, htextv, -⟩ := ok_of_spec
      (UScalar.sub_spec (x := Slice.len bytes) (y := hdr_len) (by rw [Slice.len_val]; exact hhdr_le_bytes))
    have htext_le : text.val ≤ 65535 := by rw [htextv, Slice.len_val]; omega
    have hmk_post_gen : ∀ (row3 row4 : conn.Conn Bf Rn),
        OpenArrivePost (bufLaw laws) (runsLaw laws) row row3 →
        row3.now.val = max (max now.val s.clock.val) row.now.val →
        row3.reports.pending = row.reports.pending →
        (row4 = row3 ∨ row4 = { row3 with owes := true }) →
        Phase2TakePost mem laws s { s1 with rows := back (some row4) } now at_ row (.Row at_) := by
      intro row3 row4 hpost3 hnow3 hrep3_eq hr4
      obtain ⟨hcnt4, hread4⟩ := laws.rows.2.1 s1.rows at_ row back hmut_r row4
      have hpost4 : OpenArrivePost (bufLaw laws) (runsLaw laws) row row4 := by
        rcases hr4 with rfl | rfl
        · exact hpost3
        · exact openArrivePost_with_owes hpost3 true
      have hnow4 : row4.now.val = max (max now.val s.clock.val) row.now.val := by
        rcases hr4 with rfl | rfl <;> exact hnow3
      have hrep4_eq : row4.reports.pending = row.reports.pending := by
        rcases hr4 with rfl | rfl <;> exact hrep3_eq
      exact ⟨hs1_clk, hs1_meta.1, hs1_meta.2.1, hs1_owed.2.2, hs1_meta.2.2.2.1, hs1_meta.2.2.2.2,
        by rw [hs1_owed.1], by rw [hs1_owed.1, hs1_owed.2.1]; exact howed_le,
        fun h => by rw [hs1_meta.2.2.1]; exact h, by rw [hcnt4, hs1_rows],
        fun j hj => by rw [hread4 j, hs1_rows]; simp only [hj, ↓reduceIte],
        Or.inr (Or.inr ⟨rfl, row4, by rw [hread4 at_]; simp, hpost4, hnow4,
          fun h => Or.inl (hrep4_eq ▸ h), fun _ => ⟨hs1_owed.1, hs1_owed.2.1⟩⟩)⟩
    have hos := hwf.open_state
    cases hst : row.state with
    | Closed | Listen | SynSent | SynReceived | Closing | LastAck | TimeWait =>
      simp [IsOpenDataState, hst] at hos
    | FinWait1 | FinWait2 | CloseWait =>
      simp only [bind_ok, uncurry_apply_pair, hwnxt]
      have heta_row : ({ row with state := row.state, idle := row.idle, send := { row.send with fin := row.send.fin } } : conn.Conn Bf Rn) = row := rfl
      cases hf : row.send.fin <;> cases hid : row.idle <;>
        (simp only [bind_ok, uncurry_apply_pair, seq_reached_spec, Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte];
         rw [← hst, ← hf, ← hid, heta_row]; exact hfb_row)
    | Established =>
      simp only [bind_ok, uncurry_apply_pair, hwnxt]
      have heta_row : ({ row with state := row.state, idle := row.idle, send := { row.send with fin := row.send.fin } } : conn.Conn Bf Rn) = row := rfl
      cases hf : row.send.fin with
      | Queued | Sent _ =>
        cases hid : row.idle <;>
          (simp only [bind_ok, uncurry_apply_pair, seq_reached_spec, Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte];
           rw [← hst, ← hf, ← hid, heta_row]; exact hfb_row)
      | None =>
        cases hid : row.idle with
        | On =>
          simp only [bind_ok, uncurry_apply_pair, seq_reached_spec, Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
          rw [← hst, ← hf, ← hid, heta_row]; exact hfb_row
        | Off =>
          simp only [bind_ok, uncurry_apply_pair, seq_reached_spec, Bool.true_and, Bool.and_true]
          have heta_row' : ({ row with state := .Established, idle := .Off, send := { row.send with fin := .None } } : conn.Conn Bf Rn) = row := by
            rw [← hst, ← hf, ← hid]
          cases hb3 : (decide (row.timers.wake <= now1) && decide (row.timers.wake < seq.FAR)) with
          | true =>
            simp only [not_true_eq_false, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte, heta_row']
            exact hfb_row
          | false =>
            simp only [Bool.false_eq_true, not_false_eq_true, decide_true, Bool.and_true]
            by_cases hfg : ((((decide (Slice.len bytes <= row.tx_max_len) && decide (seq_w = wnxt)) &&
                decide (row.recv.early.len = 0#usize)) && decide (row.send.window > 0#u64)) &&
                decide (window > 0#u16)) = true
            swap
            · simp only [hfg, Bool.false_eq_true, ↓reduceIte, heta_row']; exact hfb_row
            simp only [hfg, ↓reduceIte, heta_row']
            have hbind_cont2 {α β γ : Type} {m : Result α} {f : α → Result (β × γ)}
                {P : α → Prop} {Q : β → γ → Prop}
                (hm : ∃ a, m = ok a ∧ P a) (hf : ∀ a, P a → ∃ b c, f a = ok (b, c) ∧ Q b c) :
                ∃ b c, Std.bind m f = ok (b, c) ∧ Q b c := by
              obtain ⟨a, ha, hpa⟩ := hm; rw [ha, bind_ok]; exact hf a hpa
            refine hbind_cont2
              (P := fun x : conn.Agreed × Bool × U64 × Option (U32 × U32) => x.1 = row.agreed ∧ x.2.2.1.val < 3 * 2 ^ 32) ?_ ?_
            · by_cases hdo8 : data_off = 8#usize
              · simp only [hdo8, ↓reduceIte]
                have h32 : 32 ≤ bytes.length := by
                  have h8 : (8#usize).val = 8 := rfl
                  have : data_off.val = 8 := by rw [hdo8]; exact h8
                  rw [hhdr_lenv, h4s, this] at hhdr_le_bytes; omega
                obtain ⟨o0, ho0⟩ := be32_spec bytes 20#usize (by have : (20#usize).val = 20 := rfl; omega)
                obtain ⟨o11, ho11⟩ := be32_spec bytes 24#usize (by have : (24#usize).val = 24 := rfl; omega)
                obtain ⟨o2, ho2⟩ := be32_spec bytes 28#usize (by have : (28#usize).val = 28 := rfl; omega)
                have hlo0 := hf32 o0; have hlo1 := hf32 o11; have hlo2 := hf32 o2
                obtain ⟨i20o, hi20o, hi20ov⟩ := ok_of_spec
                  (UScalar.add_spec (x := core.convert.num.FromU64U32.from o0) (y := core.convert.num.FromU64U32.from o11)
                    (by rw [u64_scalar_max_val]; omega))
                obtain ⟨os, hos, hosv⟩ := ok_of_spec
                  (UScalar.add_spec (x := i20o) (y := core.convert.num.FromU64U32.from o2)
                    (by rw [u64_scalar_max_val]; omega))
                have hts_parse : ∃ ok_ts ts,
                    (if o0 = 16844810#u32 then ok (true, some (o11, o2))
                     else do
                       let i22 ← o0 >>> 16#i32
                       let i23 ← lift (UScalar.cast .U16 o2)
                       if (i22 = 2058#u32) && (i23 = 0#u16) then do
                         let i24 ← o0 <<< 16#i32
                         let i25 ← o11 >>> 16#i32
                         let i26 ← lift (i24 ||| i25)
                         let i27 ← o11 <<< 16#i32
                         let i28 ← o2 >>> 16#i32
                         let i29 ← lift (i27 ||| i28)
                         ok (true, some (i26, i29))
                       else ok (false, none)) = ok (ok_ts, ts) := by
                  by_cases hm : o0 = 16844810#u32
                  · simp only [hm, ↓reduceIte]; exact ⟨true, some (o11, o2), rfl⟩
                  · simp only [hm, ↓reduceIte]
                    obtain ⟨i22o, hi22o, -⟩ := ok_of_spec (UScalar.ShiftRight_IScalar_spec (x := o0) (y := 16#i32) (by decide) (by simp only [UScalarTy.numBits]; decide))
                    simp only [hi22o, lift, bind_ok]
                    by_cases hm2 : (decide (i22o = 2058#u32) && decide (UScalar.cast .U16 o2 = 0#u16)) = true
                    · simp only [hm2, ↓reduceIte]
                      obtain ⟨i24o, hi24o, -, -⟩ := ok_of_spec (UScalar.ShiftLeft_IScalar_spec o0 16#i32 (UScalar.size .U32) (by decide) (by simp only [UScalarTy.numBits]; decide) rfl)
                      obtain ⟨i25o, hi25o, -⟩ := ok_of_spec (UScalar.ShiftRight_IScalar_spec (x := o11) (y := 16#i32) (by decide) (by simp only [UScalarTy.numBits]; decide))
                      obtain ⟨i27o, hi27o, -, -⟩ := ok_of_spec (UScalar.ShiftLeft_IScalar_spec o11 16#i32 (UScalar.size .U32) (by decide) (by simp only [UScalarTy.numBits]; decide) rfl)
                      obtain ⟨i28o, hi28o, -⟩ := ok_of_spec (UScalar.ShiftRight_IScalar_spec (x := o2) (y := 16#i32) (by decide) (by simp only [UScalarTy.numBits]; decide))
                      simp only [hi24o, hi25o, lift, hi27o, hi28o, bind_ok]
                      exact ⟨true, some (i24o ||| i25o, i27o ||| i28o), rfl⟩
                    · simp only [hm2, Bool.false_eq_true, ↓reduceIte]; exact ⟨false, none, rfl⟩
                obtain ⟨ok_ts, ts, hts_eq⟩ := hts_parse
                simp only [lift, bind_ok] at hts_eq
                obtain ⟨b4, hb4⟩ := arrive_paws_rejects_fields_spec
                  mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
                  mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
                  row flags ts
                simp only [ho0, ho11, ho2, lift, hi20o, hos, hts_eq, hb4, bind_ok, uncurry_apply_pair]
                cases ok_ts <;> cases b4 <;> simp only [Bool.false_eq_true, ↓reduceIte, bind_ok, uncurry_apply_pair] <;>
                  exact ⟨_, rfl, rfl, show os.val < 3 * 2 ^ 32 by omega⟩
              · simp only [hdo8, ↓reduceIte]
                cases hst_ts : row.agreed.stamps <;>
                  (simp only [bind_ok, uncurry_apply_pair];
                   have : ({ row.agreed with stamps := row.agreed.stamps } : conn.Agreed) = row.agreed := rfl;
                   rw [← hst_ts, this]; exact ⟨_, rfl, rfl, show (0#u64).val < 3 * 2 ^ 32 by decide⟩)
            rintro ⟨a_opt, opt_ok, opt_sum, stamps⟩ ⟨ha_opt, hopt_lt⟩
            dsimp only at ha_opt hopt_lt; subst ha_opt
            simp only [uncurry_apply_pair]
            obtain ⟨hdr_tot, hhdr_tot, -⟩ := ok_of_spec
              (UScalar.add_spec (x := i28) (y := opt_sum) (by rw [u64_scalar_max_val]; omega))
            have he0 : row.recv.early.len = 0#usize := by
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hfg; exact hfg.1.1.2
            have heta_row_a : ({ row with state := .Established, idle := .Off, agreed := row.agreed, send := { row.send with fin := .None } } : conn.Conn Bf Rn) = row := by
              rw [← hst, ← hf, ← hid]
            by_cases hop : opt_ok = true
            · simp only [hop, ↓reduceIte, lift, bind_ok, hi20, hi22, hi24, hi26, hi28, hhdr_tot, htext, heta_row_a]
              by_cases htxt_pos : text > 0#usize
              · simp only [htxt_pos, ↓reduceIte, lift, bind_ok]
                obtain ⟨wuna, hwuna, -⟩ := TcpLayerArrive.wire_val row.send.una
                obtain ⟨rwin, hrwin, hrwinv⟩ := receive_window_spec
                  mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
                  mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst row
                obtain ⟨rm, hrm, hrmv⟩ := conn_room_spec
                  mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
                  (bufLaw laws) row hwf.wf_rx
                obtain ⟨i33, hi33, hi33v, -⟩ := ok_of_spec
                  (UScalar.ShiftRight_IScalar_spec (x := row.recv.next) (y := 61#i32) (by decide) (by simp only [UScalarTy.numBits]; decide))
                rw [hwuna, bind_ok, hrwin, bind_ok, hrm, bind_ok, hi33, bind_ok]
                by_cases hf1 : ((((decide (ack_w = wuna) && decide (row.send.una <= row.send.max)) &&
                    decide (UScalar.cast .U64 text <= rwin)) && decide (UScalar.cast .U64 text <= rm)) &&
                    decide (i33 = 0#u64)) = true
                · simp only [hf1, ↓reduceIte]
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at hf1
                  have htxt_le_win : text.val ≤ row.recv.edge.val - row.recv.next.val := by
                    have : (UScalar.cast .U64 text).val ≤ rwin.val := hf1.1.1.2
                    rw [cast_usize_u64, hrwinv] at this; exact this
                  have htxt_le_rm : text.val ≤ ((bufLaw laws).view row.recv.buffer.storage).length - row.recv.buffer.len.val := by
                    have : (UScalar.cast .U64 text).val ≤ rm.val := hf1.1.2
                    rw [cast_usize_u64, hrmv] at this; exact this
                  have hnxt_lt61 : row.recv.next.val < 2 ^ 61 := by
                    have h0 : i33.val = 0 := congrArg UScalar.val hf1.2
                    have h61 : (61#i32).toNat = 61 := by decide
                    rw [hi33v, Nat.shiftRight_eq_div_pow, h61] at h0; omega
                  obtain ⟨sum0, hsum0, -⟩ := ok_of_spec (CodecMeaning.of_total_spec hdr_tot)
                  obtain ⟨sl, hsl, -, hsl_len⟩ := ok_of_spec
                    (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec
                      { start := hdr_len } bytes (by change hdr_len.val ≤ bytes.length; exact hhdr_le_bytes))
                  dsimp only at hsl_len
                  have hsl_len' : sl.length = text.val := by rw [hsl_len, htextv, Slice.len_val]
                  obtain ⟨r_buf, sum1, hcif, hwf_r, hcap_r, hst_r, hlen_r, -, hrb_r, -⟩ :=
                    ring_copy_into_free_spec (bufLaw laws) row.recv.buffer sum0 sl hwf.wf_rx
                      (by rw [hsl_len']; exact htxt_le_rm) (by rw [hsl_len']; have := usize_max_ge; omega)
                  obtain ⟨chk, hchk, -⟩ := ok_of_spec (CodecMeaning.value_spec sum1)
                  simp only [hsum0, Slice.index_SliceIndexRangeFromUsizeSliceInst, hsl, hcif, hchk,
                    bind_ok, uncurry_apply_pair]
                  by_cases hbadchk : chk != 0#u16
                  · simp only [hbadchk, ↓reduceIte]
                    set row_d : conn.Conn Bf Rn := { row with recv := { row.recv with buffer := r_buf } }
                    have hrb_eq : ({ row with state := .Established, idle := .Off, agreed := row.agreed, send := { row.send with fin := .None }, recv := { row.recv with buffer := r_buf } } : conn.Conn Bf Rn) = row_d := by
                      dsimp only [row_d]; rw [← hst, ← hf, ← hid]
                    rw [hrb_eq]
                    obtain ⟨hcnt_d, hread_d⟩ := laws.rows.2.1 s1.rows at_ row back hmut_r row_d
                    exact ⟨.Dropped, { s1 with rows := back (some row_d) }, rfl,
                      hs1_clk, hs1_meta.1, hs1_meta.2.1, hs1_owed.2.2, hs1_meta.2.2.2.1, hs1_meta.2.2.2.2,
                      by rw [hs1_owed.1], by rw [hs1_owed.1, hs1_owed.2.1]; exact howed_le,
                      fun h => by rw [hs1_meta.2.2.1]; exact h, by rw [hcnt_d, hs1_rows],
                      fun j hj => by rw [hread_d j, hs1_rows]; simp only [hj, ↓reduceIte],
                      Or.inr (Or.inl ⟨rfl, hs1_owed.1, hs1_owed.2.1, hs1_meta.2.2.1, row_d,
                        by rw [hread_d at_]; simp, by dsimp only [row_d]; congr 1; congr 1; rw [← hst_r, ← hlen_r],
                        hwf_r, hcap_r, hrb_r⟩)⟩
                  · simp only [hbadchk, Bool.false_eq_true, ↓reduceIte]
                    set rnow := if now1 > row.now then now1 else row.now
                    have hrnow : (if now1 > row.now then ok now1 else ok row.now) = ok rnow := by
                      by_cases h : now1 > row.now <;> simp only [h, ↓reduceIte, rnow]
                    have hrnowv : rnow.val = max (max now.val s.clock.val) row.now.val := by
                      dsimp only [rnow]; by_cases h : now1 > row.now
                      · have : row.now.val < now1.val := h; simp only [h, ↓reduceIte]; omega
                      · have : ¬ row.now.val < now1.val := h; simp only [h, ↓reduceIte]; omega
                    obtain ⟨offered, hoff, hoffv, -⟩ := ok_of_spec
                      (UScalar.ShiftLeft_spec (core.convert.num.FromU64U16.from window) row.agreed.send_shift
                        (UScalar.size .U64) (by simp only [UScalarTy.numBits]; have := hwf.send_shift; omega) rfl)
                    have hoff_lt : offered.val ≤ 1073725440 := by
                      have hsz : UScalar.size .U64 = 2 ^ 64 := by simp only [UScalar.size, UScalarTy.numBits]
                      have hfw : (core.convert.num.FromU64U16.from window).val = window.val :=
                        core.convert.num.FromU64U16.from_val_eq _
                      have hw16 : window.val < 65536 := by have := window.hBounds; simpa using this
                      have hpow : 2 ^ row.agreed.send_shift.val ≤ 16384 := by
                        have := Nat.pow_le_pow_right (n := 2) (by decide) hwf.send_shift; omega
                      have hmul : window.val * 2 ^ row.agreed.send_shift.val ≤ 65535 * 16384 := Nat.mul_le_mul (by omega) hpow
                      rw [hoffv, hsz, hfw, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega
                    set mw := if offered > row.send.max_window then offered else row.send.max_window
                    have hmw : (if offered > row.send.max_window then ok offered else ok row.send.max_window) = ok mw := by
                      by_cases h : offered > row.send.max_window <;> simp only [h, ↓reduceIte, mw]
                    have hmw_lt : mw.val ≤ 1073725440 := by dsimp only [mw]; split <;> [exact hoff_lt; exact hwf.send_max_win]
                    set row0 : conn.Conn Bf Rn :=
                      { row with state := .Established, idle := .Off, has_rx_ack_window := true, last_rx_ack_window := window, now := rnow, agreed := row.agreed, send := { row.send with max_window := mw, fin := .None }, recv := { row.recv with buffer := r_buf } }
                    have hrow0_eq : row0 = { row with has_rx_ack_window := true, last_rx_ack_window := window, now := rnow, send := { row.send with max_window := mw }, recv := { row.recv with buffer := r_buf } } := by
                      dsimp only [row0]; rw [← hst, ← hf, ← hid]
                    obtain ⟨row1, hrow1, hrow1eq, hwin1_case⟩ := arrive_update_window_scaled_spec
                      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
                      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
                      row0 row.recv.next row.send.una offered
                    have hwin1_le : row1.send.window.val ≤ 1073741824 := by
                      rcases hwin1_case with hw | hw
                      · rw [hw]; omega
                      · rw [hw, hrow0_eq]; exact hwf.send_win
                    have hrow1eq' : row1 = { row with has_rx_ack_window := row1.has_rx_ack_window, last_rx_ack_window := row1.last_rx_ack_window, now := rnow, send := { row.send with max_window := mw, window := row1.send.window, wl1 := row1.send.wl1, wl2 := row1.send.wl2 }, recv := { row.recv with buffer := r_buf } } := by
                      rw [hrow1eq, hrow0_eq]
                    dsimp only [row0] at hrow1
                    rw [hrnow, bind_ok, hoff, bind_ok, hmw, bind_ok, hrow1, bind_ok]
                    refine hbind_cont2 (P := fun x : conn.Stamps × Bool => x.1 = row1.agreed.stamps) ?_ ?_
                    · cases hst1 : row1.agreed.stamps <;> exact ⟨_, rfl, rfl⟩
                    rintro ⟨s2, b4⟩ hs2; dsimp only at hs2; subst hs2; simp only [uncurry_apply_pair]
                    refine hbind_cont2 (P := fun (x : U32 × _ × conn.RecvCold) => x.2.1 = row1.recv) ?_ ?_
                    · cases b4 with
                      | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨_, rfl, rfl⟩
                      | true =>
                        simp only [↓reduceIte]
                        cases stamps with
                        | none => exact ⟨_, rfl, rfl⟩
                        | some p =>
                          rcases p with ⟨val, echo⟩
                          change ∃ x, (do
                            let (i39, rc1) ← if row1.recv.next <= row1.last_ack_sent then do
                              let b5 ← seq.le32 row1.ts_recent val
                              let (i40, i41) ← if b5 then ok (val, row1.now) else do
                                let i42 ← seq.sub0 row1.now row1.recv_cold.ts_recent_at
                                let i43 ← arrive.TS_IDLE_LIMIT_MS
                                if i42 > i43 then ok (val, row1.now) else ok (row1.ts_recent, row1.recv_cold.ts_recent_at)
                              ok (i40, { row1.recv_cold with ts_recent_at := i41 })
                            else ok (row1.ts_recent, row1.recv_cold)
                            ok (i39, row1.recv, rc1)) = ok x ∧ x.2.1 = row1.recv
                          by_cases hle : row1.recv.next <= row1.last_ack_sent
                          · simp only [hle, ↓reduceIte]
                            have ⟨b5, hb5⟩ : ∃ b : Bool, seq.le32 row1.ts_recent val = ok b := by
                              unfold seq.le32; simp only [lift, bind_ok]; exact ⟨_, rfl⟩
                            rw [hb5, bind_ok]
                            cases b5 with
                            | true => simp only [↓reduceIte, bind_ok, uncurry_apply_pair]; exact ⟨_, rfl, rfl⟩
                            | false =>
                              obtain ⟨d, hd, -⟩ := ok_of_spec (sub0_spec row1.now row1.recv_cold.ts_recent_at)
                              obtain ⟨lim, hlim, -⟩ := arrive_ts_idle_limit_spec
                              simp only [Bool.false_eq_true, ↓reduceIte, hd, hlim, bind_ok]
                              by_cases hgt : d > lim
                              · simp only [hgt, ↓reduceIte, bind_ok, uncurry_apply_pair]; exact ⟨_, rfl, rfl⟩
                              · simp only [hgt, ↓reduceIte, bind_ok, uncurry_apply_pair]; exact ⟨_, rfl, rfl⟩
                          · simp only [hle, ↓reduceIte, bind_ok, uncurry_apply_pair]; exact ⟨_, rfl, rfl⟩
                    rintro ⟨ts', r1_ts, rc'⟩ hr1_ts; dsimp only at hr1_ts; subst hr1_ts; simp only [uncurry_apply_pair]
                    set row1' : conn.Conn Bf Rn := { row1 with ts_recent := ts', recv_cold := rc' }
                    obtain ⟨i39, i40, row3, hi39, hi40, hrow3, hpost3, hnow3, hrep3⟩ :=
                      tcp_take_fast_rx_data_spec mem laws s now row text hwf he0 htext_le r_buf row1' rnow mw row1
                        hrnowv hmw_lt hwf_r hcap_r hlen_r htxt_le_win htxt_le_rm hnxt_lt61 hrow1eq' hwin1_le rfl
                    have heta_r1 : ({ row1 with changed := true, ts_recent := ts', agreed := { row1.agreed with stamps := row1.agreed.stamps }, recv := { row1.recv with next := i40, buffer := { row1.recv.buffer with len := i39 } }, recv_cold := rc' } : conn.Conn Bf Rn) =
                        { row1' with changed := true, recv := { row1'.recv with next := i40, buffer := { row1'.recv.buffer with len := i39 } } } := rfl
                    rw [hi39, bind_ok, hi40, bind_ok, heta_r1, hrow3, bind_ok]
                    cases hao : row3.ack_owed with
                    | true =>
                      simp only [↓reduceIte]
                      have he_a : ({ row3 with owes := true, ack_owed := true } : conn.Conn Bf Rn) = { row3 with owes := true } := by rw [← hao]
                      rw [he_a]
                      exact ⟨.Row at_, _, rfl, hmk_post_gen row3 _ hpost3 hnow3 hrep3 (Or.inr rfl)⟩
                    | false =>
                      simp only [Bool.false_eq_true, ↓reduceIte]
                      obtain ⟨u3, hu3, -⟩ := conn_unsent_spec
                        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
                        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst row3
                      rw [hu3, bind_ok]
                      have he_o : ({ row3 with owes := true, ack_owed := false, resend := row3.resend, keep_alive_owed := row3.keep_alive_owed } : conn.Conn Bf Rn) = { row3 with owes := true } := by rw [← hao]
                      have he_n : ({ row3 with ack_owed := false, resend := row3.resend, keep_alive_owed := row3.keep_alive_owed } : conn.Conn Bf Rn) = row3 := by rw [← hao]
                      cases hr : row3.resend <;> cases hk : row3.keep_alive_owed <;>
                        (simp only [bind_ok, uncurry_apply_pair];
                         split
                         · rw [← hr, ← hk, he_o]; exact ⟨.Row at_, _, rfl, hmk_post_gen row3 _ hpost3 hnow3 hrep3 (Or.inr rfl)⟩
                         · rw [← hr, ← hk, he_n]; exact ⟨.Row at_, _, rfl, hmk_post_gen row3 _ hpost3 hnow3 hrep3 (Or.inl rfl)⟩)
                · simp only [hf1, Bool.false_eq_true, ↓reduceIte]; exact hfb_row
              · simp only [htxt_pos, ↓reduceIte]
                have hlim : seq.LIMIT.val = 4611686018427387904 := by unfold seq.LIMIT; decide
                have huna_lt : row.send.una.val < 2 ^ 62 := by have := hwf.send_una_nxt; have := hwf.send_nxt_max; have := hwf.send_max_lim; omega
                obtain ⟨ack, hack, -⟩ := ok_of_spec (lift_seq_spec row.send.una ack_w huna_lt)
                rw [hack, bind_ok]
                by_cases hf2 : ((row.send.una < ack) && (ack <= row.send.max)) = true
                · simp only [hf2, ↓reduceIte]
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at hf2
                  obtain ⟨sum0, hsum0, -⟩ := ok_of_spec (CodecMeaning.of_total_spec hdr_tot)
                  obtain ⟨chk, hchk, -⟩ := ok_of_spec (CodecMeaning.value_spec sum0)
                  rw [hsum0, bind_ok, hchk, bind_ok]
                  by_cases hbadchk : chk != 0#u16
                  · simp only [hbadchk, ↓reduceIte]
                    exact ⟨.Dropped, { s1 with rows := back (some row) }, rfl,
                      hs1_clk, hs1_meta.1, hs1_meta.2.1, hs1_owed.2.2, hs1_meta.2.2.2.1, hs1_meta.2.2.2.2,
                      by rw [hs1_owed.1], by rw [hs1_owed.1, hs1_owed.2.1]; exact howed_le,
                      fun h => by rw [hs1_meta.2.2.1]; exact h, by rw [hcnt_id, hs1_rows],
                      fun j hj => by rw [hread_id j, hs1_rows]; simp only [hj, ↓reduceIte],
                      Or.inr (Or.inl ⟨rfl, hs1_owed.1, hs1_owed.2.1, hs1_meta.2.2.1, row,
                        by rw [hread_id at_]; simp, rfl, hwf.wf_rx, rfl, rfl⟩)⟩
                  · simp only [hbadchk, Bool.false_eq_true, ↓reduceIte]
                    set rnow := if now1 > row.now then now1 else row.now
                    have hrnow : (if now1 > row.now then ok now1 else ok row.now) = ok rnow := by
                      by_cases h : now1 > row.now <;> simp only [h, ↓reduceIte, rnow]
                    have hrnowv : rnow.val = max (max now.val s.clock.val) row.now.val := by
                      dsimp only [rnow]; by_cases h : now1 > row.now
                      · have : row.now.val < now1.val := h; simp only [h, ↓reduceIte]; omega
                      · have : ¬ row.now.val < now1.val := h; simp only [h, ↓reduceIte]; omega
                    obtain ⟨offered, hoff, hoffv, -⟩ := ok_of_spec
                      (UScalar.ShiftLeft_spec (core.convert.num.FromU64U16.from window) row.agreed.send_shift
                        (UScalar.size .U64) (by simp only [UScalarTy.numBits]; have := hwf.send_shift; omega) rfl)
                    have hoff_lt : offered.val ≤ 1073725440 := by
                      have hsz : UScalar.size .U64 = 2 ^ 64 := by simp only [UScalar.size, UScalarTy.numBits]
                      have hfw : (core.convert.num.FromU64U16.from window).val = window.val :=
                        core.convert.num.FromU64U16.from_val_eq _
                      have hw16 : window.val < 65536 := by have := window.hBounds; simpa using this
                      have hpow : 2 ^ row.agreed.send_shift.val ≤ 16384 := by
                        have := Nat.pow_le_pow_right (n := 2) (by decide) hwf.send_shift; omega
                      have hmul : window.val * 2 ^ row.agreed.send_shift.val ≤ 65535 * 16384 := Nat.mul_le_mul (by omega) hpow
                      rw [hoffv, hsz, hfw, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega
                    set mw := if offered > row.send.max_window then offered else row.send.max_window
                    have hmw : (if offered > row.send.max_window then ok offered else ok row.send.max_window) = ok mw := by
                      by_cases h : offered > row.send.max_window <;> simp only [h, ↓reduceIte, mw]
                    have hmw_lt : mw.val ≤ 1073725440 := by dsimp only [mw]; split <;> [exact hoff_lt; exact hwf.send_max_win]
                    set row0 : conn.Conn Bf Rn :=
                      { row with state := .Established, idle := .Off, has_rx_ack_window := true, last_rx_ack_window := window, now := rnow, agreed := row.agreed, send := { row.send with max_window := mw, fin := .None } }
                    have hrow0_eq : row0 = { row with has_rx_ack_window := row0.has_rx_ack_window, last_rx_ack_window := row0.last_rx_ack_window, now := rnow, send := { row.send with max_window := mw } } := by
                      dsimp only [row0]; rw [← hst, ← hf, ← hid]
                    obtain ⟨row1, hrow1, hrow1eq, hnxt1, hwf_tx1, hst_tx1, -, -, hinv1, hcap1, hsync1, hrtt1, hcg1,
                      hdef1, -, -, -, -, -, hwake1⟩ :=
                      arrive_advance_una_spec (bufLaw laws) (runsLaw laws) row0 ack stamps
                        (by rw [hrow0_eq]; exact hwf.wf_tx)
                        (by unfold SackBoardInv; rw [hrow0_eq]; exact hwf.sack_inv)
                        (by intro hz; rw [hrow0_eq] at hz ⊢; exact hwf.sack_sync hz)
                        ⟨by rw [hrow0_eq]; exact hwf.send_iss_una, by rw [hrow0_eq]; exact hwf.send_una_nxt,
                         by rw [hrow0_eq]; exact hwf.send_nxt_max, by rw [hrow0_eq]; exact hwf.send_max_lim⟩
                        (by rw [hrow0_eq]; exact hwf.send_span)
                        (by rw [hrow0_eq]; exact Nat.le_of_lt hf2.1) (by rw [hrow0_eq]; exact hf2.2)
                        (by rw [hrow0_eq]; exact hwf.cong_wf.1)
                        (by rw [hrow0_eq]; exact hwf.rtt_cfg) (by rw [hrow0_eq]; exact hwf.rtt_b)
                    obtain ⟨row2, hrow2, hrow2eq, hwin2_le, hrow2case⟩ := take_window_open_spec
                      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
                      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
                      row1 row1.recv.next row.send.una ack offered (Nat.le_of_lt hf2.1) (by omega)
                      (by rw [hrow1eq, hrow0_eq]; exact hwf.send_win)
                    dsimp only [row0] at hrow1
                    rw [hrnow, bind_ok, hoff, bind_ok, hmw, bind_ok, hrow1, bind_ok, hrow2, bind_ok]
                    refine hbind_cont2 (P := fun x : conn.Stamps × Bool => x.1 = row2.agreed.stamps) ?_ ?_
                    · cases hst2 : row2.agreed.stamps <;> exact ⟨_, rfl, rfl⟩
                    rintro ⟨s2, b4⟩ hs2; dsimp only at hs2; subst hs2; simp only [uncurry_apply_pair]
                    refine hbind_cont2 (P := fun (x : U32 × _ × conn.RecvCold) => x.2.1 = row2.recv) ?_ ?_
                    · cases b4 with
                      | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨_, rfl, rfl⟩
                      | true =>
                        simp only [↓reduceIte]
                        cases stamps with
                        | none => exact ⟨_, rfl, rfl⟩
                        | some p =>
                          rcases p with ⟨val, echo⟩
                          change ∃ x, (do
                            let (i36, rc1) ← if row2.recv.next <= row2.last_ack_sent then do
                              let b5 ← seq.le32 row2.ts_recent val
                              let (i37, i38) ← if b5 then ok (val, row2.now) else do
                                let i39 ← seq.sub0 row2.now row2.recv_cold.ts_recent_at
                                let i40 ← arrive.TS_IDLE_LIMIT_MS
                                if i39 > i40 then ok (val, row2.now) else ok (row2.ts_recent, row2.recv_cold.ts_recent_at)
                              ok (i37, { row2.recv_cold with ts_recent_at := i38 })
                            else ok (row2.ts_recent, row2.recv_cold)
                            ok (i36, row2.recv, rc1)) = ok x ∧ x.2.1 = row2.recv
                          by_cases hle : row2.recv.next <= row2.last_ack_sent
                          · simp only [hle, ↓reduceIte]
                            have ⟨b5, hb5⟩ : ∃ b : Bool, seq.le32 row2.ts_recent val = ok b := by
                              unfold seq.le32; simp only [lift, bind_ok]; exact ⟨_, rfl⟩
                            rw [hb5, bind_ok]
                            cases b5 with
                            | true => simp only [↓reduceIte, bind_ok, uncurry_apply_pair]; exact ⟨_, rfl, rfl⟩
                            | false =>
                              obtain ⟨d, hd, -⟩ := ok_of_spec (sub0_spec row2.now row2.recv_cold.ts_recent_at)
                              obtain ⟨lim, hlim, -⟩ := arrive_ts_idle_limit_spec
                              simp only [Bool.false_eq_true, ↓reduceIte, hd, hlim, bind_ok]
                              by_cases hgt : d > lim
                              · simp only [hgt, ↓reduceIte, bind_ok, uncurry_apply_pair]; exact ⟨_, rfl, rfl⟩
                              · simp only [hgt, ↓reduceIte, bind_ok, uncurry_apply_pair]; exact ⟨_, rfl, rfl⟩
                          · simp only [hle, ↓reduceIte, bind_ok, uncurry_apply_pair]; exact ⟨_, rfl, rfl⟩
                    rintro ⟨ts', r_ts, rc'⟩ hr_ts; dsimp only at hr_ts; subst hr_ts; simp only [uncurry_apply_pair]
                    set row3 : conn.Conn Bf Rn := { row2 with ts_recent := ts', recv_cold := rc' }
                    obtain ⟨hpost3, hnow3, hrep3⟩ :=
                      tcp_take_fast_ack_post_spec mem laws s now row row0 row1 row2 row3 rnow mw ack hwf hrnowv hmw_lt
                        hf2.1 hf2.2 hrow0_eq hrow1eq hnxt1 hwf_tx1 (by rw [hst_tx1]) hinv1 hcap1 hsync1 hrtt1 hcg1 hdef1 hwake1
                        hrow2eq hrow2case hwin2_le rfl
                    obtain ⟨u3, hu3, -⟩ := conn_unsent_spec
                      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
                      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst row3
                    rw [hu3, bind_ok]
                    have he_o : ({ row2 with owes := true, resend := row2.resend, keep_alive_owed := row2.keep_alive_owed, ts_recent := ts', agreed := { row2.agreed with stamps := row2.agreed.stamps }, recv := row2.recv, recv_cold := rc' } : conn.Conn Bf Rn) = { row3 with owes := true } := rfl
                    have he_n : ({ row2 with resend := row2.resend, keep_alive_owed := row2.keep_alive_owed, ts_recent := ts', agreed := { row2.agreed with stamps := row2.agreed.stamps }, recv := row2.recv, recv_cold := rc' } : conn.Conn Bf Rn) = row3 := rfl
                    cases hr : row2.resend <;> cases hk : row2.keep_alive_owed <;>
                      (simp only [bind_ok, uncurry_apply_pair];
                       split
                       · rw [← hr, ← hk, he_o]; exact ⟨.Row at_, _, rfl, hmk_post_gen row3 _ hpost3 hnow3 hrep3 (Or.inr rfl)⟩
                       · rw [← hr, ← hk, he_n]; exact ⟨.Row at_, _, rfl, hmk_post_gen row3 _ hpost3 hnow3 hrep3 (Or.inl rfl)⟩)
                · simp only [hf2, Bool.false_eq_true, ↓reduceIte]; exact hfb_row
            · simp only [hop, Bool.false_eq_true, ↓reduceIte, heta_row_a]; exact hfb_row
  · simp only [hhdr_ok, Bool.false_eq_true, ↓reduceIte]
    exact htg_fallback s1 hs1_clk_eq hs1_meta.1 hs1_meta.2.1 hs1_owed.1 hs1_owed.2.1 hs1_owed.2.2
      hs1_meta.2.2.1 hs1_meta.2.2.2.1 hs1_meta.2.2.2.2 (by rw [hs1_rows]) (fun _ => by rw [hs1_rows])

theorem tcp_take_with_ce_phase2_spec {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (s : Tcp M Bf Rn Rw Ow) (net : fictionet_proto_tcp.segment.Network)
    (bytes : Slice U8) (sy : Syns) (ce : Bool) (now : U64)
    (decoded : fictionet_proto_tcp.segment.Decoded) (at_ : Usize) (row : conn.Conn Bf Rn)
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hign : syn_ignored decoded.fields.flags sy net = ok false)
    (hfind : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port = ok (some at_))
    (hslot : SlotSome mem s at_ row)
    (hno_fin : (decoded.fields.flags &&& arrive.FIN) = 0#u8)
    (hwf : OpenRowWf (bufLaw laws) (runsLaw laws) row)
    (howed_pos : 0 < ((owedLaw laws).view s.owed).length)
    (howed_ok : ((owedLaw laws).view s.owed).length ≤ Usize.max / 2)
    (howed_le : s.owed_len.val ≤ ((owedLaw laws).view s.owed).length)
    (howed_st : s.owed_start.val < ((owedLaw laws).view s.owed).length)
    (hno_tick_close : ∀ r0,
      let now1 := if now > s.clock then now else s.clock
      let rnow := if now1 > row.now then now1 else row.now
      output.Conn.tick
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        { row with now := rnow } now1 = ok r0 → r0.state ≠ .Closed) :
    ∃ arr s', Tcp.take_with_ce mem s net bytes sy ce now = ok (arr, s') ∧
      Phase2TakePost mem laws s s' now at_ row arr := by
  unfold Tcp.take_with_ce
  cases ce with
  | true =>
    simp only [↓reduceIte]
    exact tcp_take_general_phase2_spec mem laws s net bytes sy true now decoded at_ row
      hdec hign hfind hslot hno_fin hwf howed_pos howed_ok howed_le howed_st hno_tick_close
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact tcp_take_phase2_spec mem laws s net bytes sy now decoded at_ row
      hdec hign hfind hslot hno_fin hwf howed_pos howed_ok howed_le howed_st hno_tick_close

/-- The receive row facts of a synchronized slot hold after changing only its state. -/
theorem openRowWf_of_slot_state {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (TcpProtoSpec.HostForm.Inc Msg)}
    {l : List (TcpProtoSpec.HostCalls.CallsEv Msg)} {i : Usize} {row : conn.Conn Bf Rn}
    (rows : RowsInv mem laws config key s cs l) (slot : SlotSome mem s i row)
    (liveRow : HasFourTuple row.state) {state : conn.State} (openState : IsOpenDataState state) :
    OpenRowWf (bufLaw laws) (runsLaw laws) { row with state := state } := by
  obtain ⟨recvRing, sendRing, -, -, -, -, sack, early, -, -, -, -, -, -, -, live⟩ :=
    rows.slot_wf i row slot
  obtain ⟨sendCycle, issUna, unaNext, nextMax, maxLimit, sendSpan, sendWindow, maxWindow,
    sendShift, recvShift, recvCycle, irsNext, nextEdge, recvWindow, -, edgeLimit, rttConfig,
    rttBound, -, -, -, -, -, -, checksum, congestion, -⟩ := live liveRow
  exact
    { open_state := openState
      wf_tx := sendRing
      wf_rx := recvRing
      sack_inv := sack
      sack_sync := by
        change SackColdSync row
        exact sackColdSync_of_coldMaskSound (rows.cold_mask_sound i row slot)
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
      recv_nxt_lim := by
        change row.recv.next.val < seq.LIMIT.val
        omega
      rtt_cfg := rttConfig
      rtt_b := rttBound
      cong_wf := congestion
      tx_cache := checksum }

/-- The data receive row facts follow from the selected slot and its open state. -/
theorem openRowWf_of_slot {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (TcpProtoSpec.HostForm.Inc Msg)}
    {l : List (TcpProtoSpec.HostCalls.CallsEv Msg)} {i : Usize} {row : conn.Conn Bf Rn}
    (rows : RowsInv mem laws config key s cs l) (slot : SlotSome mem s i row)
    (state : IsOpenDataState row.state) : OpenRowWf (bufLaw laws) (runsLaw laws) row :=
  openRowWf_of_slot_state rows slot (open_has_four_tuple state) state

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
#print axioms arrive_ingest_sack_sync_spec
#print axioms output_tick_open_spec
#print axioms arrive_ack_with_open_spec
#print axioms arrive_open_general_with_nofin_spec
#print axioms arrive_open_general_nofin_spec
#print axioms arrive_open_nofin_spec
#print axioms arrive_open_with_nofin_spec
#print axioms arrive_row_with_open_nofin_spec
#print axioms tcp_take_general_phase2_spec
#print axioms tcp_take_phase2_spec
#print axioms tcp_take_with_ce_phase2_spec
#print axioms openRowWf_of_slot

end TcpLayerTopDataTake
