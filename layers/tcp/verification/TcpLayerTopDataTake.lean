import TcpLayerTopDataCong
import TcpLayerCalls
import TcpLayerArrive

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
  sack_cap      : (lwE.view c.sacked.rows).length < Usize.max
  early_cap     : (lwE.view c.recv.early.rows).length < Usize.max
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
    sack_cap := by rw [hsack]; exact hwf.sack_cap
    early_cap := by rw [hrcv]; exact hwf.early_cap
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

theorem tcp_owe_with_spec {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (s : Tcp M Bf Rn Rw Ow) (ends : conn.Ends) (reply : arrive.Reply)
    (tos : U8) (hop : Option U8)
    (_hcap_pos : 0 < ((owedLaw laws).view s.owed).length)
    (hcap_ok : ((owedLaw laws).view s.owed).length ≤ Usize.max / 2)
    (hlen_le : s.owed_len.val ≤ ((owedLaw laws).view s.owed).length)
    (hstart_lt : s.owed_start.val < ((owedLaw laws).view s.owed).length) :
    ∃ s', Tcp.owe_with mem s ends reply tos hop = ok s' ∧
      s' = { s with owed := s'.owed, owed_len := s'.owed_len } ∧
      ((owedLaw laws).view s'.owed).length = ((owedLaw laws).view s.owed).length ∧
      s'.owed_len.val ≤ ((owedLaw laws).view s'.owed).length ∧
      (reply = .None → s'.owed_len = s.owed_len ∧ (owedLaw laws).view s'.owed = (owedLaw laws).view s.owed) ∧
      (s.owed_len.val < ((owedLaw laws).view s.owed).length → reply ≠ .None →
        s'.owed_len.val = s.owed_len.val + 1) := by
  unfold Tcp.owe_with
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
        (Slice.update_spec places at1 { ends, seq := seqNo, ack := 0#u32, flags := arrive.RST, tos, hop_limit := hop } hat1_lt)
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
        (Slice.update_spec places at1 { ends, seq := 0#u32, ack := ackNo, flags := arrive.RST ||| arrive.ACK, tos, hop_limit := hop } hat1_lt)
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
  simp only [lift, bind_ok] at h
  have hcm : (c.cold_mask &&& ~~~conn.COLD_DEFERRED) &&& conn.COLD_RX = c.cold_mask &&& conn.COLD_RX := by
    apply UScalar.eq_of_val_eq
    have hnot : (~~~conn.COLD_DEFERRED).val = 251 := by unfold conn.COLD_DEFERRED; decide
    have hrx : conn.COLD_RX.val = 2 := by unfold conn.COLD_RX; decide
    have h251_2 : 251 &&& 2 = 2 := by decide
    rw [UScalar.val_and, UScalar.val_and, UScalar.val_and, hnot, hrx, Nat.and_assoc, h251_2]
  cases hr : c.reset <;> simp only [hr, bind_ok] at h <;>
    (obtain rfl := ok_inj h; intro hz; exact hsync (by rw [← hcm]; exact hz))

private theorem arrive_hold_early_min_spec {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful bR bM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (at_ text : Usize) (bytes : Slice U8) (position : U64) (lo hi : Nat)
    (hwf_buf : RingWf lwB c.recv.buffer)
    (hinv_early : RunsInv lwE c.recv.early lo hi)
    (hcap_early : (lwE.view c.recv.early.rows).length < Usize.max)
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
  unfold arrive.Conn.hold_early
  obtain ⟨offset, hoff, hoffv, -⟩ := ok_of_spec
    (UScalar.sub_spec (x := position) (y := c.recv.next) hpos_ge)
  obtain ⟨win, hwin, hwinv⟩ := receive_window_spec bR bM eR eM { c with ack_owed := true }
  obtain ⟨rm, hrm, hrmv⟩ := conn_room_spec eR eM lwB { c with ack_owed := true } hwf_buf
  obtain ⟨lim, hlim, hlimv⟩ := min64_spec win rm
  rw [hoff, bind_ok, hwin, bind_ok, hrm, bind_ok, hlim, bind_ok]
  by_cases hge : offset >= lim
  · simp only [hge, ↓reduceIte]
    exact ⟨{ c with ack_owed := true }, rfl, rfl, hwf_buf, rfl, rfl, hinv_early, rfl, rfl, hsync⟩
  · have hlt : offset.val < lim.val := by have : ¬ lim.val ≤ offset.val := hge; omega
    simp only [hge, ↓reduceIte, lift, bind_ok]
    obtain ⟨i1, hi1, hi1v, -⟩ := ok_of_spec (UScalar.sub_spec (x := lim) (y := offset) (by omega))
    obtain ⟨cnt, hcnt, hcntv⟩ := min64_spec (UScalar.cast .U64 text) i1
    have htext64 : (UScalar.cast .U64 text).val = text.val := cast_usize_u64 text
    have hlim_le_rm : lim.val ≤ (lwB.view c.recv.buffer.storage).length - c.recv.buffer.len.val := by
      rw [hlimv, hrmv]; exact Nat.min_le_right _ _
    have hlim_le_win : lim.val ≤ c.recv.edge.val - c.recv.next.val := by
      rw [hlimv, hwinv]; exact Nat.min_le_left _ _
    have hpos_cnt_le : position.val + cnt.val ≤ hi := by
      have : cnt.val ≤ i1.val := by rw [hcntv]; exact Nat.min_le_right _ _
      omega
    have hnb : Usize.numBits = UScalarTy.Usize.numBits := by simp [Usize.numBits, UScalarTy.numBits]
    have hcnt_le_text : cnt.val ≤ text.val := by rw [hcntv, htext64]; exact Nat.min_le_left _ _
    have hcnt_us : cnt.val ≤ Usize.max := by have := text.hBounds; rw [Usize.max_def, hnb]; omega
    have hcnt_cast : (UScalar.cast .Usize cnt).val = cnt.val := cast_u64_usize cnt hcnt_us
    have hoff_us : offset.val ≤ Usize.max := by have := hwf_buf.1; omega
    have hoff_cast : (UScalar.cast .Usize offset).val = offset.val := cast_u64_usize offset hoff_us
    have hbytes_le : bytes.length ≤ Usize.max := by
      have := (Slice.len bytes).hBounds
      rw [Slice.len_val] at this; rw [Usize.max_def, hnb]; omega
    obtain ⟨i2, hi2, hi2v⟩ := ok_of_spec
      (UScalar.add_spec (x := position) (y := cnt) (by rw [u64_max_eq]; omega))
    obtain ⟨i4, hi4, hi4v⟩ := ok_of_spec
      (UScalar.add_spec (x := at_) (y := UScalar.cast .Usize cnt) (by rw [usize_max_eq]; omega))
    obtain ⟨s, hs, hsv, hsl⟩ := ok_of_spec
      (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
        { start := at_, «end» := i4 } bytes
        (by change at_.val ≤ i4.val; rw [hi4v]; exact Nat.le_add_right _ _)
        (by dsimp only; omega))
    dsimp only at hsv hsl
    simp only [hi1, hcnt, lift, bind_ok]
    by_cases hz : c.recv.early.len = 0#usize
    · simp only [hz, ↓reduceIte]
      obtain ⟨o, r, hadd, hinv_r, hcap_r⟩ :=
        runs_add_at_spec lwE c.recv.early position i2 lo hi hinv_early hcap_early hlo (by omega)
      simp only [hi2, hadd, bind_ok, uncurry_apply_pair]
      cases o with
      | none =>
        exact ⟨{ c with ack_owed := true, recv := { c.recv with early := r } }, rfl, rfl,
          hwf_buf, rfl, rfl, hinv_r, hcap_r, rfl, hsync⟩
      | some idx =>
        obtain ⟨r1, hr1, hr1_wf, hr1_cap, -, hr1_len, -, -, -⟩ :=
          ring_write_at_spec lwB c.recv.buffer (UScalar.cast .Usize offset) s hwf_buf (by omega)
        set c1 := { c with
          ack_owed := true
          recv := { c.recv with buffer := r1, early := r }
          recv_cold := { c.recv_cold with early_last := idx } }
        obtain ⟨c', hc', hc'eq, hdef, hsync'⟩ := refresh_cold_mask_sack_sync_spec bR bM eR eM c1
        dsimp only [c1] at hc'
        simp only [hi4, lift, Slice.index_SliceIndexRangeUsizeSliceInst, hs, hr1, hc', bind_ok]
        exact ⟨c', rfl, by rw [hc'eq], by rw [hc'eq]; exact hr1_wf, by rw [hc'eq]; exact hr1_cap,
          by rw [hc'eq]; exact hr1_len, by rw [hc'eq]; exact hinv_r, by rw [hc'eq]; exact hcap_r,
          hdef, hsync'⟩
    · simp only [hz, ↓reduceIte]
      obtain ⟨c1, hc1, hc1eq, hwf1, hcap1, -, hlen1, -⟩ :=
        arrive_write_uncovered_spec lwB lwE { c with ack_owed := true } position s lo hi
          hwf_buf hinv_early hcap_early hpos_ge (by dsimp only; omega) (by omega)
      have hc1_early : c1.recv.early = c.recv.early := by rw [hc1eq]
      obtain ⟨o, r, hadd, hinv_r, hcap_r⟩ :=
        runs_add_at_spec lwE c1.recv.early position i2 lo hi
          (by rw [hc1_early]; exact hinv_early) (by rw [hc1_early]; exact hcap_early) hlo (by omega)
      simp only [hi4, Slice.index_SliceIndexRangeUsizeSliceInst, hs, hc1, hi2, hadd,
        bind_ok, uncurry_apply_pair]
      cases o with
      | none =>
        refine ⟨{ c1 with recv := { c1.recv with early := r } }, rfl, ?_,
          hwf1, hcap1, hlen1, hinv_r, by rw [hcap_r, hc1_early], by rw [hc1eq], ?_⟩
        · rw [hc1eq]
        · intro hzz; rw [hc1eq] at hzz ⊢; exact hsync hzz
      | some idx =>
        set c2 := { c1 with
          recv := { c1.recv with early := r }
          recv_cold := { c1.recv_cold with early_last := idx } }
        obtain ⟨c', hc', hc'eq, hdef, hsync'⟩ := refresh_cold_mask_sack_sync_spec bR bM eR eM c2
        dsimp only [c2] at hc'
        exact ⟨c', hc', by rw [hc'eq]; dsimp only [c2]; rw [hc1eq],
          by rw [hc'eq]; exact hwf1, by rw [hc'eq]; exact hcap1, by rw [hc'eq]; exact hlen1,
          by rw [hc'eq]; exact hinv_r, by rw [hc'eq]; rw [hcap_r, hc1_early],
          by show (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) = _; rw [hdef]; dsimp only [c2]; rw [hc1eq],
          hsync'⟩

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
      c'.generation = c.generation ∧ c'.ends = c.ends ∧ c'.now = c.now := by
  obtain ⟨c', hc', hst, hack, -, -, -, -, -, -, hsack, -, hrep, htx, hrx,
    htxs, hrxs, hes, hss, -, hgen, hends, hnow⟩ :=
    arrive_reset_sync_spec lwB lwE c hne hwf_tx hwf_rx
  have hrtt : c'.rtt_config = c.rtt_config ∧ c'.rtt = c.rtt := by
    unfold arrive.Conn.reset at hc'
    cases hs : c.state <;> cases ho : c.opened <;> simp [hs, ho] at hne hc'
    all_goals
      obtain ⟨c2, hc2, hc'⟩ := bind_ok_inv hc'
      obtain ⟨_, _, hc'⟩ := bind_ok_inv hc'
      obtain ⟨_, _, hc'⟩ := bind_ok_inv hc'
      obtain ⟨_, _, hc'⟩ := bind_ok_inv hc'
      obtain ⟨_, _, hc'⟩ := bind_ok_inv hc'
      obtain ⟨c4, hc4, hc4eq, -⟩ := arrive_close_row_spec bR bM eR eM
        { c with state := c.state, opened := c.opened, reports := { c.reports with close := .Aborted, pending := true } }
      rw [hs, ho] at hc4
      rw [hc4] at hc2; obtain rfl := ok_inj hc2
      obtain ⟨c2', hc2', hc2'eq, -⟩ := refresh_cold_mask_spec bR bM eR eM _
      rw [hc2', bind_ok] at hc'
      have hc'eq := ok_inj hc'
      rw [← hc'eq]; dsimp only; rw [hc2'eq]; dsimp only; rw [hc4eq]; exact ⟨rfl, rfl⟩
  exact ⟨c', hc', hst, hack, hsack, hrep, htx, hrx, htxs, hrxs, hes, hss,
    hrtt.1, hrtt.2, hgen, hends, hnow⟩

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
    (hcap_early : (lwE.view c.recv.early.rows).length < Usize.max)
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
    assemble_runs_reached_spec lwE c.recv.early c.recv.next lo hi hinv_early hcap_early hnext_le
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
        hwf1.wf_rx hwf1.early_inv hwf1.early_cap (Nat.le_refl _) (by omega)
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
        (by show (lwE.view s2.recv.early.rows).length < _; rw [hs2_early]; exact hwf1.early_cap)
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
  have hbody : ∀ (s : conn.State) (takes : Bool), s = c.state →
      ∃ c' : conn.Conn B E,
        (do
          let position ← seq.lift_seq c.recv.next seg.seq
          let b ← arrive.has seg.flags arrive.URG
          let self1 ←
            if (b && takes) && (¬ c.recv.fin) then
              arrive.Conn.note_urgent bR bM eR eM { c with state := s } seg c.recv.next
            else ok { c with state := s }
          let (self2, whole) ←
            if takes && (seg.text > 0#usize) then do
              let (whole1, self3) ← arrive.Conn.take_text bR bM eR eM self1 seg bytes position
              ok (self3, whole1)
            else if takes then do
              let (b1, b2) ←
                if position = self1.recv.next then ok (self1.ack_owed, true)
                else do
                  let b3 ← arrive.has seg.flags arrive.FIN
                  let b4 ← if b3 && (position > self1.recv.next) then ok true else ok self1.ack_owed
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
    rw [heta, hpos, bind_ok, arrive_has_spec, bind_ok]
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
        sack_cap := by rw [hc1eq]; exact hwf.sack_cap
        early_cap := by rw [hc1eq]; exact hwf.early_cap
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
           let (whole1, self3) ← arrive.Conn.take_text bR bM eR eM c1 seg bytes pos
           ok (self3, whole1)
         else if takes then do
           let (b1, b2) ←
             if pos = c1.recv.next then ok (c1.ack_owed, true)
             else do
               let b3 ← arrive.has seg.flags arrive.FIN
               let b4 ← if b3 && (pos > c1.recv.next) then ok true else ok c1.ack_owed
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
        unfold arrive.Conn.take_text
        by_cases hgt : pos > c1.recv.next
        · have hgtv : c1.recv.next.val < pos.val := hgt
          simp only [hgt, ↓reduceIte]
          obtain ⟨c2, hc2, hc2eq, hwf2, hcap2, hlen2, hinv2, hcapE2, hdef2, hsync2⟩ :=
            arrive_hold_early_min_spec lwB lwE c1 seg.at seg.text bytes pos c1.recv.next.val hi1
              hwf1.wf_rx hwf1.early_inv hwf1.early_cap hsync1 (Nat.le_of_lt hgtv) (Nat.le_of_lt hgtv)
              hseg (Nat.le_refl _) hhi_u64'
          simp only [hc2, bind_ok]
          have hhi2 : min c2.recv.edge.val (c2.recv.next.val + ((lwB.view c2.recv.buffer.storage).length - c2.recv.buffer.len.val)) = hi1 := by
            rw [hc2eq]; dsimp only; rw [hcap2, hlen2]
          refine ⟨c2, false, rfl, ?_, hwf2, hcap2, hcapE2, by rw [hc2eq], by rw [hc2eq]; exact hwf1.recv_nxt_edge,
            by rw [hhi2, hc2eq]; exact hinv2, hdef2, hsync2, fun _ => by rw [hc2eq], Or.inr (by rw [hc2eq])⟩
          rw [hc2eq]
        · have hle : pos.val ≤ c1.recv.next.val := by have : ¬ c1.recv.next.val < pos.val := hgt; omega
          simp only [hgt, ↓reduceIte]
          obtain ⟨diff, hdiff, hdiffv, -⟩ := ok_of_spec (UScalar.sub_spec (x := c1.recv.next) (y := pos) hle)
          rw [hdiff, bind_ok, lift, bind_ok]
          set skip := UScalar.cast .Usize diff
          have hskipv : skip.val = c1.recv.next.val - pos.val := by
            rw [cast_u64_usize diff (by rw [hdiffv, hc1eq]; exact hskip_bound), hdiffv]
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
      · simp only [ht, Bool.false_eq_true, ↓reduceIte]
        by_cases htk : takes = true
        · simp only [htk, ↓reduceIte]
          by_cases hpeq : pos = c1.recv.next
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
          sack_cap := by rw [hc2eq]; exact hwf1.sack_cap
          early_cap := by rw [hcapE2]; exact hwf1.early_cap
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

/-- `arrive.Conn.ingest_sack` preserving `SackBoardInv`, `COLD_DEFERRED`, and `SackColdSync`. -/
theorem arrive_ingest_sack_sync_spec {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (decoded : fictionet_proto_tcp.segment.Decoded)
    (hinv : SackBoardInv lwE c)
    (hcap : (lwE.view c.sacked.rows).length < Usize.max)
    (huna_lt : c.send.una.val < 2 ^ 62) :
    ∃ c', arrive.Conn.ingest_sack bR bM eR eM c decoded = ok c' ∧
      c' = { c with sacked := c'.sacked, cold_mask := c'.cold_mask } ∧
      SackBoardInv lwE c' ∧
      (lwE.view c'.sacked.rows).length = (lwE.view c.sacked.rows).length ∧
      (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) = (c.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      SackColdSync c' := by
  obtain ⟨c', hc', hc'eq, hinv', hcap', hdef'⟩ := arrive_ingest_sack_spec lwE c decoded hinv hcap huna_lt
  refine ⟨c', hc', hc'eq, hinv', hcap', hdef', ?_⟩
  unfold arrive.Conn.ingest_sack at hc'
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
            sack_cap := by rw [hc1eq]; exact hwf.sack_cap
            early_cap := by rw [hc1eq]; exact hwf.early_cap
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
                output_retransmit_timeout_spec lwB lwE c1 now hwf1.wf_tx hwf1.wf_rx
                  hwf1.cong_wf.1 hwf1.rtt_cfg hwf1.rtt_b
              have hret_extra :
                  (c2.state = .Closed → c2.reports.pending = true) ∧
                  (c2.state ≠ .Closed →
                    c2.send.next = c1.send.una ∧ c2.send.max_window = c1.send.max_window ∧
                    TxChecksumAndMtuOk c2) := by
                have hc2' := hc2
                unfold output.Conn.retransmit_timeout at hc2'
                obtain ⟨⟨s, syn⟩, hsyn, hc2'⟩ := bind_ok_inv hc2'
                have hsyn_eq : s = c1.state ∧ syn = false := by
                  have hos1 := hwf1.open_state
                  cases hs1 : c1.state with
                  | Established | FinWait1 | FinWait2 | CloseWait =>
                    rw [hs1] at hsyn; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hsyn); exact ⟨rfl, rfl⟩
                  | Closed | Listen | SynSent | SynReceived | Closing | LastAck | TimeWait =>
                    simp [IsOpenDataState, hs1] at hos1
                rcases hsyn_eq with ⟨rfl, rfl⟩
                obtain ⟨_, _, hc2'⟩ := bind_ok_inv hc2'
                obtain ⟨_, _, hc2'⟩ := bind_ok_inv hc2'
                obtain ⟨_, _, hc2'⟩ := bind_ok_inv hc2'
                split at hc2'
                · obtain ⟨_, _, hc2'⟩ := bind_ok_inv hc2'
                  obtain ⟨_, _, hc2'⟩ := bind_ok_inv hc2'
                  obtain ⟨_, _, hc2'⟩ := bind_ok_inv hc2'
                  obtain ⟨_, _, hc2'⟩ := bind_ok_inv hc2'
                  obtain ⟨x, hx, hxeq, -⟩ := arrive_close_row_spec bR bM eR eM _
                  rw [hx] at hc2'; obtain rfl := ok_inj hc2'
                  exact ⟨fun _ => by rw [hxeq], fun hne => absurd (by rw [hxeq]) hne⟩
                · obtain ⟨⟨_, _, _⟩, _, hc2'⟩ := bind_ok_inv hc2'
                  obtain ⟨_, _, hc2'⟩ := bind_ok_inv hc2'
                  obtain ⟨⟨_, _⟩, _, hc2'⟩ := bind_ok_inv hc2'
                  obtain ⟨⟨_, _⟩, _, hc2'⟩ := bind_ok_inv hc2'
                  obtain ⟨⟨_, _⟩, _, hc2'⟩ := bind_ok_inv hc2'
                  obtain ⟨_, _, hc2'⟩ := bind_ok_inv hc2'
                  obtain ⟨s1, hs1', hc2'⟩ := bind_ok_inv hc2'
                  obtain ⟨_, _, hc2'⟩ := bind_ok_inv hc2'
                  obtain ⟨⟨_, _⟩, _, hc2'⟩ := bind_ok_inv hc2'
                  obtain ⟨_, _, hc2'⟩ := bind_ok_inv hc2'
                  obtain ⟨i1, hi1, hc2'⟩ := bind_ok_inv hc2'
                  obtain ⟨_, _, hc2'⟩ := bind_ok_inv hc2'
                  obtain ⟨_, _, hc2'⟩ := bind_ok_inv hc2'
                  obtain ⟨_, _, hc2'⟩ := bind_ok_inv hc2'
                  obtain ⟨_, _, hc2'⟩ := bind_ok_inv hc2'
                  obtain rfl := ok_inj hc2'
                  obtain ⟨s1', hs1'', hs1''eq, -⟩ := refresh_cold_mask_spec bR bM eR eM _
                  rw [hs1''] at hs1'; obtain rfl := ok_inj hs1'
                  simp only [Bool.false_eq_true, ↓reduceIte] at hi1
                  obtain rfl := ok_inj hi1
                  refine ⟨fun hcl => ?_, fun _ => ?_⟩
                  · have : s1'.state = c1.state := by rw [hs1''eq]
                    exact absurd (this.symm.trans hcl) (open_ne_closed hwf1.open_state)
                  · refine ⟨by dsimp only; rw [hs1''eq], by dsimp only; rw [hs1''eq], ?_⟩
                    unfold TxChecksumAndMtuOk; dsimp only; rw [hs1''eq]; exact hwf1.tx_cache
              refine ⟨c2, hc2, htx2, hrx2, by rw [htxst, hc1eq], by rw [hrxst, hc1eq],
                by rw [hest, hc1eq], by rw [hsst, hc1eq], fun _ => hsack0, hrttc2, hrttb2,
                by rw [hgen2, hc1eq], by rw [hends2, hc1eq], ?_, ?_,
                by rw [hnow2, hc1eq]; exact hnow'v⟩
              · rcases hdisj with hcl | ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hrep2, -⟩
                · intro _; exact hret_extra.1 hcl
                · intro h; exact hrep2 (by rw [hc1eq]; exact h)
              · rcases hdisj with hcl | ⟨hst2, hiss2, huna2, hmax2, hwin2, hbuf2, hfin2, hrecv2,
                  hag2, -, hack2, -, -, -, -, -, -, -, hdef2, -, hm2, -, hrec2, -, -, -, hnxt2⟩
                · exact Or.inl hcl
                · obtain ⟨hnxt_eq_una, hmaxw_eq, htxc_ok⟩ :=
                    hret_extra.2 (by rw [hst2]; exact open_ne_closed hwf1.open_state)
                  have hwf2 : OpenRowWf lwB lwE c2 :=
                    { open_state := by rw [hst2]; exact hwf1.open_state
                      wf_tx := htx2
                      wf_rx := hrx2
                      sack_inv := sackBoardInv_of_empty lwE c2 hsack0
                      sack_sync := fun _ => hsack0
                      sack_cap := by rw [hsst]; exact hwf1.sack_cap
                      early_cap := by rw [hest]; exact hwf1.early_cap
                      early_inv := by rw [hrecv2]; exact hwf1.early_inv
                      send_cycle := by rw [hiss2]; exact hwf1.send_cycle
                      send_iss_una := by rw [hiss2, huna2]; exact hwf1.send_iss_una
                      send_una_nxt := by rw [huna2, hnxt_eq_una]
                      send_nxt_max := by rw [hnxt_eq_una, hmax2]; exact Nat.le_of_lt hgtv
                      send_max_lim := by rw [hmax2]; exact hwf1.send_max_lim
                      send_span := by rw [hmax2, huna2]; exact hwf1.send_span
                      send_win := by rw [hwin2]; exact hwf1.send_win
                      send_max_win := by rw [hmaxw_eq]; exact hwf1.send_max_win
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
                        by rw [hrec2]; have := hwf1.send_cycle; have := hwf1.send_iss_una; omega,
                        by rw [hrec2]; have := hwf1.send_max_lim; omega⟩
                      tx_cache := htxc_ok }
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
                  sack_cap := by rw [hc2eq]; exact hwf1.sack_cap
                  early_cap := by rw [hc2eq]; exact hwf1.early_cap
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

private theorem arrive_note_rx_ack_window_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (seg : arrive.Seg) :
    ∃ c', arrive.Conn.note_rx_ack_window bR bM eR eM c seg = ok c' ∧
      c' = { c with has_rx_ack_window := c'.has_rx_ack_window, last_rx_ack_window := c'.last_rx_ack_window } := by
  unfold arrive.Conn.note_rx_ack_window
  rw [arrive_has_spec, bind_ok]
  split
  · exact ⟨_, rfl, rfl⟩
  · exact ⟨c, rfl, rfl⟩

private theorem arrive_ack_after_step2_spec {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful bR bM) (lwE : PoolProofs.Lawful eR eM)
    (c c2 : conn.Conn B E) (seg : arrive.Seg) (ack mw una0 : U64)
    (hwf : OpenRowWf lwB lwE c)
    (hmw_lt : mw.val ≤ 1073725440)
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
        let self3 ←
          if (una0 <= ack) && (ack <= c2.send.max) then do
            let i2 ← seq.lift_seq c2.recv.next seg.seq
            arrive.Conn.update_window bR bM eR eM
              { c2 with has_rx_ack_window := true, last_rx_ack_window := seg.window } i2 ack seg.window
          else ok { c2 with has_rx_ack_window := true, last_rx_ack_window := seg.window }
        let b4 ← alive.Conn.idle_on bR bM eR eM self3
        let self4 ← if b4 then alive.Conn.idle_acked bR bM eR eM self3 else ok self3
        arrive.Conn.after_ack bR bM eR eM self4) = ok (st, c') ∧
      ArriveAckOpenPost lwB lwE c st c' := by
  have hlim : seq.LIMIT.val = 4611686018427387904 := by unfold seq.LIMIT; decide
  have hnext_lt : c.recv.next.val < 2 ^ 62 := by have := hwf.recv_nxt_lim; omega
  set c2w : conn.Conn B E := { c2 with has_rx_ack_window := true, last_rx_ack_window := seg.window }
  have hstep3 : ∃ c3,
      (if (una0 <= ack) && (ack <= c2.send.max) then do
         let i2 ← seq.lift_seq c2.recv.next seg.seq
         arrive.Conn.update_window bR bM eR eM c2w i2 ack seg.window
       else ok c2w) = ok c3 ∧
      c3 = { c2w with send := { c2w.send with window := c3.send.window, wl1 := c3.send.wl1, wl2 := c3.send.wl2 } } ∧
      c3.send.window.val ≤ 1073741824 := by
    by_cases huw : ((una0 <= ack) && (ack <= c2.send.max)) = true
    · simp only [huw, ↓reduceIte]
      obtain ⟨pos, hpos, -⟩ := ok_of_spec (lift_seq_spec c2.recv.next seg.seq (by rw [hrecv2]; exact hnext_lt))
      obtain ⟨c3, hc3, hc3eq, -, hwin3⟩ :=
        arrive_update_window_spec bR bM eR eM c2w pos ack seg.window (by dsimp only [c2w]; rw [hag2]; exact hwf.send_shift)
      rw [hpos, bind_ok, hc3]
      exact ⟨c3, rfl, hc3eq, hwin3 (by dsimp only [c2w]; rw [hwin2]; exact hwf.send_win)⟩
    · simp only [huw, Bool.false_eq_true, ↓reduceIte]
      exact ⟨c2w, rfl, rfl, by dsimp only [c2w]; rw [hwin2]; exact hwf.send_win⟩
  obtain ⟨c3, hc3, hc3eq, hwin3⟩ := hstep3
  rw [hc3, bind_ok, alive_idle_on_spec, bind_ok]
  have hafter_c4 : ∀ (c4 : conn.Conn B E),
      c4 = { c3 with probe_answered := c4.probe_answered, timers := c4.timers,
                     keep_alive_at := c4.keep_alive_at, user_timeout_at := c4.user_timeout_at } →
      c4.timers.ack = c.timers.ack → c4.timers.time_wait = c.timers.time_wait →
      c4.timers.persist = c.timers.persist →
      (c4.timers.wake.val =
        min c4.timers.retransmit.val
          (min c4.timers.ack.val (min c4.timers.time_wait.val (min c4.timers.persist.val c4.timers.idle.val))) ∨
       c4.timers = c.timers) →
      ∃ st c', arrive.Conn.after_ack bR bM eR eM c4 = ok (st, c') ∧ ArriveAckOpenPost lwB lwE c st c' := by
    intro c4 hc4eq hacktm4 htwtm4 hpertm4 hwaketm4
    have hc4_st : c4.state = c.state := by rw [hc4eq, hc3eq]; exact hst2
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
    have hsend_same : c5.send = c3.send := by rw [hc5eq, hc4eq]
    have hsend_buf : c5.send.buffer = c2.send.buffer := by rw [hsend_same, hc3eq]
    refine ⟨.Go, c5, hc5, Or.inl rfl, ?_, by rw [hsend_buf]; exact hst_tx2,
      by rw [hc5eq, hc4eq, hc3eq, hrecv2], by rw [hc5eq, hc4eq, hc3eq, hrecv2],
      by rw [hc5eq, hc4eq, hc3eq]; exact hcap2,
      by rw [hc5eq, hc4eq, hc3eq]; exact hrecv2, by rw [hc5eq, hc4eq, hc3eq]; exact hag2,
      by rw [hc5eq, hc4eq, hc3eq]; exact hrst2, by rw [hc5eq, hc4eq, hc3eq]; exact howes2,
      by rw [hc5eq, hc4eq, hc3eq]; exact hgen2, by rw [hc5eq, hc4eq, hc3eq]; exact hends2,
      by rw [hc5eq, hc4eq, hc3eq]; exact hnow2, by rw [hc5eq, hc4eq, hc3eq]; exact hrep2,
      by rw [hc5eq, hc4eq, hc3eq]; exact htsr2, by rw [hc5eq, hc4eq, hc3eq]; exact hlas2,
      hst5, fun h => by rw [hc5eq, hc4eq, hc3eq, hacko2]; exact h,
      by rw [hc5eq, hc4eq, hc3eq]; exact hdef2, hacktm5, htwtm5, hpertm5, hwaketm5⟩
    refine
      { open_state := hopen5
        wf_tx := by rw [hsend_buf]; exact hwf_tx2
        wf_rx := by rw [hc5eq, hc4eq, hc3eq, hrecv2]; exact hwf.wf_rx
        sack_inv := by unfold SackBoardInv; rw [hc5eq, hc4eq, hc3eq]; exact hinv2
        sack_sync := by intro hz; rw [hc5eq, hc4eq, hc3eq] at hz ⊢; exact hsync2 hz
        sack_cap := by rw [hc5eq, hc4eq, hc3eq, hcap2]; exact hwf.sack_cap
        early_cap := by rw [hc5eq, hc4eq, hc3eq, hrecv2]; exact hwf.early_cap
        early_inv := by rw [hc5eq, hc4eq, hc3eq, hrecv2]; exact hwf.early_inv
        send_cycle := by rw [hsend_same, hc3eq]; dsimp only [c2w]; rw [hiss2]; exact hwf.send_cycle
        send_iss_una := by rw [hsend_same, hc3eq]; dsimp only [c2w]; rw [hiss2]; have := hwf.send_iss_una; omega
        send_una_nxt := by rw [hsend_same, hc3eq]; dsimp only [c2w]; exact hunanxt2
        send_nxt_max := by rw [hsend_same, hc3eq]; dsimp only [c2w]; exact hnxtmax2
        send_max_lim := by rw [hsend_same, hc3eq]; dsimp only [c2w]; rw [hmax2]; exact hwf.send_max_lim
        send_span := by rw [hsend_same, hc3eq]; dsimp only [c2w]; rw [hmax2]; have := hwf.send_span; omega
        send_win := by rw [hsend_same]; exact hwin3
        send_max_win := by rw [hsend_same, hc3eq, hmw2]; exact hmw_lt
        send_shift := by rw [hc5eq, hc4eq, hc3eq, hag2]; exact hwf.send_shift
        recv_shift := by rw [hc5eq, hc4eq, hc3eq, hag2]; exact hwf.recv_shift
        recv_cycle := by rw [hc5eq, hc4eq, hc3eq, hrecv2]; exact hwf.recv_cycle
        recv_irs_nxt := by rw [hc5eq, hc4eq, hc3eq, hrecv2]; exact hwf.recv_irs_nxt
        recv_nxt_edge := by rw [hc5eq, hc4eq, hc3eq, hrecv2]; exact hwf.recv_nxt_edge
        recv_win := by rw [hc5eq, hc4eq, hc3eq, hrecv2]; exact hwf.recv_win
        recv_nxt_lim := by rw [hc5eq, hc4eq, hc3eq, hrecv2]; exact hwf.recv_nxt_lim
        rtt_cfg := by rw [hc5eq, hc4eq, hc3eq, hrttcfg2]; exact hwf.rtt_cfg
        rtt_b := by rw [hc5eq, hc4eq, hc3eq]; exact hrttb2
        cong_wf := by rw [hc5eq, hc4eq, hc3eq]; exact hcg2
        tx_cache := by unfold TxChecksumAndMtuOk; rw [hc5eq, hc4eq, hc3eq]; exact htxc2 }
  cases hi : c3.idle with
  | Off =>
    simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]
    exact hafter_c4 c3 rfl (by rw [hc3eq]; exact hacktm2) (by rw [hc3eq]; exact htwtm2)
      (by rw [hc3eq]; exact hpertm2) (by rw [hc3eq]; exact hwaketm2)
  | On =>
    simp only [↓reduceIte]
    obtain ⟨t4, ka4, ut4, hi4, hrt4, hack4, htw4, hper4, -, hwake4, -, -⟩ :=
      alive_idle_acked_spec bR bM eR eM c3
    rw [hi4, bind_ok]
    exact hafter_c4 _ rfl (by rw [hack4, hc3eq]; exact hacktm2)
      (by rw [htw4, hc3eq]; exact htwtm2) (by rw [hper4, hc3eq]; exact hpertm2)
      (Or.inl (by show t4.wake.val = _; rw [hrt4, hack4, htw4, hper4]; exact hwake4))

theorem arrive_ack_open_spec {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful bR bM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (seg : arrive.Seg)
    (hwf : OpenRowWf lwB lwE c) :
    ∃ st c', arrive.Conn.arrive_ack bR bM eR eM c seg = ok (st, c') ∧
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
  change ∃ st c', arrive.Conn.arrive_ack bR bM eR eM c seg = ok (st, c') ∧ ArriveAckOpenPost lwB lwE c st c'
  unfold arrive.Conn.arrive_ack
  have hlim : seq.LIMIT.val = 4611686018427387904 := by unfold seq.LIMIT; decide
  have huna_lt : c.send.una.val < 2 ^ 62 := by have := hwf.send_una_nxt; have := hwf.send_nxt_max; have := hwf.send_max_lim; omega
  obtain ⟨ack, hack, -⟩ := ok_of_spec (lift_seq_spec c.send.una seg.ack huna_lt)
  rw [hack, bind_ok]
  obtain ⟨low, hlow, -⟩ := ok_of_spec (sub0_spec c.send.una c.send.max_window)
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
  have hrun_ece : ∀ (e : conn.Ecn) (b2 : Bool), c.agreed.ecn = e →
      ∃ c1,
        (if b2 && ((seg.flags &&& arrive.ECE) != 0#u8) then
           arrive.Conn.handle_ece bR bM eR eM
             { c with agreed := { c.agreed with ecn := e }, send := { c.send with max_window := mw } }
         else ok { c with agreed := { c.agreed with ecn := e }, send := { c.send with max_window := mw } }) = ok c1 ∧
        c1 = { c_mw with
          congestion := c1.congestion, ecn := c1.ecn, cc := { c_mw.cc with cubic := c1.cc.cubic },
          timers := c1.timers, cold_mask := c1.cold_mask } ∧
        CongestionWf c1.congestion c1.cc.cubic ∧
        (c1.cold_mask.val &&& conn.COLD_DEFERRED.val) = (c.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
        SackColdSync c1 ∧
        c1.timers.ack = c.timers.ack ∧ c1.timers.time_wait = c.timers.time_wait ∧
        c1.timers.persist = c.timers.persist ∧ c1.timers.idle = c.timers.idle ∧
        (c1.timers.wake.val =
          min c1.timers.retransmit.val
            (min c1.timers.ack.val (min c1.timers.time_wait.val (min c1.timers.persist.val c1.timers.idle.val))) ∨
         c1.timers = c.timers) := by
    intro e b2 he
    have harg : ({ c with agreed := { c.agreed with ecn := e }, send := { c.send with max_window := mw } } : conn.Conn B E) = c_mw := by
      dsimp only [c_mw]; rw [← he]
    rw [harg]
    by_cases hcond : (b2 && ((seg.flags &&& arrive.ECE) != 0#u8)) = true
    · simp only [hcond, ↓reduceIte]
      obtain ⟨c1, hc1, hc1eq, hcw1, hdef1, hsync1, hack1, htw1, hper1, hidle1, htm1⟩ :=
        arrive_handle_ece_spec bR bM eR eM c_mw hwf.cong_wf.1
      refine ⟨c1, hc1, hc1eq, hcw1 hwf.cong_wf, hdef1, hsync1 hwf.sack_sync,
        hack1, htw1, hper1, hidle1, ?_⟩
      rcases htm1 with ht | ⟨-, hw⟩
      · exact Or.inr ht
      · exact Or.inl hw
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
      exact ⟨c_mw, rfl, rfl, hwf.cong_wf, rfl, hwf.sack_sync, rfl, rfl, rfl, rfl, Or.inr rfl⟩
  have hrun_adv : ∀ (c1 : conn.Conn B E) (e1 : conn.Ecn) (eb : Bool),
      c1 = { c_mw with
        congestion := c1.congestion, ecn := c1.ecn, cc := { c_mw.cc with cubic := c1.cc.cubic },
        timers := c1.timers, cold_mask := c1.cold_mask } →
      CongestionWf c1.congestion c1.cc.cubic →
      (c1.cold_mask.val &&& conn.COLD_DEFERRED.val) = (c.cold_mask.val &&& conn.COLD_DEFERRED.val) →
      SackColdSync c1 →
      c1.timers.ack = c.timers.ack → c1.timers.time_wait = c.timers.time_wait →
      c1.timers.persist = c.timers.persist → c1.timers.idle = c.timers.idle →
      (c1.timers.wake.val =
        min c1.timers.retransmit.val
          (min c1.timers.ack.val (min c1.timers.time_wait.val (min c1.timers.persist.val c1.timers.idle.val))) ∨
       c1.timers = c.timers) →
      c1.agreed.ecn = e1 → c1.send.una.val ≤ ack.val → ack.val ≤ c1.send.max.val →
      ∃ c2, arrive.Conn.advance_una_inner bR bM eR eM
          { c1 with agreed := { c1.agreed with ecn := e1 } } ack seg.stamps eb = ok c2 ∧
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
    intro c1 e1 eb hc1eq hcg1 hdef1 hsync1 hack1 htw1 hper1 hidle1 hwake1 he1 hack_lo hack_hi
    have heta : ({ c1 with agreed := { c1.agreed with ecn := e1 } } : conn.Conn B E) = c1 := by
      have : ({ c1.agreed with ecn := e1 } : conn.Agreed) = c1.agreed := by rw [← he1]
      rw [this]
    rw [heta]
    have hc1_send : c1.send = c_mw.send := by rw [hc1eq]
    have hc1_recv : c1.recv = c.recv := by rw [hc1eq]
    have hc1_ag : c1.agreed = c.agreed := by rw [hc1eq]
    have hc1_st : c1.state = c.state := by rw [hc1eq]
    have hc1_sacked : c1.sacked = c.sacked := by rw [hc1eq]
    have hc1_rtt : c1.rtt = c.rtt := by rw [hc1eq]
    have hc1_rtt_cfg : c1.rtt_config = c.rtt_config := by rw [hc1eq]
    obtain ⟨c2, hc2, hc2eq, hnxt2, hwf2, hst2, -, -, hinv2, hcap2, hsync2, hrtt2, hcg2,
      hdef2, -, hack2, htw2, hper2, hidle2, hwake2⟩ :=
      arrive_advance_una_inner_spec lwB lwE c1 ack seg.stamps eb
        (by rw [hc1_send]; exact hwf.wf_tx)
        (by unfold SackBoardInv; rw [hc1_sacked, hc1_send]; exact hwf.sack_inv)
        (by rw [hc1_sacked]; exact hwf.sack_cap)
        hsync1
        ⟨by rw [hc1_send]; exact hwf.send_iss_una, by rw [hc1_send]; exact hwf.send_una_nxt,
         by rw [hc1_send]; exact hwf.send_nxt_max, by rw [hc1_send]; exact hwf.send_max_lim⟩
        (by rw [hc1_send]; exact hwf.send_span)
        hack_lo hack_hi hcg1.1
        (by rw [hc1_rtt_cfg]; exact hwf.rtt_cfg)
        (by rw [hc1_rtt]; exact hwf.rtt_b)
    refine ⟨c2, hc2, hwf2, by rw [hst2, hc1_send], hinv2, by rw [hcap2, hc1_sacked], hsync2,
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
  have hrun_bad :
      ∃ st c',
        ok (arrive.Step.Drop, { c with ack_owed := true, has_rx_ack_window := true, last_rx_ack_window := seg.window }) = ok (st, c') ∧
        ArriveAckOpenPost lwB lwE c st c' :=
    ⟨.Drop, { c with ack_owed := true, has_rx_ack_window := true, last_rx_ack_window := seg.window }, rfl, Or.inr rfl,
      openRowWf_with_meta hwf rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Or.inl rfl,
      fun _ => rfl, rfl, rfl, rfl, rfl, Or.inr rfl⟩
  have hdup_or_noop : ∀ (c1 : conn.Conn B E),
      c1 = { c_mw with
        congestion := c1.congestion, ecn := c1.ecn, cc := { c_mw.cc with cubic := c1.cc.cubic },
        timers := c1.timers, cold_mask := c1.cold_mask } →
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
          let self2 ←
            if (((ack = c1.send.una) && (seg.text = 0#usize)) && (¬ ((seg.flags &&& arrive.FIN) != 0#u8))) && (c1.send.max > c1.send.una) then
              arrive.Conn.duplicate bR bM eR eM c1 seg.window
            else ok c1
          let self3 ←
            if (c1.send.una <= ack) && (ack <= self2.send.max) then do
              let i2 ← seq.lift_seq self2.recv.next seg.seq
              arrive.Conn.update_window bR bM eR eM
                { self2 with has_rx_ack_window := true, last_rx_ack_window := seg.window } i2 ack seg.window
            else ok { self2 with has_rx_ack_window := true, last_rx_ack_window := seg.window }
          let b4 ← alive.Conn.idle_on bR bM eR eM self3
          let self4 ← if b4 then alive.Conn.idle_acked bR bM eR eM self3 else ok self3
          arrive.Conn.after_ack bR bM eR eM self4) = ok (st, c') ∧ ArriveAckOpenPost lwB lwE c st c' := by
    intro c1 hc1eq hcg1 hdef1 hsync1 hack1 htw1 hper1 hidle1 hwake1
    have hc1_send : c1.send = c_mw.send := by rw [hc1eq]
    have hc1_recv : c1.recv = c.recv := by rw [hc1eq]
    have hc1_ag : c1.agreed = c.agreed := by rw [hc1eq]
    have hc1_st : c1.state = c.state := by rw [hc1eq]
    have hc1_sacked : c1.sacked = c.sacked := by rw [hc1eq]
    have hc1_rtt : c1.rtt = c.rtt := by rw [hc1eq]
    have hc1_rtt_cfg : c1.rtt_config = c.rtt_config := by rw [hc1eq]
    by_cases hdup : ((((ack = c1.send.una) && (seg.text = 0#usize)) && (¬ ((seg.flags &&& arrive.FIN) != 0#u8))) && (c1.send.max > c1.send.una)) = true
    · simp only [hdup, ↓reduceIte]
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hdup
      have hgt_max : c1.send.una.val < c1.send.max.val := hdup.2
      obtain ⟨c2, hc2, hc2eq, hdef2, hsync2, hcg2⟩ :=
        arrive_duplicate_spec lwE c1 seg.window
          (by unfold SackBoardInv; rw [hc1_sacked, hc1_send]; exact hwf.sack_inv)
          (by rw [hc1_sacked]; exact hwf.sack_cap)
          (Nat.le_of_lt hgt_max)
          (by rw [hc1_send]; dsimp only [c_mw]; have := hwf.send_span; omega)
          hcg1.1 (by rw [hc1_ag]; exact hwf.send_shift)
      have hcyc_lt : seq.CYCLE.val < c1.send.max.val := by
        rw [hc1_send] at hgt_max ⊢; dsimp only [c_mw] at hgt_max ⊢; have := hwf.send_cycle; have := hwf.send_iss_una; omega
      have hmax_le : c1.send.max.val ≤ seq.LIMIT.val := by
        rw [hc1_send]; dsimp only [c_mw]; exact Nat.le_of_lt hwf.send_max_lim
      rw [hc2, bind_ok]
      exact arrive_ack_after_step2_spec lwB lwE c c2 seg ack mw c1.send.una hwf hmw_lt
        (by rw [hc2eq, hc1_send]; exact hwf.wf_tx) (by rw [hc2eq, hc1_send])
        (by unfold SackBoardInv; rw [hc2eq, hc1_sacked, hc1_send]; exact hwf.sack_inv)
        (by rw [hc2eq, hc1_sacked]) (hsync2 hsync1)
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
      exact arrive_ack_after_step2_spec lwB lwE c c1 seg ack mw c1.send.una hwf hmw_lt
        (by rw [hc1_send]; exact hwf.wf_tx) (by rw [hc1_send])
        (by unfold SackBoardInv; rw [hc1_sacked, hc1_send]; exact hwf.sack_inv)
        (by rw [hc1_sacked]) hsync1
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
    simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, hlow]
    have heta_st : ({ c with state := c.state } : conn.Conn B E) = c := rfl
    rw [← hst, heta_st]
    by_cases hbad : ((ack < low) || (ack > c.send.max)) = true
    · simp only [hbad, ↓reduceIte]
      exact hrun_bad
    · simp only [hbad, Bool.false_eq_true, ↓reduceIte, lift, bind_ok, hoff, hmw]
      rw [hst]
      simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, arrive_has_spec]
      cases hecn : c.agreed.ecn <;>
        (simp only [bind_ok, uncurry_apply_pair, ← hst];
         obtain ⟨c1, hc1, hc1eq, hcg1, hdef1, hsync1, hack1, htw1, hper1, hidle1, hwake1⟩ :=
           hrun_ece _ _ hecn;
         rw [hc1, bind_ok];
         have hc1_send : c1.send = c_mw.send := by rw [hc1eq]
         by_cases hadv : ((c1.send.una < ack) && (ack <= c1.send.max)) = true
         · simp only [hadv, ↓reduceIte]
           simp only [Bool.and_eq_true, decide_eq_true_eq] at hadv
           cases he1 : c1.agreed.ecn <;>
             (simp only [bind_ok, uncurry_apply_pair];
              obtain ⟨c2, hc2, hwf_tx2, hst_tx2, hinv2, hcap2, hsync2, hiss2, huna2, hunanxt2, hnxtmax2, hmax2,
                hwin2, hmw2, hfin2, hrecv2, hag2, hst2, hrst2, howes2, hacko2, hgen2, hends2, hnow2, hrep2,
                htsr2, hlas2, hrttcfg2, hrttb2, hcg2, htxc2, hdef2, hacktm2, htwtm2, hpertm2, hidletm2, hwaketm2⟩ :=
                hrun_adv c1 _ _ hc1eq hcg1 hdef1 hsync1 hack1 htw1 hper1 hidle1 hwake1 he1 (Nat.le_of_lt hadv.1) hadv.2;
              rw [hc2, bind_ok];
              exact arrive_ack_after_step2_spec lwB lwE c c2 seg ack mw c1.send.una hwf hmw_lt
                hwf_tx2 hst_tx2 hinv2 hcap2 hsync2 hiss2 huna2 hunanxt2 hnxtmax2 hmax2
                hwin2 hmw2 hfin2 hrecv2 hag2 hst2 hrst2 howes2 hacko2 hgen2 hends2 hnow2 hrep2
                htsr2 hlas2 hrttcfg2 hrttb2 hcg2 htxc2 hdef2 hacktm2 htwtm2 hpertm2 hidletm2 hwaketm2)
         · simp only [hadv, Bool.false_eq_true, ↓reduceIte]
           exact hdup_or_noop c1 hc1eq hcg1 hdef1 hsync1 hack1 htw1 hper1 hidle1 hwake1)

/-! ## `arrive.Conn.arrive_open_general`, `arrive_open`, `arrive_open_with`, `arrive_row_with` -/

private theorem arrive_open_general_post_ts_spec {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful bR bM) (lwE : PoolProofs.Lawful eR eM)
    (c0 : conn.Conn B E) (seg : arrive.Seg) (bytes : Slice U8)
    (hwf0 : OpenRowWf lwB lwE c0)
    (hno_fin : (seg.flags &&& arrive.FIN) = 0#u8)
    (hseg : seg.at.val + seg.text.val ≤ bytes.length) :
    ∃ c',
      (do
        let b3 ← arrive.has seg.flags arrive.SYN
        if b3 then do
          let self2 ← arrive.Conn.note_rx_ack_window bR bM eR eM c0 seg
          let (s1, b4) ← match self2.state with
            | conn.State.Closed => ok (conn.State.Closed, false)
            | conn.State.Listen => ok (conn.State.Listen, false)
            | conn.State.SynSent => ok (conn.State.SynSent, false)
            | conn.State.SynReceived => ok (conn.State.SynReceived, true)
            | conn.State.Established => ok (conn.State.Established, false)
            | conn.State.FinWait1 => ok (conn.State.FinWait1, false)
            | conn.State.FinWait2 => ok (conn.State.FinWait2, false)
            | conn.State.CloseWait => ok (conn.State.CloseWait, false)
            | conn.State.Closing => ok (conn.State.Closing, false)
            | conn.State.LastAck => ok (conn.State.LastAck, false)
            | conn.State.TimeWait => ok (conn.State.TimeWait, false)
          let (o, b5) ← match self2.opened with
            | conn.Opened.Active => ok (conn.Opened.Active, false)
            | conn.Opened.Passive => ok (conn.Opened.Passive, true)
          if b4 && b5 then do
            let self3 ← arrive.Conn.listen_again bR bM eR eM { self2 with state := s1, opened := o }
            ok (arrive.Reply.None, self3)
          else do
            let self3 ← conn.Conn.owe_challenge_ack bR bM eR eM { self2 with state := s1, opened := o }
            if self3.ack_owed then ok (arrive.Reply.None, { self3 with owes := true })
            else ok (arrive.Reply.None, self3)
        else
          let b4 ← arrive.has seg.flags arrive.ACK
          if b4 then do
            let (reply, self2) ← arrive.Conn.arrive_ack bR bM eR eM c0 seg
            let b5 ← match reply with
              | arrive.Step.Go => ok true
              | arrive.Step.Drop => ok false
              | arrive.Step.Reset _ => ok false
            if b5 then do
              let (e, b6) ← match self2.agreed.ecn with
                | conn.Ecn.Off => ok (conn.Ecn.Off, false)
                | conn.Ecn.On => ok (conn.Ecn.On, true)
              let b7 ← arrive.has seg.flags arrive.CWR
              let es ← if b6 && b7 then ok { self2.ecn with ece_owed := false } else ok self2.ecn
              let self3 ← arrive.Conn.arrive_text bR bM eR eM
                { self2 with agreed := { self2.agreed with ecn := e }, ecn := es } seg bytes
              let (s1, b8) ← match self3.state with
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
              if b8 then ok (arrive.Reply.None, { self3 with state := s1 })
              else do
                let i1 ← conn.Conn.unsent bR bM eR eM { self3 with state := s1 }
                let (f, b9) ← match self3.send.fin with
                  | conn.Fin.None => ok (conn.Fin.None, true)
                  | conn.Fin.Queued => ok (conn.Fin.Queued, false)
                  | conn.Fin.Sent _ => ok (self3.send.fin, false)
                let (r, b10) ← match self3.resend with
                  | conn.Resend.No => ok (conn.Resend.No, true)
                  | conn.Resend.First => ok (conn.Resend.First, false)
                  | conn.Resend.Lost => ok (conn.Resend.Lost, false)
                let (ka, b11) ← match self3.keep_alive_owed with
                  | conn.KeepAlive.No => ok (conn.KeepAlive.No, false)
                  | conn.KeepAlive.Owed => ok (conn.KeepAlive.Owed, true)
                if ((((self3.ack_owed || (i1 > 0#u64)) || (¬ b9)) || (¬ b10)) || b11) ||
                    (self3.send.next = self3.send.iss) then
                  ok (arrive.Reply.None,
                    { self3 with state := s1, owes := true, resend := r, keep_alive_owed := ka,
                                 send := { self3.send with fin := f } })
                else
                  ok (arrive.Reply.None,
                    { self3 with state := s1, resend := r, keep_alive_owed := ka,
                                 send := { self3.send with fin := f } })
            else do
              let b6 ← if self2.ack_owed then ok true else ok self2.owes
              match reply with
              | arrive.Step.Go => ok (arrive.Reply.None, { self2 with owes := b6 })
              | arrive.Step.Drop => ok (arrive.Reply.None, { self2 with owes := b6 })
              | arrive.Step.Reset r => ok (r, { self2 with owes := b6 })
          else ok (arrive.Reply.None, c0)) = ok (.None, c') ∧
      OpenArrivePost lwB lwE c0 c' ∧ c'.now = c0.now := by
  rw [arrive_has_spec, bind_ok]
  by_cases hsyn : ((seg.flags &&& arrive.SYN) != 0#u8) = true
  · simp only [hsyn, ↓reduceIte]
    obtain ⟨c0w, hc0w, hc0weq⟩ := arrive_note_rx_ack_window_spec bR bM eR eM c0 seg
    rw [hc0w, bind_ok]
    have hwf0w : OpenRowWf lwB lwE c0w :=
      openRowWf_with_meta hwf0 (by rw [hc0weq]) (by rw [hc0weq]) (by rw [hc0weq]) (by rw [hc0weq])
        (by rw [hc0weq]) (by rw [hc0weq]) (by rw [hc0weq]) (by rw [hc0weq]) (by rw [hc0weq])
        (by rw [hc0weq]) (by rw [hc0weq]) (by rw [hc0weq]) (by rw [hc0weq])
    have hsyn_body : ∀ (s : conn.State) (op : conn.Opened), s = c0w.state → op = c0w.opened →
        ∃ c',
          (do
            let self1 ← conn.Conn.owe_challenge_ack bR bM eR eM { c0w with state := s, opened := op }
            if self1.ack_owed then ok (arrive.Reply.None, { self1 with owes := true })
            else ok (arrive.Reply.None, self1)) = ok (.None, c') ∧
          OpenArrivePost lwB lwE c0 c' ∧ c'.now = c0.now := by
      intro s op hs hop
      have heta : ({ c0w with state := s, opened := op } : conn.Conn B E) = c0w := by rw [hs, hop]
      rw [heta]
      obtain ⟨c1, hc1, hc1eq, hack1⟩ := conn_owe_challenge_ack_spec bR bM eR eM c0w
      rw [hc1, bind_ok]
      have hopen1 : OpenRowWf lwB lwE c1 :=
        openRowWf_with_meta hwf0w (by rw [hc1eq]) (by rw [hc1eq]) (by rw [hc1eq]) (by rw [hc1eq])
          (by rw [hc1eq]) (by rw [hc1eq]) (by rw [hc1eq]) (by rw [hc1eq]) (by rw [hc1eq])
          (by rw [hc1eq]) (by rw [hc1eq]) (by rw [hc1eq]) (by rw [hc1eq])
      by_cases ha : c1.ack_owed = true
      · simp only [ha, ↓reduceIte]
        exact ⟨_, rfl, ⟨hopen1.wf_tx, hopen1.wf_rx, by rw [hc1eq, hc0weq], by rw [hc1eq, hc0weq], by rw [hc1eq, hc0weq],
          by rw [hc1eq, hc0weq], hopen1.sack_sync, hopen1.rtt_cfg, hopen1.rtt_b, by rw [hc1eq, hc0weq], by rw [hc1eq, hc0weq],
          fun h => by rw [hc1eq, hc0weq]; exact h,
          Or.inr ⟨openRowWf_with_meta hopen1 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,
            by rw [hc1eq, hc0weq], fun _ => rfl, Or.inr (by rw [hc1eq, hc0weq])⟩⟩, by rw [hc1eq, hc0weq]⟩
      · simp only [ha, Bool.false_eq_true, ↓reduceIte]
        exact ⟨c1, rfl, ⟨hopen1.wf_tx, hopen1.wf_rx, by rw [hc1eq, hc0weq], by rw [hc1eq, hc0weq], by rw [hc1eq, hc0weq],
          by rw [hc1eq, hc0weq], hopen1.sack_sync, hopen1.rtt_cfg, hopen1.rtt_b, by rw [hc1eq, hc0weq], by rw [hc1eq, hc0weq],
          fun h => by rw [hc1eq, hc0weq]; exact h,
          Or.inr ⟨hopen1, by rw [hc1eq, hc0weq], fun h => hack1 (by rw [hc0weq]; exact h), Or.inr (by rw [hc1eq, hc0weq])⟩⟩,
          by rw [hc1eq, hc0weq]⟩
    have hos := hwf0w.open_state
    cases hs : c0w.state with
    | Closed | Listen | SynSent | SynReceived | Closing | LastAck | TimeWait =>
      simp [IsOpenDataState, hs] at hos
    | Established | FinWait1 | FinWait2 | CloseWait =>
      cases hop : c0w.opened <;>
        (simp only [bind_ok, uncurry_apply_pair, Bool.false_and, Bool.false_eq_true, ↓reduceIte];
         exact hsyn_body _ _ hs.symm hop.symm)
  · simp only [hsyn, Bool.false_eq_true, ↓reduceIte, arrive_has_spec, bind_ok]
    by_cases hack : ((seg.flags &&& arrive.ACK) != 0#u8) = true
    · simp only [hack, ↓reduceIte]
      obtain ⟨st1, c1, ha1, hst1, hwf1, htx1, hrx1, he1, hs1, -, -, -, -, hgen1, hends1,
        hnow1, hrep1, -, -, -, hacko1, hdef1, -, -, -, hwake1⟩ :=
        arrive_ack_open_spec lwB lwE c0 seg hwf0
      simp only [ha1, bind_ok, uncurry_apply_pair]
      rcases hst1 with rfl | rfl
      · simp only [bind_ok, ↓reduceIte]
        have hgo_text : ∀ (e : conn.Ecn) (es : conn.EcnState), e = c1.agreed.ecn →
            ∃ c3, arrive.Conn.arrive_text bR bM eR eM
                { c1 with agreed := { c1.agreed with ecn := e }, ecn := es } seg bytes = ok c3 ∧
              OpenArrivePost lwB lwE c0 c3 ∧ c3.now = c0.now := by
          intro e es he
          set c2 : conn.Conn B E := { c1 with agreed := { c1.agreed with ecn := e }, ecn := es }
          have hc2_eq : c2 = { c1 with ecn := es } := by dsimp only [c2]; rw [he]
          have hwf2 : OpenRowWf lwB lwE c2 := by
            rw [hc2_eq]; exact openRowWf_with_meta hwf1 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
          obtain ⟨c3, hc3, hpost3, hnow3⟩ := arrive_text_nofin_open_spec lwB lwE c2 seg bytes hwf2 hno_fin hseg
          have hpost13 : OpenArrivePost lwB lwE c0 c3 := by
            obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13⟩ := hpost3
            refine ⟨t1, t2, by rw [t3, hc2_eq]; exact htx1, by rw [t4, hc2_eq]; exact hrx1,
              by rw [t5, hc2_eq]; exact he1, by rw [t6, hc2_eq]; exact hs1, t7, t8, t9,
              by rw [t10, hc2_eq]; exact hgen1, by rw [t11, hc2_eq]; exact hends1,
              fun h => t12 (by rw [hc2_eq, hrep1]; exact h), ?_⟩
            rcases t13 with hcl3 | ⟨hwf3, hdef3, hack3, hwake3⟩
            · exact Or.inl hcl3
            · refine Or.inr ⟨hwf3, by rw [hdef3, hc2_eq]; exact hdef1,
                fun h => hack3 (by rw [hc2_eq]; exact hacko1 h), ?_⟩
              rcases hwake3 with hwk3 | hwk3
              · exact Or.inl hwk3
              · rw [hwk3, hc2_eq]; exact hwake1
          exact ⟨c3, hc3, hpost13, by rw [hnow3, hc2_eq]; exact hnow1⟩
        have hafter_c3_done : ∀ (c3 : conn.Conn B E) (f : conn.Fin) (r : conn.Resend) (ka : conn.KeepAlive)
            (cond : Bool), OpenArrivePost lwB lwE c0 c3 → c3.now = c0.now →
            f = c3.send.fin → r = c3.resend → ka = c3.keep_alive_owed →
            ∃ c', (if cond = true then
                ok (arrive.Reply.None, { c3 with state := c3.state, owes := true, resend := r, keep_alive_owed := ka, send := { c3.send with fin := f } })
              else
                ok (arrive.Reply.None, { c3 with state := c3.state, resend := r, keep_alive_owed := ka, send := { c3.send with fin := f } })) = ok (.None, c') ∧
              OpenArrivePost lwB lwE c0 c' ∧ c'.now = c0.now := by
          intro c3 f r ka cond hpost3 hnow3 hf hr hk
          have heta_o : ({ c3 with state := c3.state, owes := true, resend := r, keep_alive_owed := ka, send := { c3.send with fin := f } } : conn.Conn B E) = { c3 with owes := true } := by rw [hf, hr, hk]
          have heta_n : ({ c3 with state := c3.state, resend := r, keep_alive_owed := ka, send := { c3.send with fin := f } } : conn.Conn B E) = c3 := by rw [hf, hr, hk]
          cases cond with
          | true => simp only [↓reduceIte, heta_o]; exact ⟨_, rfl, openArrivePost_with_owes hpost3 true, hnow3⟩
          | false => simp only [Bool.false_eq_true, ↓reduceIte, heta_n]; exact ⟨c3, rfl, hpost3, hnow3⟩
        have hfinish_c3 : ∀ (c3 : conn.Conn B E), OpenArrivePost lwB lwE c0 c3 → c3.now = c0.now →
            ∃ c',
              (do
                let (s1, b8) ← match c3.state with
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
                if b8 then ok (arrive.Reply.None, { c3 with state := s1 })
                else do
                  let i1 ← conn.Conn.unsent bR bM eR eM { c3 with state := s1 }
                  let (f, b9) ← match c3.send.fin with
                    | conn.Fin.None => ok (conn.Fin.None, true)
                    | conn.Fin.Queued => ok (conn.Fin.Queued, false)
                    | conn.Fin.Sent _ => ok (c3.send.fin, false)
                  let (r, b10) ← match c3.resend with
                    | conn.Resend.No => ok (conn.Resend.No, true)
                    | conn.Resend.First => ok (conn.Resend.First, false)
                    | conn.Resend.Lost => ok (conn.Resend.Lost, false)
                  let (ka, b11) ← match c3.keep_alive_owed with
                    | conn.KeepAlive.No => ok (conn.KeepAlive.No, false)
                    | conn.KeepAlive.Owed => ok (conn.KeepAlive.Owed, true)
                  if ((((c3.ack_owed || (i1 > 0#u64)) || (¬ b9)) || (¬ b10)) || b11) || (c3.send.next = c3.send.iss) then
                    ok (arrive.Reply.None, { c3 with state := s1, owes := true, resend := r, keep_alive_owed := ka, send := { c3.send with fin := f } })
                  else
                    ok (arrive.Reply.None, { c3 with state := s1, resend := r, keep_alive_owed := ka, send := { c3.send with fin := f } })) = ok (.None, c') ∧
              OpenArrivePost lwB lwE c0 c' ∧ c'.now = c0.now := by
          intro c3 hpost3 hnow3
          rcases hpost3.2.2.2.2.2.2.2.2.2.2.2.2 with hcl3 | ⟨hwf3, -⟩
          · rw [hcl3]; simp only [bind_ok, uncurry_apply_pair, ↓reduceIte]
            have hst_cl : ({ c3 with state := .Closed } : conn.Conn B E) = c3 := by rw [← hcl3]
            rw [hst_cl]; exact ⟨c3, rfl, hpost3, hnow3⟩
          · obtain ⟨u3, hu3, -⟩ := conn_unsent_spec bR bM eR eM c3
            have hos3 := hwf3.open_state
            cases hs3 : c3.state with
            | Closed | Listen | SynSent | SynReceived | Closing | LastAck | TimeWait =>
              simp [IsOpenDataState, hs3] at hos3
            | Established | FinWait1 | FinWait2 | CloseWait =>
              simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
              have heta3 : ({ c3 with state := c3.state } : conn.Conn B E) = c3 := rfl
              rw [← hs3, heta3, hu3, bind_ok]
              cases hf : c3.send.fin <;> cases hr : c3.resend <;> cases hk : c3.keep_alive_owed <;>
                (simp only [bind_ok, uncurry_apply_pair];
                 exact hafter_c3_done c3 _ _ _ _ hpost3 hnow3 hf.symm hr.symm hk.symm)
        cases hecn : c1.agreed.ecn with
        | Off =>
          simp only [bind_ok, uncurry_apply_pair, arrive_has_spec, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          obtain ⟨c3, hc3, hpost3, hnow3⟩ := hgo_text .Off c1.ecn hecn.symm
          rw [hc3, bind_ok]
          exact hfinish_c3 c3 hpost3 hnow3
        | On =>
          simp only [bind_ok, uncurry_apply_pair, arrive_has_spec, Bool.true_and]
          set es := if ((seg.flags &&& arrive.CWR) != 0#u8) = true then { c1.ecn with ece_owed := false } else c1.ecn
          have hes : (if ((seg.flags &&& arrive.CWR) != 0#u8) = true then
              ok { c1.ecn with ece_owed := false } else ok c1.ecn) = ok es := by
            dsimp only [es]; cases ((seg.flags &&& arrive.CWR) != 0#u8) <;> simp only [Bool.false_eq_true, ↓reduceIte]
          rw [hes, bind_ok]
          obtain ⟨c3, hc3, hpost3, hnow3⟩ := hgo_text .On es hecn.symm
          rw [hc3, bind_ok]
          exact hfinish_c3 c3 hpost3 hnow3
      · simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
        set b7 := if c1.ack_owed then true else c1.owes
        have hb7 : (if c1.ack_owed then ok true else ok c1.owes) = ok b7 := by
          dsimp only [b7]; cases c1.ack_owed <;> simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hb7, bind_ok]
        exact ⟨{ c1 with owes := b7 }, rfl,
          ⟨hwf1.wf_tx, hwf1.wf_rx, htx1, hrx1, he1, hs1, hwf1.sack_sync, hwf1.rtt_cfg, hwf1.rtt_b,
           hgen1, hends1, fun h => by rw [hrep1]; exact h,
           Or.inr ⟨openRowWf_with_meta hwf1 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,
             hdef1, hacko1, hwake1⟩⟩, hnow1⟩
    · simp only [hack, Bool.false_eq_true, ↓reduceIte]
      exact ⟨c0, rfl,
        ⟨hwf0.wf_tx, hwf0.wf_rx, rfl, rfl, rfl, rfl, hwf0.sack_sync,
         hwf0.rtt_cfg, hwf0.rtt_b, rfl, rfl, fun h => h, Or.inr ⟨hwf0, rfl, fun h => h, Or.inr rfl⟩⟩, rfl⟩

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
  have hlim : seq.LIMIT.val = 4611686018427387904 := by unfold seq.LIMIT; decide
  have hcyc : seq.CYCLE.val = 4294967296 := by unfold seq.CYCLE; decide
  have hnext_ge : 4294967296 ≤ c.recv.next.val := by have := hwf.recv_cycle; have := hwf.recv_irs_nxt; omega
  have hnext_lt : c.recv.next.val < 2 ^ 62 := by have := hwf.recv_nxt_lim; omega
  obtain ⟨len, hlen, -, hlen_le⟩ := arrive_segment_length_spec seg htxt
  obtain ⟨paws, hpaws⟩ := arrive_paws_rejects_spec bR bM eR eM c seg
  obtain ⟨rwin, hrwin, hrwinv⟩ := receive_window_spec bR bM eR eM c
  obtain ⟨acc, hacc, -⟩ := ok_of_spec
    (acceptable_spec c.recv.next rwin seg.seq len hnext_ge hnext_lt
      (by rw [hrwinv]; exact hwf.recv_win) (by omega))
  rw [hlen, bind_ok, hpaws, bind_ok, hrwin, bind_ok, hacc, bind_ok]
  by_cases hrej : (paws || ¬ acc) = true
  · simp only [hrej, ↓reduceIte]
    obtain ⟨cw, hcw, hcweq⟩ := arrive_note_rx_ack_window_spec bR bM eR eM c seg
    rw [hcw, bind_ok, arrive_has_spec, bind_ok]
    have hwf_w : OpenRowWf lwB lwE cw :=
      openRowWf_with_meta hwf (by rw [hcweq]) (by rw [hcweq]) (by rw [hcweq]) (by rw [hcweq])
        (by rw [hcweq]) (by rw [hcweq]) (by rw [hcweq]) (by rw [hcweq]) (by rw [hcweq])
        (by rw [hcweq]) (by rw [hcweq]) (by rw [hcweq]) (by rw [hcweq])
    by_cases hrst : ((seg.flags &&& arrive.RST) != 0#u8) = true
    · simp only [hrst, ↓reduceIte]
      exact ⟨cw, rfl, ⟨hwf_w.wf_tx, hwf_w.wf_rx, by rw [hcweq], by rw [hcweq], by rw [hcweq], by rw [hcweq],
        hwf_w.sack_sync, hwf_w.rtt_cfg, hwf_w.rtt_b, by rw [hcweq], by rw [hcweq],
        fun h => by rw [hcweq]; exact h,
        Or.inr ⟨hwf_w, by rw [hcweq], fun h => by rw [hcweq]; exact h, Or.inr (by rw [hcweq])⟩⟩, by rw [hcweq]⟩
    · simp only [hrst, Bool.false_eq_true, ↓reduceIte]
      by_cases hp : paws = true
      · simp only [hp, ↓reduceIte]
        exact ⟨_, rfl, ⟨hwf_w.wf_tx, hwf_w.wf_rx, by rw [hcweq], by rw [hcweq], by rw [hcweq], by rw [hcweq],
          hwf_w.sack_sync, hwf_w.rtt_cfg, hwf_w.rtt_b, by rw [hcweq], by rw [hcweq],
          fun h => by rw [hcweq]; exact h,
          Or.inr ⟨openRowWf_with_meta hwf_w rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,
            by rw [hcweq], fun _ => rfl, Or.inr (by rw [hcweq])⟩⟩, by rw [hcweq]⟩
      · simp only [hp, Bool.false_eq_true, ↓reduceIte]
        rw [arrive_time_wait_again_ne_spec bR bM eR eM { cw with owes := true, ack_owed := true } _ _ _
          (open_ne_tw hwf_w.open_state), bind_ok]
        exact ⟨_, rfl, ⟨hwf_w.wf_tx, hwf_w.wf_rx, by rw [hcweq], by rw [hcweq], by rw [hcweq], by rw [hcweq],
          hwf_w.sack_sync, hwf_w.rtt_cfg, hwf_w.rtt_b, by rw [hcweq], by rw [hcweq],
          fun h => by rw [hcweq]; exact h,
          Or.inr ⟨openRowWf_with_meta hwf_w rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,
            by rw [hcweq], fun _ => rfl, Or.inr (by rw [hcweq])⟩⟩, by rw [hcweq]⟩
  · simp only [hrej, Bool.false_eq_true, ↓reduceIte]
    rw [arrive_has_spec, bind_ok]
    by_cases hrst : ((seg.flags &&& arrive.RST) != 0#u8) = true
    · simp only [hrst, ↓reduceIte]
      obtain ⟨cw, hcw, hcweq⟩ := arrive_note_rx_ack_window_spec bR bM eR eM c seg
      rw [hcw, bind_ok]
      have hwf_w : OpenRowWf lwB lwE cw :=
        openRowWf_with_meta hwf (by rw [hcweq]) (by rw [hcweq]) (by rw [hcweq]) (by rw [hcweq])
          (by rw [hcweq]) (by rw [hcweq]) (by rw [hcweq]) (by rw [hcweq]) (by rw [hcweq])
          (by rw [hcweq]) (by rw [hcweq]) (by rw [hcweq]) (by rw [hcweq])
      unfold arrive.Conn.arrive_reset
      obtain ⟨pos, hpos, -⟩ := ok_of_spec (lift_seq_spec cw.recv.next seg.seq (by rw [hcweq]; exact hnext_lt))
      rw [hpos, bind_ok]
      by_cases heq : pos = cw.recv.next
      · simp only [heq, ↓reduceIte]
        obtain ⟨c1, hc1, hst1, hack1, hsack1, hrep1, hwf_tx1, hwf_rx1, htxst1, hrxst1, her1, hsr1,
          hrtt_c1, hrtt_b1, hgen1, hends1, hnow1⟩ :=
          arrive_reset_sync_full_spec lwB lwE cw (open_ne_synr hwf_w.open_state) hwf_w.wf_tx hwf_w.wf_rx
        rw [hc1, bind_ok, hack1]
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact ⟨c1, rfl, ⟨hwf_tx1, hwf_rx1, by rw [htxst1, hcweq], by rw [hrxst1, hcweq], by rw [her1, hcweq], by rw [hsr1, hcweq],
          fun _ => hsack1, by rw [hrtt_c1, hcweq]; exact hwf.rtt_cfg, by rw [hrtt_b1, hcweq]; exact hwf.rtt_b,
          by rw [hgen1, hcweq], by rw [hends1, hcweq], fun _ => hrep1, Or.inl hst1⟩, by rw [hnow1, hcweq]⟩
      · simp only [heq, ↓reduceIte]
        obtain ⟨c1, hc1, hc1eq, hack1⟩ := conn_owe_challenge_ack_spec bR bM eR eM cw
        rw [hc1, bind_ok]
        have hopen1 : OpenRowWf lwB lwE c1 :=
          openRowWf_with_meta hwf_w (by rw [hc1eq]) (by rw [hc1eq]) (by rw [hc1eq]) (by rw [hc1eq])
            (by rw [hc1eq]) (by rw [hc1eq]) (by rw [hc1eq]) (by rw [hc1eq]) (by rw [hc1eq])
            (by rw [hc1eq]) (by rw [hc1eq]) (by rw [hc1eq]) (by rw [hc1eq])
        by_cases ha : c1.ack_owed = true
        · simp only [ha, ↓reduceIte]
          exact ⟨_, rfl, ⟨hopen1.wf_tx, hopen1.wf_rx, by rw [hc1eq, hcweq], by rw [hc1eq, hcweq], by rw [hc1eq, hcweq],
            by rw [hc1eq, hcweq], hopen1.sack_sync, hopen1.rtt_cfg, hopen1.rtt_b, by rw [hc1eq, hcweq], by rw [hc1eq, hcweq],
            fun h => by rw [hc1eq, hcweq]; exact h,
            Or.inr ⟨openRowWf_with_meta hopen1 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,
              by rw [hc1eq, hcweq], fun _ => rfl, Or.inr (by rw [hc1eq, hcweq])⟩⟩, by rw [hc1eq, hcweq]⟩
        · simp only [ha, Bool.false_eq_true, ↓reduceIte]
          exact ⟨c1, rfl, ⟨hopen1.wf_tx, hopen1.wf_rx, by rw [hc1eq, hcweq], by rw [hc1eq, hcweq], by rw [hc1eq, hcweq],
            by rw [hc1eq, hcweq], hopen1.sack_sync, hopen1.rtt_cfg, hopen1.rtt_b, by rw [hc1eq, hcweq], by rw [hc1eq, hcweq],
            fun h => by rw [hc1eq, hcweq]; exact h,
            Or.inr ⟨hopen1, by rw [hc1eq, hcweq], fun h => hack1 (by rw [hcweq]; exact h), Or.inr (by rw [hc1eq, hcweq])⟩⟩,
            by rw [hc1eq, hcweq]⟩
    · simp only [hrst, Bool.false_eq_true, ↓reduceIte]
      cases hst_ts : c.agreed.stamps with
      | Off =>
        rw [bind_ok]
        simp only [uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
        have heta : ({ c with agreed := { c.agreed with stamps := .Off } } : conn.Conn B E) = c := by rw [← hst_ts]
        rw [heta, bind_ok]
        exact arrive_open_general_post_ts_spec lwB lwE c seg bytes hwf hno_fin hseg
      | On =>
        simp only [bind_ok, uncurry_apply_pair, ↓reduceIte]
        have heta : ({ c with agreed := { c.agreed with stamps := .On } } : conn.Conn B E) = c := by rw [← hst_ts]
        rw [heta]
        obtain ⟨c0, hc0, hc0eq⟩ := arrive_note_timestamp_spec bR bM eR eM c seg hnext_lt
        rw [hc0, bind_ok]
        have hwf0 : OpenRowWf lwB lwE c0 :=
          openRowWf_with_meta hwf (by rw [hc0eq]) (by rw [hc0eq]) (by rw [hc0eq]) (by rw [hc0eq])
            (by rw [hc0eq]) (by rw [hc0eq]) (by rw [hc0eq]) (by rw [hc0eq]) (by rw [hc0eq])
            (by rw [hc0eq]) (by rw [hc0eq]) (by rw [hc0eq]) (by rw [hc0eq])
        obtain ⟨c', hc', hpost0, hnow0⟩ := arrive_open_general_post_ts_spec lwB lwE c0 seg bytes hwf0 hno_fin hseg
        refine ⟨c', hc', ?_, by rw [hnow0, hc0eq]⟩
        obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13⟩ := hpost0
        refine ⟨a1, a2, by rw [a3, hc0eq], by rw [a4, hc0eq], by rw [a5, hc0eq], by rw [a6, hc0eq],
          a7, a8, a9, by rw [a10, hc0eq], by rw [a11, hc0eq], fun h => a12 (by rw [hc0eq]; exact h), ?_⟩
        rcases a13 with hcl | ⟨hw, hd, ha, hwk⟩
        · exact Or.inl hcl
        · refine Or.inr ⟨hw, by rw [hd, hc0eq], fun h => ha (by rw [hc0eq]; exact h), ?_⟩
          rcases hwk with h1 | h1
          · exact Or.inl h1
          · exact Or.inr (by rw [h1, hc0eq])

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
        sack_cap := by rw [hc3_base]; exact hwf.sack_cap
        early_cap := by rw [hc3_base]; exact hwf.early_cap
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
  cases hst : c.state with
  | Closed | Listen | SynSent | SynReceived | Closing | LastAck | TimeWait =>
    simp [IsOpenDataState, hst] at hos
  | FinWait1 | FinWait2 | CloseWait =>
    simp only [lift, bind_ok, uncurry_apply_pair, hwnxt]
    have heta_c : ({ c with state := c.state, idle := c.idle, send := { c.send with fin := c.send.fin } } : conn.Conn B E) = c := rfl
    cases hf : c.send.fin <;> cases hid : c.idle <;>
      (simp only [bind_ok, uncurry_apply_pair, Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte];
       rw [← hst, ← hf, ← hid, heta_c, hpaws, bind_ok]; exact hgen)
  | Established =>
    simp only [lift, bind_ok, uncurry_apply_pair, hwnxt]
    have heta_c : ({ c with state := c.state, idle := c.idle, send := { c.send with fin := c.send.fin } } : conn.Conn B E) = c := rfl
    cases hf : c.send.fin with
    | Queued | Sent _ =>
      cases hid : c.idle <;>
        (simp only [bind_ok, uncurry_apply_pair, Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte];
         rw [← hst, ← hf, ← hid, heta_c, hpaws, bind_ok]; exact hgen)
    | None =>
      cases hid : c.idle with
      | On =>
        simp only [bind_ok, uncurry_apply_pair, Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        rw [← hst, ← hf, ← hid, heta_c, hpaws, bind_ok]
        exact hgen
      | Off =>
        simp only [bind_ok, uncurry_apply_pair, Bool.true_and, Bool.and_true]
        rw [← hst, ← hf, ← hid, heta_c, hpaws, bind_ok]
        split
        · rename_i hfast
          have he0 : c.recv.early.len = 0#usize := by
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hfast; exact hfast.1.2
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
              cases seg.stamps with
              | none =>
                simp only [bind_ok]
                obtain ⟨i14, sl, taken, r, i16, c3, hi14, hsl, hwr, hi16, hc3, hlim_t, hlim_f⟩ :=
                  arrive_open_fast_rx_step lwB lwE c c1 c1 seg bytes mw hwf hseg he0 htxt_le_win htxt_le_rm hmw_lt hc1eq' hwin1_le rfl
                simp only [hi14, hsl, hwr, lift, hi16, hc3, bind_ok, uncurry_apply_pair]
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
              | some p =>
                rcases p with ⟨ts_val, ts_echo⟩
                dsimp only
                have hrun_rx : ∀ (c1' : conn.Conn B E), c1' = { c1 with ts_recent := c1'.ts_recent, recv_cold := c1'.recv_cold } →
                    ∃ c',
                      (do
                        let i14 ← seg.at + seg.text
                        let s1 ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) bytes { start := seg.at, «end» := i14 }
                        let (taken, r) ← ring.Ring.write bR bM c1'.recv.buffer s1
                        let i16 ← c1'.recv.next + UScalar.cast .U64 taken
                        let self3 ← arrive.Conn.text_taken bR bM eR eM { c1' with changed := true, recv := { c1'.recv with next := i16, buffer := r } }
                        if self3.recv.next >= seq.LIMIT then do
                          let self4 ← arrive.Conn.reset bR bM eR eM self3
                          ok (arrive.Reply.None, self4)
                        else do
                          let i17 ← conn.Conn.unsent bR bM eR eM self3
                          let (r1, b4) ← match self3.resend with
                            | conn.Resend.No => ok (conn.Resend.No, true)
                            | conn.Resend.First => ok (conn.Resend.First, false)
                            | conn.Resend.Lost => ok (conn.Resend.Lost, false)
                          let (ka, b5) ← match self3.keep_alive_owed with
                            | conn.KeepAlive.No => ok (conn.KeepAlive.No, false)
                            | conn.KeepAlive.Owed => ok (conn.KeepAlive.Owed, true)
                          if (((self3.ack_owed || (i17 > 0#u64)) || (¬ b4)) || b5) || (self3.send.next = self3.send.iss) then
                            ok (arrive.Reply.None, { self3 with owes := true, resend := r1, keep_alive_owed := ka })
                          else ok (arrive.Reply.None, { self3 with resend := r1, keep_alive_owed := ka })) =
                      ok (.None, c') ∧ OpenArrivePost lwB lwE c c' ∧ c'.now = c.now := by
                  intro c1' hc1'eq
                  obtain ⟨i14, sl, taken, r, i16, c3, hi14, hsl, hwr, hi16, hc3, hlim_t, hlim_f⟩ :=
                    arrive_open_fast_rx_step lwB lwE c c1 c1' seg bytes mw hwf hseg he0 htxt_le_win htxt_le_rm hmw_lt hc1eq' hwin1_le hc1'eq
                  simp only [hi14, hsl, hwr, lift, hi16, hc3, bind_ok, uncurry_apply_pair]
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
                by_cases hts : c1.recv.next <= c1.last_ack_sent
                · simp only [hts, ↓reduceIte, bind_ok, uncurry_apply_pair]
                  exact hrun_rx { c1 with ts_recent := ts_val, recv_cold := { c1.recv_cold with ts_recent_at := c1.now } } rfl
                · simp only [hts, ↓reduceIte, bind_ok, uncurry_apply_pair]
                  exact hrun_rx { c1 with ts_recent := c1.ts_recent, recv_cold := c1.recv_cold } rfl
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
                  (by rw [hc_mw_eq]; exact hwf.sack_cap)
                  (by intro hz; rw [hc_mw_eq] at hz ⊢; exact hwf.sack_sync hz)
                  ⟨by rw [hc_mw_eq]; exact hwf.send_iss_una, by rw [hc_mw_eq]; exact hwf.send_una_nxt,
                   by rw [hc_mw_eq]; exact hwf.send_nxt_max, by rw [hc_mw_eq]; exact hwf.send_max_lim⟩
                  (by rw [hc_mw_eq]; exact hwf.send_span)
                  (by rw [hc_mw_eq]; exact Nat.le_of_lt hf2.1) (by rw [hc_mw_eq]; exact hf2.2)
                  (by rw [hc_mw_eq]; exact hwf.cong_wf.1)
                  (by rw [hc_mw_eq]; exact hwf.rtt_cfg) (by rw [hc_mw_eq]; exact hwf.rtt_b)
              obtain ⟨c2, hc2, hc2eq, -, hwin2⟩ :=
                arrive_update_window_spec bR bM eR eM c1 c1.recv.next ack seg.window (by rw [hc1eq, hc_mw_eq]; exact hwf.send_shift)
              rw [hoff, bind_ok, hmw, bind_ok]
              dsimp only [c_mw] at hc1
              rw [hc1, bind_ok, hc2, bind_ok]
              have hmk_ack_c3 : ∀ (c3 : conn.Conn B E), c3 = { c2 with ts_recent := c3.ts_recent, recv_cold := c3.recv_cold } →
                  ¬ (c3.recv.next >= seq.LIMIT) ∧ OpenArrivePost lwB lwE c c3 ∧ c3.now = c.now := by
                intro c3 hc3eq
                have hc3_rx : c3.recv = c.recv := by rw [hc3eq, hc2eq, hc1eq, hc_mw_eq]
                have hnot_lim : ¬ (c3.recv.next >= seq.LIMIT) := by
                  rw [hc3_rx]; intro hge; have : seq.LIMIT.val ≤ c.recv.next.val := hge; have := hwf.recv_nxt_lim; omega
                have hf2_lo : c.send.una.val < ack.val := hf2.1
                have hf2_hi : ack.val ≤ c.send.max.val := hf2.2
                have hwf3 : OpenRowWf lwB lwE c3 :=
                  { open_state := by rw [hc3eq, hc2eq, hc1eq, hc_mw_eq]; exact hwf.open_state
                    wf_tx := by rw [hc3eq, hc2eq]; exact hwf_tx1
                    wf_rx := by rw [hc3_rx]; exact hwf.wf_rx
                    sack_inv := by unfold SackBoardInv; rw [hc3eq, hc2eq]; exact hinv1
                    sack_sync := by intro hz; rw [hc3eq, hc2eq] at hz ⊢; exact hsync1 hz
                    sack_cap := by rw [hc3eq, hc2eq, hcap1, hc_mw_eq]; exact hwf.sack_cap
                    early_cap := by rw [hc3_rx]; exact hwf.early_cap
                    early_inv := by rw [hc3_rx]; exact hwf.early_inv
                    send_cycle := by rw [hc3eq, hc2eq, hc1eq, hc_mw_eq]; exact hwf.send_cycle
                    send_iss_una := by rw [hc3eq, hc2eq, hc1eq, hc_mw_eq]; dsimp only; have := hwf.send_iss_una; omega
                    send_una_nxt := by rw [hc3eq, hc2eq]; dsimp only; rw [hc1eq]; dsimp only; rw [hnxt1]; omega
                    send_nxt_max := by rw [hc3eq, hc2eq]; dsimp only; rw [hc1eq]; dsimp only; rw [hnxt1, hc_mw_eq]; dsimp only; have := hwf.send_nxt_max; omega
                    send_max_lim := by rw [hc3eq, hc2eq, hc1eq, hc_mw_eq]; exact hwf.send_max_lim
                    send_span := by rw [hc3eq, hc2eq, hc1eq, hc_mw_eq]; dsimp only; have := hwf.send_span; omega
                    send_win := by rw [hc3eq]; exact hwin2 (by rw [hc1eq, hc_mw_eq]; exact hwf.send_win)
                    send_max_win := by rw [hc3eq, hc2eq, hc1eq, hc_mw_eq]; exact hmw_lt
                    send_shift := by rw [hc3eq, hc2eq, hc1eq, hc_mw_eq]; exact hwf.send_shift
                    recv_shift := by rw [hc3eq, hc2eq, hc1eq, hc_mw_eq]; exact hwf.recv_shift
                    recv_cycle := by rw [hc3_rx]; exact hwf.recv_cycle
                    recv_irs_nxt := by rw [hc3_rx]; exact hwf.recv_irs_nxt
                    recv_nxt_edge := by rw [hc3_rx]; exact hwf.recv_nxt_edge
                    recv_win := by rw [hc3_rx]; exact hwf.recv_win
                    recv_nxt_lim := by rw [hc3_rx]; exact hwf.recv_nxt_lim
                    rtt_cfg := by rw [hc3eq, hc2eq, hc1eq, hc_mw_eq]; exact hwf.rtt_cfg
                    rtt_b := by rw [hc3eq, hc2eq]; exact hrtt1
                    cong_wf := by rw [hc3eq, hc2eq]; exact hcg1 (by rw [hc_mw_eq]; exact hwf.cong_wf)
                    tx_cache := by unfold TxChecksumAndMtuOk; rw [hc3eq, hc2eq, hc1eq, hc_mw_eq]; exact hwf.tx_cache }
                exact ⟨hnot_lim,
                  ⟨hwf3.wf_tx, hwf3.wf_rx, by rw [hc3eq, hc2eq, hst_tx1, hc_mw_eq], by rw [hc3_rx], by rw [hc3_rx],
                   by rw [hc3eq, hc2eq, hcap1, hc_mw_eq], hwf3.sack_sync, hwf3.rtt_cfg, hwf3.rtt_b,
                   by rw [hc3eq, hc2eq, hc1eq, hc_mw_eq], by rw [hc3eq, hc2eq, hc1eq, hc_mw_eq],
                   fun h => by rw [hc3eq, hc2eq, hc1eq, hc_mw_eq]; exact h,
                   Or.inr ⟨hwf3, by rw [hc3eq, hc2eq, hdef1, hc_mw_eq],
                     fun h => by rw [hc3eq, hc2eq, hc1eq, hc_mw_eq]; exact h,
                     hwake1.elim (fun h => Or.inl (by rw [hc3eq, hc2eq]; exact h))
                       (fun h => Or.inr (by rw [hc3eq, hc2eq, h, hc_mw_eq]))⟩⟩,
                  by rw [hc3eq, hc2eq, hc1eq, hc_mw_eq]⟩
              cases seg.stamps with
              | none =>
                simp only [bind_ok]
                obtain ⟨hnot_lim, hpost3, hnow3⟩ := hmk_ack_c3 c2 rfl
                simp only [hnot_lim, ↓reduceIte]
                obtain ⟨u3, hu3, -⟩ := conn_unsent_spec bR bM eR eM c2
                rw [hu3, bind_ok]
                have he_o : ({ c2 with owes := true, resend := c2.resend, keep_alive_owed := c2.keep_alive_owed } : conn.Conn B E) = { c2 with owes := true } := rfl
                have he_n : ({ c2 with resend := c2.resend, keep_alive_owed := c2.keep_alive_owed } : conn.Conn B E) = c2 := rfl
                cases hr : c2.resend <;> cases hk : c2.keep_alive_owed <;>
                  (simp only [bind_ok, uncurry_apply_pair];
                   split
                   · rw [← hr, ← hk, he_o]; exact ⟨{ c2 with owes := true }, rfl, openArrivePost_with_owes hpost3 true, hnow3⟩
                   · rw [← hr, ← hk, he_n]; exact ⟨c2, rfl, hpost3, hnow3⟩)
              | some p =>
                rcases p with ⟨ts_val, ts_echo⟩
                dsimp only
                have hrun_ack : ∀ (c3 : conn.Conn B E), c3 = { c2 with ts_recent := c3.ts_recent, recv_cold := c3.recv_cold } →
                    ∃ c',
                      (if c3.recv.next >= seq.LIMIT then do
                        let self4 ← arrive.Conn.reset bR bM eR eM c3
                        ok (arrive.Reply.None, self4)
                      else do
                        let i17 ← conn.Conn.unsent bR bM eR eM c3
                        let (r1, b4) ← match c3.resend with
                          | conn.Resend.No => ok (conn.Resend.No, true)
                          | conn.Resend.First => ok (conn.Resend.First, false)
                          | conn.Resend.Lost => ok (conn.Resend.Lost, false)
                        let (ka, b5) ← match c3.keep_alive_owed with
                          | conn.KeepAlive.No => ok (conn.KeepAlive.No, false)
                          | conn.KeepAlive.Owed => ok (conn.KeepAlive.Owed, true)
                        if (((c3.ack_owed || (i17 > 0#u64)) || (¬ b4)) || b5) || (c3.send.next = c3.send.iss) then
                          ok (arrive.Reply.None, { c3 with owes := true, resend := r1, keep_alive_owed := ka })
                        else ok (arrive.Reply.None, { c3 with resend := r1, keep_alive_owed := ka })) =
                      ok (.None, c') ∧ OpenArrivePost lwB lwE c c' ∧ c'.now = c.now := by
                  intro c3 hc3eq
                  obtain ⟨hnot_lim, hpost3, hnow3⟩ := hmk_ack_c3 c3 hc3eq
                  simp only [hnot_lim, ↓reduceIte]
                  obtain ⟨u3, hu3, -⟩ := conn_unsent_spec bR bM eR eM c3
                  rw [hu3, bind_ok]
                  have he_o : ({ c3 with owes := true, resend := c3.resend, keep_alive_owed := c3.keep_alive_owed } : conn.Conn B E) = { c3 with owes := true } := rfl
                  have he_n : ({ c3 with resend := c3.resend, keep_alive_owed := c3.keep_alive_owed } : conn.Conn B E) = c3 := rfl
                  cases hr : c3.resend <;> cases hk : c3.keep_alive_owed <;>
                    (simp only [bind_ok, uncurry_apply_pair];
                     split
                     · rw [← hr, ← hk, he_o]; exact ⟨{ c3 with owes := true }, rfl, openArrivePost_with_owes hpost3 true, hnow3⟩
                     · rw [← hr, ← hk, he_n]; exact ⟨c3, rfl, hpost3, hnow3⟩)
                by_cases hts : c2.recv.next <= c2.last_ack_sent
                · simp only [hts, ↓reduceIte, bind_ok, uncurry_apply_pair]
                  exact hrun_ack { c2 with ts_recent := ts_val, recv_cold := { c2.recv_cold with ts_recent_at := c2.now } } rfl
                · simp only [hts, ↓reduceIte, bind_ok, uncurry_apply_pair]
                  exact hrun_ack { c2 with ts_recent := c2.ts_recent, recv_cold := c2.recv_cold } rfl
            · simp only [hf2, Bool.false_eq_true, ↓reduceIte]; exact hgen
        · exact hgen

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
  have hlim : seq.LIMIT.val = 4611686018427387904 := by unfold seq.LIMIT; decide
  have huna_lt : c.send.una.val < 2 ^ 62 := by have := hwf.send_una_nxt; have := hwf.send_nxt_max; have := hwf.send_max_lim; omega
  have hstep1_fn : ∀ (b1 : Bool) (sk : conn.Sack), sk = c.agreed.sack →
      ∃ c1,
        (if (b1 && (decoded.options.sack_len > 0#u8)) && ((seg.flags &&& arrive.ACK) != 0#u8) then
           arrive.Conn.ingest_sack bR bM eR eM { c with agreed := { c.agreed with sack := sk } } decoded
         else ok { c with agreed := { c.agreed with sack := sk } }) = ok c1 ∧
        c1 = { c with sacked := c1.sacked, cold_mask := c1.cold_mask } ∧
        OpenRowWf lwB lwE c1 ∧
        (lwE.view c1.sacked.rows).length = (lwE.view c.sacked.rows).length ∧
        (c1.cold_mask.val &&& conn.COLD_DEFERRED.val) = (c.cold_mask.val &&& conn.COLD_DEFERRED.val) := by
    intro b1 sk hsk
    have heta : ({ c with agreed := { c.agreed with sack := sk } } : conn.Conn B E) = c := by rw [hsk]
    rw [heta]
    by_cases hing : ((b1 && decide (decoded.options.sack_len > 0#u8)) && ((seg.flags &&& arrive.ACK) != 0#u8)) = true
    · simp only [hing, ↓reduceIte]
      obtain ⟨c1, hc1, hc1eq, hinv1, hcap1, hdef1, hsync1⟩ :=
        arrive_ingest_sack_sync_spec lwE c decoded hwf.sack_inv hwf.sack_cap huna_lt
      refine ⟨c1, hc1, hc1eq, ?_, hcap1, hdef1⟩
      exact { hwf with
        open_state := by rw [hc1eq]; exact hwf.open_state
        wf_tx := by rw [hc1eq]; exact hwf.wf_tx
        wf_rx := by rw [hc1eq]; exact hwf.wf_rx
        sack_inv := hinv1
        sack_sync := hsync1
        sack_cap := by rw [hcap1]; exact hwf.sack_cap
        early_cap := by rw [hc1eq]; exact hwf.early_cap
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
    · simp only [hing, Bool.false_eq_true, ↓reduceIte]
      exact ⟨c, rfl, rfl, hwf, rfl, rfl⟩
  have hstep2_fn : ∀ (c1 c2 : conn.Conn B E) (e : conn.Ecn) (b2 : Bool),
      c1 = { c with sacked := c1.sacked, cold_mask := c1.cold_mask } →
      (lwE.view c1.sacked.rows).length = (lwE.view c.sacked.rows).length →
      (c1.cold_mask.val &&& conn.COLD_DEFERRED.val) = (c.cold_mask.val &&& conn.COLD_DEFERRED.val) →
      OpenArrivePost lwB lwE c1 c2 → c2.now = c1.now → e = c2.agreed.ecn →
      ∃ c',
        (if (ce && b2) && (!((seg.flags &&& arrive.RST) != 0#u8)) then do
           let self3 ← conn.Conn.refresh_cold_mask bR bM eR eM
             { c2 with agreed := { c2.agreed with ecn := e }, ecn := { c2.ecn with ece_owed := true } }
           ok (arrive.Reply.None, self3)
         else
           ok (arrive.Reply.None, { c2 with agreed := { c2.agreed with ecn := e } })) = ok (.None, c') ∧
        OpenArrivePost lwB lwE c c' ∧ c'.now = c.now := by
    intro c1 c2 e b2 hc1eq hcap1 hdef1 hpost2 hnow2 he
    obtain ⟨htx2, hrx2, htxc2, hrxc2, hec2, hsc2, hsync2, hrttc2, hrttb2, hgen2, hends2, hrep2, hdisj2⟩ := hpost2
    by_cases hce : ((ce && b2) && (!((seg.flags &&& arrive.RST) != 0#u8))) = true
    · simp only [hce, ↓reduceIte]
      set c2e : conn.Conn B E :=
        { c2 with agreed := { c2.agreed with ecn := e }, ecn := { c2.ecn with ece_owed := true } }
      have hc2e_eq : c2e = { c2 with ecn := { c2.ecn with ece_owed := true } } := by dsimp only [c2e]; rw [he]
      obtain ⟨c3, hc3, hc3eq, hdef3, hsync3⟩ := refresh_cold_mask_sack_sync_spec bR bM eR eM c2e
      rw [hc3, bind_ok]
      refine ⟨c3, rfl, ⟨by rw [hc3eq]; exact htx2, by rw [hc3eq]; exact hrx2,
        by rw [hc3eq]; exact htxc2.trans (by rw [hc1eq]),
        by rw [hc3eq]; exact hrxc2.trans (by rw [hc1eq]),
        by rw [hc3eq]; exact hec2.trans (by rw [hc1eq]),
        by rw [hc3eq]; exact hsc2.trans hcap1, hsync3,
        by rw [hc3eq]; exact hrttc2, by rw [hc3eq]; exact hrttb2,
        by rw [hc3eq, hgen2, hc1eq], by rw [hc3eq, hends2, hc1eq],
        fun h => by rw [hc3eq]; exact hrep2 (by rw [hc1eq]; exact h), ?_⟩,
        by rw [hc3eq, hnow2, hc1eq]⟩
      rcases hdisj2 with hcl2 | ⟨hwf2, hdef2, hack2, hwake2⟩
      · exact Or.inl (by rw [hc3eq]; exact hcl2)
      · refine Or.inr ⟨?_, by rw [hdef3, hc2e_eq]; exact hdef2.trans hdef1,
          fun h => by rw [hc3eq]; exact hack2 (by rw [hc1eq]; exact h), ?_⟩
        · exact { hwf2 with
            open_state := by rw [hc3eq]; exact hwf2.open_state
            wf_tx := by rw [hc3eq]; exact hwf2.wf_tx
            wf_rx := by rw [hc3eq]; exact hwf2.wf_rx
            sack_inv := by unfold SackBoardInv; rw [hc3eq]; exact hwf2.sack_inv
            sack_sync := hsync3
            sack_cap := by rw [hc3eq]; exact hwf2.sack_cap
            early_cap := by rw [hc3eq]; exact hwf2.early_cap
            early_inv := by rw [hc3eq]; exact hwf2.early_inv
            send_cycle := by rw [hc3eq]; exact hwf2.send_cycle
            send_iss_una := by rw [hc3eq]; exact hwf2.send_iss_una
            send_una_nxt := by rw [hc3eq]; exact hwf2.send_una_nxt
            send_nxt_max := by rw [hc3eq]; exact hwf2.send_nxt_max
            send_max_lim := by rw [hc3eq]; exact hwf2.send_max_lim
            send_span := by rw [hc3eq]; exact hwf2.send_span
            send_win := by rw [hc3eq]; exact hwf2.send_win
            send_max_win := by rw [hc3eq]; exact hwf2.send_max_win
            send_shift := by rw [hc3eq, hc2e_eq]; exact hwf2.send_shift
            recv_shift := by rw [hc3eq, hc2e_eq]; exact hwf2.recv_shift
            recv_cycle := by rw [hc3eq]; exact hwf2.recv_cycle
            recv_irs_nxt := by rw [hc3eq]; exact hwf2.recv_irs_nxt
            recv_nxt_edge := by rw [hc3eq]; exact hwf2.recv_nxt_edge
            recv_win := by rw [hc3eq]; exact hwf2.recv_win
            recv_nxt_lim := by rw [hc3eq]; exact hwf2.recv_nxt_lim
            rtt_cfg := by rw [hc3eq]; exact hwf2.rtt_cfg
            rtt_b := by rw [hc3eq]; exact hwf2.rtt_b
            cong_wf := by rw [hc3eq]; exact hwf2.cong_wf
            tx_cache := by unfold TxChecksumAndMtuOk; rw [hc3eq]; exact hwf2.tx_cache }
        · rcases hwake2 with hw | hw
          · exact Or.inl (by rw [hc3eq]; exact hw)
          · exact Or.inr (by rw [hc3eq, hc2e_eq, hw, hc1eq])
    · simp only [hce, Bool.false_eq_true, ↓reduceIte]
      have heta2 : ({ c2 with agreed := { c2.agreed with ecn := e } } : conn.Conn B E) = c2 := by rw [he]
      rw [heta2]
      refine ⟨c2, rfl, ⟨htx2, hrx2, htxc2.trans (by rw [hc1eq]), hrxc2.trans (by rw [hc1eq]),
        hec2.trans (by rw [hc1eq]), hsc2.trans hcap1, hsync2, hrttc2, hrttb2,
        by rw [hgen2, hc1eq], by rw [hends2, hc1eq],
        fun h => hrep2 (by rw [hc1eq]; exact h), ?_⟩, by rw [hnow2, hc1eq]⟩
      rcases hdisj2 with hcl2 | ⟨hwf2, hdef2, hack2, hwake2⟩
      · exact Or.inl hcl2
      · refine Or.inr ⟨hwf2, hdef2.trans hdef1, fun h => hack2 (by rw [hc1eq]; exact h), ?_⟩
        rcases hwake2 with hw | hw
        · exact Or.inl hw
        · exact Or.inr (by rw [hw, hc1eq])
  cases hsk : c.agreed.sack <;>
    (simp only [bind_ok, uncurry_apply_pair];
     obtain ⟨c1, hc1, hc1eq, hwf1, hcap1, hdef1⟩ := hstep1_fn _ _ hsk.symm;
     rw [hc1, bind_ok];
     obtain ⟨c2, hc2, hpost2, hnow2⟩ := arrive_open_nofin_spec lwB lwE c1 seg bytes hwf1 hno_fin hseg htxt;
     simp only [hc2, bind_ok, uncurry_apply_pair];
     cases he : c2.agreed.ecn <;>
       (simp only [bind_ok, uncurry_apply_pair];
        exact hstep2_fn c1 c2 _ _ hc1eq hcap1 hdef1 hpost2 hnow2 he.symm))

theorem arrive_row_with_open_nofin_spec {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful bR bM) (lwE : PoolProofs.Lawful eR eM)
    (row : conn.Conn B E) (decoded : fictionet_proto_tcp.segment.Decoded)
    (seg : arrive.Seg) (bytes : Slice U8)
    (net : fictionet_proto_tcp.segment.Network) (sp dp : U16) (ce : Bool) (now : U64)
    (hwf : OpenRowWf lwB lwE row)
    (hno_fin : (seg.flags &&& arrive.FIN) = 0#u8)
    (hseg : seg.at.val + seg.text.val ≤ bytes.length)
    (htxt : seg.text.val ≤ 65535) :
    ∃ reply row', arrive_row_with bR bM eR eM row decoded seg bytes net sp dp ce now = ok (reply, row') ∧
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
  obtain ⟨row2, hrow2, hrow2eq, -, -, -, -⟩ := alive_heard_spec bR bM eR eM row1 now
  rw [hrow2, bind_ok]
  obtain ⟨htx1, hrx1, htxc1, hrxc1, hec1, hsc1, hsync1, hrttc1, hrttb1, hgen1, hends1, hrep1, hdisj1⟩ := hpost1
  have hrow2_tm_wake : row2.timers.wake.val =
      min row2.timers.retransmit.val
        (min row2.timers.ack.val (min row2.timers.time_wait.val (min row2.timers.persist.val row2.timers.idle.val))) ∨
      row2.timers = row1.timers := by
    unfold alive.Conn.heard at hrow2
    rw [alive_idle_on_spec, bind_ok] at hrow2
    cases hi : row1.idle with
    | Off =>
      simp only [hi, Bool.false_eq_true, ↓reduceIte] at hrow2
      obtain rfl := ok_inj hrow2; exact Or.inr rfl
    | On =>
      simp only [hi, ↓reduceIte] at hrow2
      obtain ⟨t, ka, ut, harm, hrt, hack, htw, hper, -, hwake, -, -⟩ := alive_arm_idle_spec bR bM eR eM
        { row1 with idle := .On, keep_alive_owed := .No, probes_unanswered := 0#u8, last_heard := now, keep_alive_from := now }
      rw [harm] at hrow2; obtain rfl := ok_inj hrow2
      left; show t.wake.val = _; rw [hrt, hack, htw, hper]; exact hwake
  rcases hdisj1 with hcl1 | ⟨hwf1, hdef1, hack1, hwake1⟩
  · have hcl2 : row2.state = .Closed := by rw [hrow2eq]; exact hcl1
    rw [hcl2]
    obtain ⟨rep, hrep, -⟩ := arrive_reset_for_spec seg htxt
    rw [hrep, bind_ok]
    exact ⟨rep, row2, rfl, ⟨by rw [hrow2eq]; exact htx1, by rw [hrow2eq]; exact hrx1,
      by rw [hrow2eq]; exact htxc1, by rw [hrow2eq]; exact hrxc1,
      by rw [hrow2eq]; exact hec1, by rw [hrow2eq]; exact hsc1,
      fun hz => by rw [hrow2eq] at hz ⊢; exact hsync1 hz,
      by rw [hrow2eq]; exact hrttc1, by rw [hrow2eq]; exact hrttb1,
      by rw [hrow2eq]; exact hgen1, by rw [hrow2eq]; exact hends1,
      fun h => by rw [hrow2eq]; exact hrep1 h, Or.inl hcl2⟩,
      by rw [hrow2eq]; exact hnow1, fun hne => absurd hcl2 hne⟩
  · have hwf2 : OpenRowWf lwB lwE row2 :=
      { hwf1 with
        open_state := by rw [hrow2eq]; exact hwf1.open_state
        wf_tx := by rw [hrow2eq]; exact hwf1.wf_tx
        wf_rx := by rw [hrow2eq]; exact hwf1.wf_rx
        sack_inv := by unfold SackBoardInv; rw [hrow2eq]; exact hwf1.sack_inv
        sack_sync := by intro hz; rw [hrow2eq] at hz ⊢; exact hwf1.sack_sync hz
        sack_cap := by rw [hrow2eq]; exact hwf1.sack_cap
        early_cap := by rw [hrow2eq]; exact hwf1.early_cap
        early_inv := by rw [hrow2eq]; exact hwf1.early_inv
        send_cycle := by rw [hrow2eq]; exact hwf1.send_cycle
        send_iss_una := by rw [hrow2eq]; exact hwf1.send_iss_una
        send_una_nxt := by rw [hrow2eq]; exact hwf1.send_una_nxt
        send_nxt_max := by rw [hrow2eq]; exact hwf1.send_nxt_max
        send_max_lim := by rw [hrow2eq]; exact hwf1.send_max_lim
        send_span := by rw [hrow2eq]; exact hwf1.send_span
        send_win := by rw [hrow2eq]; exact hwf1.send_win
        send_max_win := by rw [hrow2eq]; exact hwf1.send_max_win
        send_shift := by rw [hrow2eq]; exact hwf1.send_shift
        recv_shift := by rw [hrow2eq]; exact hwf1.recv_shift
        recv_cycle := by rw [hrow2eq]; exact hwf1.recv_cycle
        recv_irs_nxt := by rw [hrow2eq]; exact hwf1.recv_irs_nxt
        recv_nxt_edge := by rw [hrow2eq]; exact hwf1.recv_nxt_edge
        recv_win := by rw [hrow2eq]; exact hwf1.recv_win
        recv_nxt_lim := by rw [hrow2eq]; exact hwf1.recv_nxt_lim
        rtt_cfg := by rw [hrow2eq]; exact hwf1.rtt_cfg
        rtt_b := by rw [hrow2eq]; exact hwf1.rtt_b
        cong_wf := by rw [hrow2eq]; exact hwf1.cong_wf
        tx_cache := by unfold TxChecksumAndMtuOk; rw [hrow2eq]; exact hwf1.tx_cache }
    have hbody : ∃ row3,
        (do let ends ← ends_of net sp dp
            arrive.Conn.arrive_open_with bR bM eR eM row2 decoded seg bytes ends ce now) = ok (.None, row3) ∧
        OpenArrivePost lwB lwE row row3 ∧
        row3.now.val = max now.val row.now.val := by
      obtain ⟨ends, hends_eq, -, -⟩ := ends_of_spec net sp dp
      obtain ⟨row3, hrow3, hpost3, hnow3⟩ :=
        arrive_open_with_nofin_spec lwB lwE row2 decoded seg bytes ends ce now hwf2 hno_fin hseg htxt
      rw [hends_eq, bind_ok, hrow3]
      obtain ⟨htx3, hrx3, htxc3, hrxc3, hec3, hsc3, hsync3, hrttc3, hrttb3, hgen3, hends3, hrep3, hdisj3⟩ := hpost3
      refine ⟨row3, rfl, ⟨htx3, hrx3, htxc3.trans (by rw [hrow2eq]; exact htxc1),
        hrxc3.trans (by rw [hrow2eq]; exact hrxc1), hec3.trans (by rw [hrow2eq]; exact hec1),
        hsc3.trans (by rw [hrow2eq]; exact hsc1), hsync3, hrttc3, hrttb3,
        by rw [hgen3, hrow2eq]; exact hgen1, by rw [hends3, hrow2eq]; exact hends1,
        fun h => hrep3 (by rw [hrow2eq]; exact hrep1 h), ?_⟩,
        by rw [hnow3, hrow2eq]; exact hnow1⟩
      rcases hdisj3 with hcl3 | ⟨hwf3, hdef3, hack3, hwake3⟩
      · exact Or.inl hcl3
      · refine Or.inr ⟨hwf3, hdef3.trans (by rw [hrow2eq]; exact hdef1),
          fun h => hack3 (by rw [hrow2eq]; exact hack1 h), ?_⟩
        rcases hwake3 with hw | hw
        · exact Or.inl hw
        · rw [hw]
          rcases hrow2_tm_wake with hw2 | hw2
          · exact Or.inl hw2
          · rw [hw2]; exact hwake1
    have hos2 := hwf2.open_state
    cases hs2 : row2.state with
    | Closed | Listen | SynSent | SynReceived | Closing | LastAck | TimeWait =>
      simp [IsOpenDataState, hs2] at hos2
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
      (closed = false →
        ∃ r_now, r_now = (if now1 > row.now then now1 else row.now) ∧
          (if ((row.timers.wake <= now1) && (row.timers.wake < seq.FAR)) || ((now1 = seq.FAR) && row.reopen.tw_at_far) then
             output.Conn.tick
               mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
               mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
               { row with now := r_now } now1
           else ok { row with now := r_now }) = ok row1) := by
  unfold Tcp.tick_row_for_take
  obtain ⟨o, back, hrow_r, hmut_r⟩ := laws.rows.1 s.rows at_
  have ⟨_, _, _, hrow_some⟩ := hslot
  rw [hrow_some] at hrow_r; obtain rfl := ok_inj hrow_r
  rw [hmut_r, bind_ok]
  simp only [uncurry_apply_pair]
  set now' := if now1 > row.now then now1 else row.now
  have hnow' : (if now1 > row.now then ok now1 else ok row.now) = ok now' := by
    by_cases h : now1 > row.now <;> simp only [h, ↓reduceIte, now']
  have hnow'v : now'.val = max now1.val row.now.val := by
    dsimp only [now']; by_cases h : now1 > row.now
    · have : row.now.val < now1.val := h; simp only [h, ↓reduceIte]; omega
    · have : ¬ row.now.val < now1.val := h; simp only [h, ↓reduceIte]; omega
  rw [hnow', bind_ok, seq_reached_spec, bind_ok]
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
      row1.now.val = max now1.val row.now.val := by
    by_cases hw : ((row.timers.wake <= now1) && (row.timers.wake < seq.FAR)) = true
    · simp only [hw, ↓reduceIte]
      obtain ⟨r1, hr1, hpost1, hnow1⟩ := output_tick_open_spec (bufLaw laws) (runsLaw laws) { row with now := now' } now1 hwf_now
      exact ⟨r1, hr1, hpost1, by rw [hnow1]; dsimp only; omega⟩
    · simp only [hw, Bool.false_eq_true, ↓reduceIte]
      by_cases htw : ((now1 = seq.FAR) && row.reopen.tw_at_far) = true
      · simp only [htw, ↓reduceIte]
        obtain ⟨r1, hr1, hpost1, hnow1⟩ := output_tick_open_spec (bufLaw laws) (runsLaw laws) { row with now := now' } now1 hwf_now
        exact ⟨r1, hr1, hpost1, by rw [hnow1]; dsimp only; omega⟩
      · simp only [htw, Bool.false_eq_true, ↓reduceIte]
        exact ⟨{ row with now := now' }, rfl,
          ⟨hwf.wf_tx, hwf.wf_rx, rfl, rfl, rfl, rfl, hwf.sack_sync, hwf.rtt_cfg, hwf.rtt_b,
           rfl, rfl, fun h => h, Or.inr ⟨hwf_now, rfl, fun h => h, Or.inr rfl⟩⟩, hnow'v⟩
  obtain ⟨row1, hrow1, hpost1, hnow1⟩ := hstep
  rw [hrow1, bind_ok]
  obtain ⟨hcnt1, hread1⟩ := laws.rows.2.1 s.rows at_ row back hmut_r row1
  set closed : Bool := match row1.state with | .Closed => true | _ => false
  set s2 : Tcp M Bf Rn Rw Ow :=
    if row1.reports.pending then { s with rows := back (some row1), reports_owed := true }
    else { s with rows := back (some row1) }
  have hs2 : (if row1.reports.pending then ok (closed, { s with rows := back (some row1), reports_owed := true })
              else ok (closed, { s with rows := back (some row1) })) = ok (closed, s2) := by
    dsimp only [s2]; cases row1.reports.pending <;> simp only [Bool.false_eq_true, ↓reduceIte]
  have hs2_f : s2.clock = s.clock ∧ s2.key = s.key ∧ s2.turn = s.turn ∧
      s2.owed = s.owed ∧ s2.owed_len = s.owed_len ∧ s2.owed_start = s.owed_start ∧
      s2.deferred_mask = s.deferred_mask ∧ s2.deferred_at = s.deferred_at ∧
      s2.rows = back (some row1) := by
    dsimp only [s2]; cases row1.reports.pending <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hfin_tick : (if row1.reports.pending = true then
        ok (closed, { s with rows := back (some row1), reports_owed := true })
      else ok (closed, { s with rows := back (some row1) })) = ok (closed, s2) →
      ∃ (closed' : Bool) (s2' : Tcp M Bf Rn Rw Ow) (row1' : conn.Conn Bf Rn),
        (if row1.reports.pending = true then
          ok (closed, { s with rows := back (some row1), reports_owed := true })
         else ok (closed, { s with rows := back (some row1) })) = ok (closed', s2') ∧
        s2'.clock = s.clock ∧ s2'.key = s.key ∧ s2'.turn = s.turn ∧
        s2'.owed = s.owed ∧ s2'.owed_len = s.owed_len ∧ s2'.owed_start = s.owed_start ∧
        s2'.deferred_mask = s.deferred_mask ∧ s2'.deferred_at = s.deferred_at ∧
        (s.reports_owed = true → s2'.reports_owed = true) ∧
        (row1'.reports.pending = true → s2'.reports_owed = true) ∧
        mem.fictionet_corelayerRowsSelf_RowsConnInst.count s2'.rows =
          mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows ∧
        (∀ j, j ≠ at_ → mem.fictionet_corelayerRowsSelf_RowsConnInst.row s2'.rows j =
          mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j) ∧
        mem.fictionet_corelayerRowsSelf_RowsConnInst.row s2'.rows at_ = ok (some row1') ∧
        OpenArrivePost (bufLaw laws) (runsLaw laws) row row1' ∧
        row1'.now.val = max now1.val row.now.val ∧
        (closed' = true ↔ row1'.state = .Closed) ∧
        (closed' = false →
          ∃ r_now, r_now = (if now1 > row.now then now1 else row.now) ∧
            (if ((row.timers.wake <= now1) && (row.timers.wake < seq.FAR)) || ((now1 = seq.FAR) && row.reopen.tw_at_far) then
               output.Conn.tick
                 mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
                 mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
                 { row with now := r_now } now1
             else ok { row with now := r_now }) = ok row1') := by
    intro h_eq
    refine ⟨closed, s2, row1, h_eq, hs2_f.1, hs2_f.2.1, hs2_f.2.2.1, hs2_f.2.2.2.1, hs2_f.2.2.2.2.1,
      hs2_f.2.2.2.2.2.1, hs2_f.2.2.2.2.2.2.1, hs2_f.2.2.2.2.2.2.2.1,
      fun h => by dsimp only [s2]; cases row1.reports.pending <;> simp [h],
      fun h => by dsimp only [s2]; simp [h],
      by rw [hs2_f.2.2.2.2.2.2.2.2]; exact hcnt1,
      fun j hj => by rw [hs2_f.2.2.2.2.2.2.2.2, hread1 j]; simp only [hj, ↓reduceIte],
      by rw [hs2_f.2.2.2.2.2.2.2.2, hread1 at_]; simp,
      hpost1, hnow1, by cases hst : row1.state <;> simp [closed, hst], fun _ => ⟨now', rfl, ?_⟩⟩
    by_cases hw : ((row.timers.wake <= now1) && (row.timers.wake < seq.FAR)) = true
    · simp only [hw, Bool.true_or, ↓reduceIte] at hrow1 ⊢; exact hrow1
    · simp only [hw, Bool.false_eq_true, Bool.false_or, ↓reduceIte] at hrow1 ⊢; exact hrow1
  cases hst : row1.state <;> simp only [hst, bind_ok, uncurry_apply_pair] <;>
    exact by
      have hcl_eq : closed = match row1.state with | .Closed => true | _ => false := rfl
      rw [hst] at hcl_eq
      dsimp only at hcl_eq
      have h := hfin_tick hs2
      rw [hcl_eq] at h
      exact h

theorem tcp_take_general_phase2_spec {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (s : Tcp M Bf Rn Rw Ow) (net : fictionet_proto_tcp.segment.Network)
    (bytes : Slice U8) (sy : Syns) (ce : Bool) (now : U64)
    (decoded : fictionet_proto_tcp.segment.Decoded) (at_ : Usize) (row : conn.Conn Bf Rn)
    (hdec : fictionet_proto_tcp.segment.decode net bytes = ok (.Ok decoded))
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
  obtain ⟨h20, h65, -, h4do, -⟩ := decode_ok_bounds net bytes decoded hdec
  obtain ⟨seg, hseg_eq, -, -, hseg_fl, -, -, -, hseg_txt, hseg_sum⟩ := arrive_seg_of_spec decoded bytes h4do h65
  have hfind1 : Tcp.find_for mem s1 net decoded.fields.source_port decoded.fields.destination_port = ok (some at_) :=
    find_for_congr mem s s1 net _ _ (by rw [hs1_rows]) (fun _ => by rw [hs1_rows]) (some at_) hfind
  rw [hdec, bind_ok]
  dsimp only
  rw [hseg_eq, bind_ok, hseg_fl, hign, bind_ok]
  simp only [Bool.false_eq_true, ↓reduceIte, hfind1, bind_ok]
  rw [(owedLaw laws).as_ref s1.owed, bind_ok]
  have hslot1 : SlotSome mem s1 at_ row := by
    obtain ⟨n, hn, hlt, hr⟩ := hslot; exact ⟨n, by rw [hs1_rows]; exact hn, hlt, by rw [hs1_rows]; exact hr⟩
  obtain ⟨closed, s2, row_t, htick_call, hs2_clk, hs2_key, hs2_turn, hs2_owed, hs2_olen, hs2_ost,
    hs2_dm, hs2_da, hs2_rep_m, hs2_rep_p, hs2_cnt, hs2_other, hs2_at, hpost_t, hnow_t, hcl_iff, -⟩ :=
    tcp_tick_row_for_take_open_spec mem laws s1 at_ row now1 hslot1 hwf
  have hclosed_f : closed = false := by
    cases hc : closed with
    | false => rfl
    | true =>
      exfalso
      have hst_cl : row_t.state = .Closed := (hcl_iff.mp hc)
      unfold Tcp.tick_row_for_take at htick_call
      obtain ⟨o_t, back_t, hr_t, hm_t⟩ := laws.rows.1 s1.rows at_
      have ⟨_, _, _, hrs⟩ := hslot1
      rw [hrs] at hr_t; obtain rfl := ok_inj hr_t
      rw [hm_t, bind_ok] at htick_call; simp only [uncurry_apply_pair] at htick_call
      set rnow := if now1 > row.now then now1 else row.now
      have hrnow : (if now1 > row.now then ok now1 else ok row.now) = ok rnow := by
        by_cases h : now1 > row.now <;> simp only [h, ↓reduceIte, rnow]
      obtain ⟨⟨t_r, ec, er⟩, hinner, houter⟩ := bind_ok_inv htick_call
      have hec_true : ec = true := by
        change (if er = true then
            ok (ec, { s1 with rows := t_r, reports_owed := true })
          else ok (ec, { s1 with rows := t_r })) = ok (closed, s2) at houter
        cases er <;> simp only [Bool.false_eq_true, ↓reduceIte] at houter <;>
          exact (Prod.mk.inj (ok_inj houter)).1.trans hc
      rw [hrnow, bind_ok, seq_reached_spec, bind_ok] at hinner
      by_cases hw : ((row.timers.wake <= now1) && (row.timers.wake < seq.FAR)) = true
      · simp only [hw, ↓reduceIte] at hinner
        obtain ⟨r0, hr0, hrest⟩ := bind_ok_inv hinner
        have hne_cl := hno_tick_close r0 hr0
        cases hst0 : r0.state <;> simp only [hst0, bind_ok, uncurry_apply_pair] at hrest
        · exact hne_cl hst0
        all_goals (have h := (Prod.mk.inj (Prod.mk.inj (ok_inj hrest)).2).1; exact Bool.noConfusion (h.trans hec_true))
      · simp only [hw, Bool.false_eq_true, ↓reduceIte] at hinner
        by_cases htw : ((now1 = seq.FAR) && row.reopen.tw_at_far) = true
        · simp only [htw, ↓reduceIte] at hinner
          obtain ⟨r0, hr0, hrest⟩ := bind_ok_inv hinner
          have hne_cl := hno_tick_close r0 hr0
          cases hst0 : r0.state <;> simp only [hst0, bind_ok, uncurry_apply_pair] at hrest
          · exact hne_cl hst0
          all_goals (have h := (Prod.mk.inj (Prod.mk.inj (ok_inj hrest)).2).1; exact Bool.noConfusion (h.trans hec_true))
        · simp only [htw, Bool.false_eq_true, ↓reduceIte, bind_ok] at hinner
          have hos := hwf.open_state
          cases hst0 : row.state <;> simp [IsOpenDataState, hst0] at hos hinner
          all_goals exact Bool.noConfusion (hinner.2.1.symm.trans hec_true)
  have hne_cl_t : row_t.state ≠ .Closed := fun h => by have := hcl_iff.mpr h; rw [hclosed_f] at this; cases this
  obtain ⟨htxt, hrxt, htxct, hrxct, hect, hsct, hsynct, hrttct, hrttbt, hgent, hendst, hrept, hdisjt⟩ := hpost_t
  obtain ⟨hwf_t, hdef_t, hack_t, hwake_t⟩ := hdisjt.resolve_left hne_cl_t
  obtain ⟨o, back, hrow_r, hmut_r⟩ := laws.rows.1 s2.rows at_
  rw [hs2_at] at hrow_r; obtain rfl := ok_inj hrow_r
  obtain ⟨reply, row1, harw, hpost1, hnow_r1, hrep_none⟩ :=
    arrive_row_with_open_nofin_spec (bufLaw laws) (runsLaw laws) row_t decoded seg bytes net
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
  set rep_o := if row1.reports.pending then true else s2.reports_owed
  have hrep_o : (if row1.reports.pending then ok true else ok s2.reports_owed) = ok rep_o := by
    dsimp only [rep_o]; cases row1.reports.pending <;> simp only [Bool.false_eq_true, ↓reduceIte]
  obtain ⟨hcnt_w, hread_w⟩ := laws.rows.2.1 s2.rows at_ row_t back hmut_r row1
  have hfin_none :
      ∃ arr s',
        ok (Arrived.Row at_, { s2 with rows := back (some row1), reports_owed := rep_o }) = ok (arr, s') ∧
        Phase2TakePost mem laws s s' now at_ row arr :=
    ⟨.Row at_, _, rfl, by rw [hs2_clk]; exact hs1_clk, by rw [hs2_key]; exact hs1_meta.1,
      by rw [hs2_turn]; exact hs1_meta.2.1, by rw [hs2_ost]; exact hs1_owed.2.2,
      by rw [hs2_dm]; exact hs1_meta.2.2.2.1, by rw [hs2_da]; exact hs1_meta.2.2.2.2,
      by rw [hs2_owed, hs1_owed.1], by rw [hs2_owed, hs2_olen, hs1_owed.1, hs1_owed.2.1]; exact howed_le,
      fun h => by dsimp only [rep_o]; have := hs2_rep_m (by rw [hs1_meta.2.2.1]; exact h); rw [this]; split <;> rfl,
      by rw [hcnt_w, hs2_cnt, hs1_rows],
      fun j hj => by rw [hread_w j]; simp only [hj, ↓reduceIte]; rw [hs2_other j hj, hs1_rows],
      Or.inr (Or.inr ⟨rfl, row1, by rw [hread_w at_]; simp, hpost_comp, hnow_comp,
        fun h => Or.inr (by dsimp only [rep_o]; simp [h]),
        fun _ => ⟨by rw [hs2_owed, hs1_owed.1], by rw [hs2_olen, hs1_owed.2.1]⟩⟩)⟩
  have hfin_some : ∀ (rst_tos : U8) (rst_hop : Option U8), reply ≠ .None →
      ∃ arr s',
        (do
          let ends ← ends_of net decoded.fields.source_port decoded.fields.destination_port
          let s3 ← Tcp.owe_with mem { s2 with rows := back (some row1), reports_owed := rep_o } ends reply rst_tos rst_hop
          ok (Arrived.Row at_, s3)) = ok (arr, s') ∧
        Phase2TakePost mem laws s s' now at_ row arr := by
    intro rst_tos rst_hop hne_none
    obtain ⟨ends, hends_eq, -, -⟩ := ends_of_spec net decoded.fields.source_port decoded.fields.destination_port
    set s_pre : Tcp M Bf Rn Rw Ow := { s2 with rows := back (some row1), reports_owed := rep_o }
    obtain ⟨s3, hs3, hs3eq, how_cap3, how_le3, -, -⟩ := tcp_owe_with_spec mem laws s_pre ends reply rst_tos rst_hop
      (by dsimp only [s_pre]; rw [hs2_owed, hs1_owed.1]; exact howed_pos)
      (by dsimp only [s_pre]; rw [hs2_owed, hs1_owed.1]; exact howed_ok)
      (by dsimp only [s_pre]; rw [hs2_owed, hs2_olen, hs1_owed.1, hs1_owed.2.1]; exact howed_le)
      (by dsimp only [s_pre]; rw [hs2_owed, hs2_ost, hs1_owed.1, hs1_owed.2.2]; exact howed_st)
    rw [hends_eq, bind_ok, hs3, bind_ok]
    exact ⟨.Row at_, s3, rfl, by rw [hs3eq]; dsimp only [s_pre]; rw [hs2_clk]; exact hs1_clk,
      by rw [hs3eq]; dsimp only [s_pre]; rw [hs2_key]; exact hs1_meta.1,
      by rw [hs3eq]; dsimp only [s_pre]; rw [hs2_turn]; exact hs1_meta.2.1,
      by rw [hs3eq]; dsimp only [s_pre]; rw [hs2_ost]; exact hs1_owed.2.2,
      by rw [hs3eq]; dsimp only [s_pre]; rw [hs2_dm]; exact hs1_meta.2.2.2.1,
      by rw [hs3eq]; dsimp only [s_pre]; rw [hs2_da]; exact hs1_meta.2.2.2.2,
      by rw [how_cap3]; dsimp only [s_pre]; rw [hs2_owed, hs1_owed.1], how_le3,
      fun h => by rw [hs3eq]; dsimp only [s_pre, rep_o]; have := hs2_rep_m (by rw [hs1_meta.2.2.1]; exact h); rw [this]; split <;> rfl,
      by rw [hs3eq]; dsimp only [s_pre]; rw [hcnt_w, hs2_cnt, hs1_rows],
      fun j hj => by rw [hs3eq]; dsimp only [s_pre]; rw [hread_w j]; simp only [hj, ↓reduceIte]; rw [hs2_other j hj, hs1_rows],
      Or.inr (Or.inr ⟨rfl, row1, by rw [hs3eq]; dsimp only [s_pre]; rw [hread_w at_]; simp, hpost_comp,
        hnow_comp, fun h => Or.inr (by rw [hs3eq]; dsimp only [s_pre, rep_o]; simp [h]),
        fun hne => absurd (hrep_none hne) hne_none⟩)⟩
  by_cases hfull : s1.owed_len = Slice.len ((owedLaw laws).view s1.owed)
  · simp only [hfull, ↓reduceIte]
    rw [row_would_owe_reset_open_data_spec mem s1 at_ row seg now1 hslot1 hwf.open_state, bind_ok]
    by_cases hwo : (((seg.flags &&& arrive.RST) = 0#u8) &&
        ((((row.timers.retransmit <= now1) && (row.timers.retransmit < seq.FAR)) &&
          (row.send.max > row.send.una)) ||
         ((row.user_timeout_at <= now1) && (row.user_timeout_at < seq.FAR)))) = true
    · simp only [hwo, ↓reduceIte]
      have hfull_v : s.owed_len.val = ((owedLaw laws).view s.owed).length := by
        have := congrArg UScalar.val hfull
        rw [Slice.len_val, hs1_owed.1, hs1_owed.2.1] at this; exact this
      exact ⟨.Untaken, s1, rfl, hs1_clk, hs1_meta.1, hs1_meta.2.1, hs1_owed.2.2,
        hs1_meta.2.2.2.1, hs1_meta.2.2.2.2, by rw [hs1_owed.1],
        by rw [hs1_owed.1, hs1_owed.2.1]; exact howed_le,
        fun h => by rw [hs1_meta.2.2.1]; exact h, by rw [hs1_rows],
        fun j _ => by rw [hs1_rows],
        Or.inl ⟨rfl, hs1_owed.1, hs1_owed.2.1, hs1_meta.2.2.1, hfull_v,
          by obtain ⟨_, _, _, hr⟩ := hslot; rw [hs1_rows]; exact hr⟩⟩
    · simp only [hwo, Bool.false_eq_true, ↓reduceIte, htick_call, hclosed_f, bind_ok, uncurry_apply_pair,
        hmut_r, harw]
      cases row1.state <;>
        (simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, htos1, uncurry_apply_pair, hrep_o];
         cases hrep_c : reply with
         | None => simp only [bind_ok, ↓reduceIte]; exact hfin_none
         | _ => simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]; rw [← hrep_c]; exact hfin_some _ _ (by simp [hrep_c]))
  · simp only [hfull, ↓reduceIte, htick_call, hclosed_f, bind_ok, uncurry_apply_pair, hmut_r, harw]
    cases row1.state <;>
      (simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, htos1, uncurry_apply_pair, hrep_o];
       cases hrep_c : reply with
       | None => simp only [bind_ok, ↓reduceIte]; exact hfin_none
       | _ => simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]; rw [← hrep_c]; exact hfin_some _ _ (by simp [hrep_c]))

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
      sack_cap := by rw [hr3_base]; exact hwf.sack_cap
      early_cap := by rw [hr3_base]; exact hwf.early_cap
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
    (hrow2eq : row2 = { row1 with send := { row1.send with window := row2.send.window, wl1 := row2.send.wl1, wl2 := row2.send.wl2 } })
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
      sack_sync := by intro hz; rw [hrow3eq, hrow2eq] at hz ⊢; exact hsync1 hz
      sack_cap := by rw [hrow3eq, hrow2eq, hcap1, hrow0_eq]; exact hwf.sack_cap
      early_cap := by rw [hr3_rx]; exact hwf.early_cap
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
    Or.inr ⟨hr3_wf, by rw [hrow3eq, hrow2eq, hdef1, hrow0_eq],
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
    (hdec : fictionet_proto_tcp.segment.decode net bytes = ok (.Ok decoded))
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
  obtain ⟨h20, h65, -, -, hports⟩ := decode_ok_bounds net bytes decoded hdec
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
    have hopt_step : ∃ (opt_ok : Bool) (opt_sum : U64) (stamps : Option (U32 × U32)),
        (if data_off = 8#usize then do
           let o0 ← be32 bytes 20#usize
           let o11 ← be32 bytes 24#usize
           let o2 ← be32 bytes 28#usize
           let i18 ← lift (core.convert.num.FromU64U32.from o0)
           let i19 ← lift (core.convert.num.FromU64U32.from o11)
           let i20 ← i18 + i19
           let i21 ← lift (core.convert.num.FromU64U32.from o2)
           let sum ← i20 + i21
           let (ok_ts, ts) ←
             if o0 = 16844810#u32 then ok (true, some (o11, o2))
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
               else ok (false, none)
           let b4 ← arrive.Conn.paws_rejects_fields
             mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
             mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
             row flags ts
           ok (ok_ts && (¬ b4), sum, ts)
         else ok (true, 0#u64, none)) = ok (opt_ok, opt_sum, stamps) ∧
        opt_sum.val < 3 * 2 ^ 32 := by
      by_cases hdo8 : data_off = 8#usize
      · simp only [hdo8, ↓reduceIte]
        have h32 : 32 ≤ bytes.length := by
          have h8 : (8#usize).val = 8 := rfl
          have : data_off.val = 8 := by rw [hdo8]; exact h8
          rw [hhdr_lenv, h4s, this] at hhdr_le_bytes; omega
        obtain ⟨o0, ho0⟩ := be32_spec bytes 20#usize (by have : (20#usize).val = 20 := rfl; omega)
        obtain ⟨o11, ho11⟩ := be32_spec bytes 24#usize (by have : (24#usize).val = 24 := rfl; omega)
        obtain ⟨o2, ho2⟩ := be32_spec bytes 28#usize (by have : (28#usize).val = 28 := rfl; omega)
        have hf32 : ∀ x : U32, (core.convert.num.FromU64U32.from x).val < 2 ^ 32 := fun x => by
          rw [core.convert.num.FromU64U32.from_val_eq]; exact x.bv.isLt
        have hlo0 := hf32 o0; have hlo1 := hf32 o11; have hlo2 := hf32 o2
        obtain ⟨i20, hi20, hi20v⟩ := ok_of_spec
          (UScalar.add_spec (x := core.convert.num.FromU64U32.from o0) (y := core.convert.num.FromU64U32.from o11)
            (by rw [u64_scalar_max_val]; omega))
        obtain ⟨os, hos, hosv⟩ := ok_of_spec
          (UScalar.add_spec (x := i20) (y := core.convert.num.FromU64U32.from o2)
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
            obtain ⟨i22, hi22, -⟩ := ok_of_spec (UScalar.ShiftRight_IScalar_spec (x := o0) (y := 16#i32) (by decide) (by simp only [UScalarTy.numBits]; decide))
            simp only [hi22, lift, bind_ok]
            by_cases hm2 : (decide (i22 = 2058#u32) && decide (UScalar.cast .U16 o2 = 0#u16)) = true
            · simp only [hm2, ↓reduceIte]
              obtain ⟨i24, hi24, -, -⟩ := ok_of_spec (UScalar.ShiftLeft_IScalar_spec o0 16#i32 (UScalar.size .U32) (by decide) (by simp only [UScalarTy.numBits]; decide) rfl)
              obtain ⟨i25, hi25, -⟩ := ok_of_spec (UScalar.ShiftRight_IScalar_spec (x := o11) (y := 16#i32) (by decide) (by simp only [UScalarTy.numBits]; decide))
              obtain ⟨i27, hi27, -, -⟩ := ok_of_spec (UScalar.ShiftLeft_IScalar_spec o11 16#i32 (UScalar.size .U32) (by decide) (by simp only [UScalarTy.numBits]; decide) rfl)
              obtain ⟨i28, hi28, -⟩ := ok_of_spec (UScalar.ShiftRight_IScalar_spec (x := o2) (y := 16#i32) (by decide) (by simp only [UScalarTy.numBits]; decide))
              simp only [hi24, hi25, lift, hi27, hi28, bind_ok]
              exact ⟨true, some (i24 ||| i25, i27 ||| i28), rfl⟩
            · simp only [hm2, Bool.false_eq_true, ↓reduceIte]; exact ⟨false, none, rfl⟩
        obtain ⟨ok_ts, ts, hts_eq⟩ := hts_parse
        simp only [lift, bind_ok] at hts_eq
        obtain ⟨b4, hb4⟩ := arrive_paws_rejects_fields_spec
          mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
          mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
          row flags ts
        simp only [ho0, ho11, ho2, lift, hi20, hos, hts_eq, hb4, bind_ok, uncurry_apply_pair]
        exact ⟨ok_ts && decide (¬ b4 = true), os, ts, rfl, by omega⟩
      · simp only [hdo8, ↓reduceIte]
        exact ⟨true, 0#u64, none, rfl, by decide⟩
    obtain ⟨opt_ok, opt_sum, stamps, hopt_eq, hopt_lt⟩ := hopt_step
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
    obtain ⟨hdr_tot, hhdr_tot, -⟩ := ok_of_spec
      (UScalar.add_spec (x := i28) (y := opt_sum) (by rw [u64_scalar_max_val]; omega))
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
            by_cases hfg : ((decide (Slice.len bytes <= row.tx_max_len) && decide (seq_w = wnxt)) &&
                decide (row.recv.early.len = 0#usize)) = true
            swap
            · simp only [hfg, Bool.false_eq_true, ↓reduceIte, heta_row']; exact hfb_row
            simp only [lift, bind_ok] at hopt_eq
            simp only [hfg, ↓reduceIte, heta_row', hopt_eq, bind_ok, uncurry_apply_pair]
            have he0 : row.recv.early.len = 0#usize := by
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hfg; exact hfg.2
            by_cases hop : opt_ok = true
            · simp only [hop, ↓reduceIte, lift, bind_ok, hi20, hi22, hi24, hi26, hi28, hhdr_tot, htext]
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
                    have hrb_eq : ({ row with state := .Established, idle := .Off, send := { row.send with fin := .None }, recv := { row.recv with buffer := r_buf } } : conn.Conn Bf Rn) = row_d := by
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
                      { row with state := .Established, idle := .Off, has_rx_ack_window := true, last_rx_ack_window := window, now := rnow, send := { row.send with max_window := mw, fin := .None }, recv := { row.recv with buffer := r_buf } }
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
                    cases stamps with
                    | none =>
                      simp only [bind_ok]
                      obtain ⟨i38, i39, row3, hi38, hi39, hrow3, hpost3, hnow3, hrep3⟩ :=
                        tcp_take_fast_rx_data_spec mem laws s now row text hwf he0 htext_le r_buf row1 rnow mw row1
                          hrnowv hmw_lt hwf_r hcap_r hlen_r htxt_le_win htxt_le_rm hnxt_lt61 hrow1eq' hwin1_le rfl
                      rw [hi38, bind_ok, hi39, bind_ok, hrow3, bind_ok]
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
                    | some p =>
                      rcases p with ⟨ts_val, _⟩
                      simp only [uncurry_apply_pair]
                      set ts_new := if row1.recv.next <= row1.last_ack_sent then ts_val else row1.ts_recent
                      set rc_new := if row1.recv.next <= row1.last_ack_sent then { row1.recv_cold with ts_recent_at := row1.now } else row1.recv_cold
                      have hts_new : (if row1.recv.next <= row1.last_ack_sent then ok (ts_val, { row1.recv_cold with ts_recent_at := row1.now }) else ok (row1.ts_recent, row1.recv_cold)) = ok (ts_new, rc_new) := by
                        dsimp only [ts_new, rc_new]; by_cases hts : row1.recv.next <= row1.last_ack_sent <;> simp only [hts, ↓reduceIte]
                      rw [hts_new, bind_ok]
                      simp only [uncurry_apply_pair, bind_ok]
                      set row1' : conn.Conn Bf Rn := { row1 with ts_recent := ts_new, recv_cold := rc_new }
                      obtain ⟨i38, i39, row3, hi38, hi39, hrow3, hpost3, hnow3, hrep3⟩ :=
                        tcp_take_fast_rx_data_spec mem laws s now row text hwf he0 htext_le r_buf row1' rnow mw row1
                          hrnowv hmw_lt hwf_r hcap_r hlen_r htxt_le_win htxt_le_rm hnxt_lt61 hrow1eq' hwin1_le rfl
                      rw [hi38, bind_ok, hi39, bind_ok, hrow3, bind_ok]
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
                      { row with state := .Established, idle := .Off, has_rx_ack_window := true, last_rx_ack_window := window, now := rnow, send := { row.send with max_window := mw, fin := .None } }
                    have hrow0_eq : row0 = { row with has_rx_ack_window := row0.has_rx_ack_window, last_rx_ack_window := row0.last_rx_ack_window, now := rnow, send := { row.send with max_window := mw } } := by
                      dsimp only [row0]; rw [← hst, ← hf, ← hid]
                    obtain ⟨row1, hrow1, hrow1eq, hnxt1, hwf_tx1, hst_tx1, -, -, hinv1, hcap1, hsync1, hrtt1, hcg1,
                      hdef1, -, -, -, -, -, hwake1⟩ :=
                      arrive_advance_una_spec (bufLaw laws) (runsLaw laws) row0 ack stamps
                        (by rw [hrow0_eq]; exact hwf.wf_tx)
                        (by unfold SackBoardInv; rw [hrow0_eq]; exact hwf.sack_inv)
                        (by rw [hrow0_eq]; exact hwf.sack_cap)
                        (by intro hz; rw [hrow0_eq] at hz ⊢; exact hwf.sack_sync hz)
                        ⟨by rw [hrow0_eq]; exact hwf.send_iss_una, by rw [hrow0_eq]; exact hwf.send_una_nxt,
                         by rw [hrow0_eq]; exact hwf.send_nxt_max, by rw [hrow0_eq]; exact hwf.send_max_lim⟩
                        (by rw [hrow0_eq]; exact hwf.send_span)
                        (by rw [hrow0_eq]; exact Nat.le_of_lt hf2.1) (by rw [hrow0_eq]; exact hf2.2)
                        (by rw [hrow0_eq]; exact hwf.cong_wf.1)
                        (by rw [hrow0_eq]; exact hwf.rtt_cfg) (by rw [hrow0_eq]; exact hwf.rtt_b)
                    obtain ⟨row2, hrow2, hrow2eq, hwin2_case⟩ := arrive_update_window_scaled_spec
                      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
                      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
                      row1 row1.recv.next ack offered
                    have hwin2_le : row2.send.window.val ≤ 1073741824 := by
                      rcases hwin2_case with hw | hw
                      · rw [hw]; omega
                      · rw [hw, hrow1eq, hrow0_eq]; exact hwf.send_win
                    dsimp only [row0] at hrow1
                    rw [hrnow, bind_ok, hoff, bind_ok, hmw, bind_ok, hrow1, bind_ok, hrow2, bind_ok]
                    cases stamps with
                    | none =>
                      simp only [bind_ok]
                      obtain ⟨hpost3, hnow3, hrep3⟩ :=
                        tcp_take_fast_ack_post_spec mem laws s now row row0 row1 row2 row2 rnow mw ack hwf hrnowv hmw_lt
                          hf2.1 hf2.2 hrow0_eq hrow1eq hnxt1 hwf_tx1 (by rw [hst_tx1]) hinv1 hcap1 hsync1 hrtt1 hcg1 hdef1 hwake1
                          hrow2eq hwin2_le rfl
                      obtain ⟨u3, hu3, -⟩ := conn_unsent_spec
                        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
                        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst row2
                      rw [hu3, bind_ok]
                      have he_o : ({ row2 with owes := true, resend := row2.resend, keep_alive_owed := row2.keep_alive_owed } : conn.Conn Bf Rn) = { row2 with owes := true } := rfl
                      have he_n : ({ row2 with resend := row2.resend, keep_alive_owed := row2.keep_alive_owed } : conn.Conn Bf Rn) = row2 := rfl
                      cases hr : row2.resend <;> cases hk : row2.keep_alive_owed <;>
                        (simp only [bind_ok, uncurry_apply_pair];
                         split
                         · rw [← hr, ← hk, he_o]; exact ⟨.Row at_, _, rfl, hmk_post_gen row2 _ hpost3 hnow3 hrep3 (Or.inr rfl)⟩
                         · rw [← hr, ← hk, he_n]; exact ⟨.Row at_, _, rfl, hmk_post_gen row2 _ hpost3 hnow3 hrep3 (Or.inl rfl)⟩)
                    | some p =>
                      rcases p with ⟨ts_val, _⟩
                      simp only [uncurry_apply_pair]
                      set ts_new := if row2.recv.next <= row2.last_ack_sent then ts_val else row2.ts_recent
                      set rc_new := if row2.recv.next <= row2.last_ack_sent then { row2.recv_cold with ts_recent_at := row2.now } else row2.recv_cold
                      have hts_new : (if row2.recv.next <= row2.last_ack_sent then ok (ts_val, { row2.recv_cold with ts_recent_at := row2.now }) else ok (row2.ts_recent, row2.recv_cold)) = ok (ts_new, rc_new) := by
                        dsimp only [ts_new, rc_new]; by_cases hts : row2.recv.next <= row2.last_ack_sent <;> simp only [hts, ↓reduceIte]
                      rw [hts_new, bind_ok]
                      simp only [uncurry_apply_pair, bind_ok]
                      set row3 : conn.Conn Bf Rn := { row2 with ts_recent := ts_new, recv_cold := rc_new }
                      obtain ⟨hpost3, hnow3, hrep3⟩ :=
                        tcp_take_fast_ack_post_spec mem laws s now row row0 row1 row2 row3 rnow mw ack hwf hrnowv hmw_lt
                          hf2.1 hf2.2 hrow0_eq hrow1eq hnxt1 hwf_tx1 (by rw [hst_tx1]) hinv1 hcap1 hsync1 hrtt1 hcg1 hdef1 hwake1
                          hrow2eq hwin2_le rfl
                      obtain ⟨u3, hu3, -⟩ := conn_unsent_spec
                        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
                        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst row3
                      rw [hu3, bind_ok]
                      have he_o : ({ row3 with owes := true, resend := row3.resend, keep_alive_owed := row3.keep_alive_owed } : conn.Conn Bf Rn) = { row3 with owes := true } := rfl
                      have he_n : ({ row3 with resend := row3.resend, keep_alive_owed := row3.keep_alive_owed } : conn.Conn Bf Rn) = row3 := rfl
                      cases hr : row3.resend <;> cases hk : row3.keep_alive_owed <;>
                        (simp only [bind_ok, uncurry_apply_pair];
                         split
                         · rw [← hr, ← hk, he_o]; exact ⟨.Row at_, _, rfl, hmk_post_gen row3 _ hpost3 hnow3 hrep3 (Or.inr rfl)⟩
                         · rw [← hr, ← hk, he_n]; exact ⟨.Row at_, _, rfl, hmk_post_gen row3 _ hpost3 hnow3 hrep3 (Or.inl rfl)⟩)
                · simp only [hf2, Bool.false_eq_true, ↓reduceIte]; exact hfb_row
            · simp only [hop, Bool.false_eq_true, ↓reduceIte]; exact hfb_row
  · simp only [hhdr_ok, Bool.false_eq_true, ↓reduceIte]
    exact htg_fallback s1 hs1_clk_eq hs1_meta.1 hs1_meta.2.1 hs1_owed.1 hs1_owed.2.1 hs1_owed.2.2
      hs1_meta.2.2.1 hs1_meta.2.2.2.1 hs1_meta.2.2.2.2 (by rw [hs1_rows]) (fun _ => by rw [hs1_rows])

theorem tcp_take_with_ce_phase2_spec {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (s : Tcp M Bf Rn Rw Ow) (net : fictionet_proto_tcp.segment.Network)
    (bytes : Slice U8) (sy : Syns) (ce : Bool) (now : U64)
    (decoded : fictionet_proto_tcp.segment.Decoded) (at_ : Usize) (row : conn.Conn Bf Rn)
    (hdec : fictionet_proto_tcp.segment.decode net bytes = ok (.Ok decoded))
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

#print axioms open_ne_synr
#print axioms open_ne_tw
#print axioms open_ne_closed
#print axioms open_has_four_tuple
#print axioms open_hi_u64
#print axioms decode_ok_bounds
#print axioms arrive_seg_of_spec
#print axioms arrive_segment_length_spec
#print axioms arrive_reset_for_spec
#print axioms ends_of_spec
#print axioms tcp_step_clock_spec
#print axioms conn_tx_tos_spec
#print axioms tcp_owe_with_spec
#print axioms find_for_congr
#print axioms pseudo_const_lt
#print axioms arrive_text_nofin_open_spec
#print axioms arrive_ingest_sack_sync_spec
#print axioms output_tick_open_spec
#print axioms arrive_ack_open_spec
#print axioms arrive_open_general_nofin_spec
#print axioms arrive_open_nofin_spec
#print axioms arrive_open_with_nofin_spec
#print axioms arrive_row_with_open_nofin_spec
#print axioms tcp_take_general_phase2_spec
#print axioms tcp_take_phase2_spec
#print axioms tcp_take_with_ce_phase2_spec

end TcpLayerTopDataTake
