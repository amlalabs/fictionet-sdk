import TcpLayerTopTimersRowEmit
import TcpLayerTopTimersRowEmitInputs
import TcpLayerTopTimersSendRfc
import TcpLayerTopTimersEmitRow
import TcpLayerTopTimersEmitSent
import TcpLayerTopTimersBurstSentSentCursor
import TcpLayerTopRowReads
import TcpLayerTopRowsInvPlus
import TcpLayerTopRowReadsSynRecvMax
import TcpLayerTopRowsInvPlusSynEmit
import TcpLayerTopFrame
import TcpLayerTopCloseLog
import TcpLayerTier1
import Endpoints
import TcpProtoSpec.Replies
import TcpProtoSpec.Progress

/-! # Active-Emit Discharges for `Layer.emit` on `Prepared.Row`

Standalone discharges on the current candidate for the active `RowMatchesInc` fields,
`ValidTraceUntimed` side conditions, wire-level SYN / ECN / option rules (`SendRules`),
and `RowReads` preservation across a prepared-row `Layer.emit` step:

1. **Section 1 (`ValidTraceUntimed` & Reopen):**
   - `isnKeyedOk_tcp`: unconditional `TcpProtoSpec.IsnKeyedOk (tcpLocalConfigOf rb)`
     via concrete SipHash-2-4 witnesses on distinct keys and distinct 4-tuples;
   - `not_timeWait_expired_after_emit`: unconditional `s'.clock.val < twAnchor + 2 * mslMs`
     from `NotBeforeInv.time_wait_exact` whenever TIME-WAIT has not expired;
   - `reopenIsnOk_of_reopen_seat`: `TcpProtoSpec.ReopenIsnOk` directly from the seated
     TIME-WAIT reopen ISS (`seat_syn_iss_spec` / `plan_row_reopen_isn_rfc`);
   - `tsClockOk_of_ts_sync`: `TcpProtoSpec.TsClockOk` from `RowMatchesInc.ts_sync`;
   - `agreedOk_after_emit_nonSyn`, `agreedOk_after_emit_synSent`,
     `agreedOk_after_emit_synAck_nonCrossing`: `TcpProtoSpec.AgreedOk` across `.sent tx`.

2. **Section 2 (Core Active `RowMatchesInc` Fields):**
   - `activeClose_snoc_sent`, `ourFinAcked_snoc_sent`, `state_sync_after_emit`:
     `RowMatchesInc.state_sync` (including `SynReceived → FinWait1`,
     `Established → FinWait1`, and `CloseWait → LastAck`);
   - `phase_eq_after_emit`: `RowMatchesInc.phase_eq`;
   - `snd_sync_after_emit`: `RowMatchesInc.snd_sync` for both established/subsequent
     sends (`iss < max`) and first SYN / SYN-ACK (`max = iss`, `max_window = 0`);
   - `crossing_offers_after_emit`: unconditional `RowMatchesInc.crossing_offers`;
   - `ack_allowance_sync_after_emit`: unconditional `RowMatchesInc.ack_allowance_sync`.

3. **Section 3 (Wire-Level Options & SYN Active Fields):**
   - `options_wire_facts`, `outgoing_wire_facts`, `write_wire_facts`: complete
     wire-level option & ECN/URG flag extraction from `output.Conn.write`;
   - `syn_sent_syns_after_emit`: unconditional `RowMatchesInc.syn_sent_syns`
     (all 5 clauses including `window` via `emit_syn_window`);
   - `our_syns_ws_after_emit`: `RowMatchesInc.our_syns_ws` across non-crossing sends.

4. **Section 4 (Sequence, Byte-Stream, & Timestamp Active Fields):**
   - `sentBefore_snoc_sent_iff`, `sent_before_after_emit`: `RowMatchesInc.sent_before`;
   - `newOctets_of_sentBefore`, `written_eq_after_emit`: `RowMatchesInc.written_eq`;
   - `ts_sync_after_emit`, `tsClockOk_after_emit`: `RowMatchesInc.ts_sync` and
     `TsClockOk` across both zero-text and positive-text sends.

5. **Section 5 (Keep-Alive, ZWP, Karn, Retransmission, & ECN Active Fields):**
   - `alive_sync_after_emit`: `RowMatchesInc.alive_sync`;
   - `karn_sync_after_emit`: `RowMatchesInc.karn_sync` across all `sent_karn` arms;
   - `stalledSince_snoc_sent`, `probeTransmissions_snoc_sent`, `retrans_sync_after_emit`,
     `retrans_timer_ge_lastSend_after_emit`;
   - `tx_tos_ect_iff`, `ecn_sync_after_emit` (`RowMatchesInc.ecn_sync`).

6. **Section 6 (`owed_sync`, `cong_sync`, `SendRules` Wire Core, and `RowReads`):**
   - `owed_sync_after_emit` derives queue order and covered ACKs from a valid send;
   - `cong_sync_preserved_after_emit`: all preserved `RowMatchesInc.cong_sync` clauses
     (including `rowPreviousLoss`, `rowAvoidanceHistory`, `rowRepairHistory`, and
     `RoundSync` outside active episode data sends);
   - `sendRules_ecn_after_emit`, `sendRules_flags_and_options_after_emit`;
   - `rowReads_after_emit_of_core`: `RowReads` helper wiring landed
     `synSentFresh_after_sent`, `synRecvMaxLe_after_sent`, and `FinAckOwed`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopFrame
open TcpLayerTopTimersRowEmit
open TcpLayerTopTimersRowEmitInputs
open TcpLayerTopTimersEmitRow
open TcpLayerTopTimersEmitSent
open TcpLayerTopTimersBurstSent
open TcpLayerTopRowReads
open TcpLayerTopRowsInvPlus
open TcpLayerTopTimersBurstHost (PreparedRowReady)
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersRowEmitActive

/-- Boolean indicator for `conn.Ecn = .On`. -/
abbrev ecnIsOn : conn.Ecn → Bool | .On => true | .Off => false
/-- Boolean indicator for `conn.Scaling = .On`. -/
abbrev scalingIsOn : conn.Scaling → Bool | .On => true | .Off => false
/-- Boolean indicator for `conn.Sack = .On`. -/
abbrev sackIsOn : conn.Sack → Bool | .On => true | .Off => false
/-- Boolean indicator for `conn.Stamps = .On`. -/
abbrev stampsIsOn : conn.Stamps → Bool | .On => true | .Off => false

/-! ## Section 1: `ValidTraceUntimed` & Reopen Discharges -/

section ValidTraceAndReopen

private def zeroKey : Std.Array U8 32#usize :=
  Std.Array.make 32#usize
    [ 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8,
      0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8,
      0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8,
      0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8 ]

private def oneKey : Std.Array U8 32#usize :=
  Std.Array.make 32#usize
    [ 1#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8,
      0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8,
      0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8,
      0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8 ]

private theorem key_word_zeroKey_at (off : Usize) (h : off.val + 7 < 32) :
    fictionet_core.siphash.key_word zeroKey off = ok 0#u64 := by
  have hnb : 32 ≤ 2 ^ System.Platform.numBits := by
    rcases System.Platform.numBits_eq with e | e <;> rw [e] <;> norm_num
  have hzero_el : ∀ k : Fin 32, zeroKey.val[k.val]'(by show k.val < 32; exact k.isLt) = 0#u8 := by decide
  have hidx : ∀ (i : Usize), i.val < 32 → Array.index_usize zeroKey i = ok 0#u8 := by
    intro i hi
    obtain ⟨v, hv, hveq⟩ := ok_of_spec (Array.index_usize_spec zeroKey i (by simpa using hi))
    rw [hv, hveq]
    exact congrArg ok (hzero_el ⟨i.val, hi⟩)
  have hstep : ∀ (k : Usize), k.val ≤ 7 → ∃ i : Usize, off + k = ok i ∧ i.val = off.val + k.val := by
    intro k hk
    obtain ⟨i, hi, _⟩ := ok_of_spec (UScalar.add_spec (x := off) (y := k) (by
      simp only [UScalar.max, UScalarTy.numBits]; omega))
    exact ⟨i, hi, add_ok off k i hi⟩
  have h1u : (1#usize : Usize).val = 1 := rfl
  have h2u : (2#usize : Usize).val = 2 := rfl
  have h3u : (3#usize : Usize).val = 3 := rfl
  have h4u : (4#usize : Usize).val = 4 := rfl
  have h5u : (5#usize : Usize).val = 5 := rfl
  have h6u : (6#usize : Usize).val = 6 := rfl
  have h7u : (7#usize : Usize).val = 7 := rfl
  unfold fictionet_core.siphash.key_word
  rw [hidx off (by omega), bind_ok]
  obtain ⟨i1, hi1, hi1v⟩ := hstep 1#usize (by decide)
  rw [hi1, bind_ok, hidx i1 (by omega), bind_ok]
  obtain ⟨i3, hi3, hi3v⟩ := hstep 2#usize (by decide)
  rw [hi3, bind_ok, hidx i3 (by omega), bind_ok]
  obtain ⟨i5, hi5, hi5v⟩ := hstep 3#usize (by decide)
  rw [hi5, bind_ok, hidx i5 (by omega), bind_ok]
  obtain ⟨i7, hi7, hi7v⟩ := hstep 4#usize (by decide)
  rw [hi7, bind_ok, hidx i7 (by omega), bind_ok]
  obtain ⟨i9, hi9, hi9v⟩ := hstep 5#usize (by decide)
  rw [hi9, bind_ok, hidx i9 (by omega), bind_ok]
  obtain ⟨i11, hi11, hi11v⟩ := hstep 6#usize (by decide)
  rw [hi11, bind_ok, hidx i11 (by omega), bind_ok]
  obtain ⟨i13, hi13, hi13v⟩ := hstep 7#usize (by decide)
  rw [hi13, bind_ok, hidx i13 (by omega), bind_ok]
  rfl

private theorem key_word_oneKey_zero :
    fictionet_core.siphash.key_word oneKey 0#usize = ok 1#u64 := by
  have hnb : 32 ≤ 2 ^ System.Platform.numBits := by
    rcases System.Platform.numBits_eq with e | e <;> rw [e] <;> norm_num
  have h0u : (0#usize : Usize).val = 0 := rfl
  have h1u : (1#usize : Usize).val = 1 := rfl
  have h2u : (2#usize : Usize).val = 2 := rfl
  have h3u : (3#usize : Usize).val = 3 := rfl
  have h4u : (4#usize : Usize).val = 4 := rfl
  have h5u : (5#usize : Usize).val = 5 := rfl
  have h6u : (6#usize : Usize).val = 6 := rfl
  have h7u : (7#usize : Usize).val = 7 := rfl
  have hone_el : ∀ k : Fin 32, 1 ≤ k.val → oneKey.val[k.val]'(by show k.val < 32; exact k.isLt) = 0#u8 := by decide
  have hidx0 : Array.index_usize oneKey 0#usize = ok 1#u8 := by
    obtain ⟨v, hv, hveq⟩ := ok_of_spec (Array.index_usize_spec oneKey 0#usize (by decide))
    rw [hv, hveq]; rfl
  have hidx_pos : ∀ (i : Usize), 1 ≤ i.val → i.val < 32 → Array.index_usize oneKey i = ok 0#u8 := by
    intro i h1 h2
    obtain ⟨v, hv, hveq⟩ := ok_of_spec (Array.index_usize_spec oneKey i (by simpa using h2))
    rw [hv, hveq]
    exact congrArg ok (hone_el ⟨i.val, h2⟩ h1)
  have hstep : ∀ (k : Usize), 1 ≤ k.val → k.val ≤ 7 → ∃ i : Usize, 0#usize + k = ok i ∧ i.val = k.val := by
    intro k hk1 hk7
    obtain ⟨i, hi, _⟩ := ok_of_spec (UScalar.add_spec (x := 0#usize) (y := k) (by
      simp only [UScalar.max, UScalarTy.numBits]; omega))
    have hiv := add_ok 0#usize k i hi
    exact ⟨i, hi, by simpa using hiv⟩
  unfold fictionet_core.siphash.key_word
  rw [hidx0, bind_ok]
  obtain ⟨i1, hi1, hi1v⟩ := hstep 1#usize (by decide) (by decide)
  rw [hi1, bind_ok, hidx_pos i1 (by omega) (by omega), bind_ok]
  obtain ⟨i3, hi3, hi3v⟩ := hstep 2#usize (by decide) (by decide)
  rw [hi3, bind_ok, hidx_pos i3 (by omega) (by omega), bind_ok]
  obtain ⟨i5, hi5, hi5v⟩ := hstep 3#usize (by decide) (by decide)
  rw [hi5, bind_ok, hidx_pos i5 (by omega) (by omega), bind_ok]
  obtain ⟨i7, hi7, hi7v⟩ := hstep 4#usize (by decide) (by decide)
  rw [hi7, bind_ok, hidx_pos i7 (by omega) (by omega), bind_ok]
  obtain ⟨i9, hi9, hi9v⟩ := hstep 5#usize (by decide) (by decide)
  rw [hi9, bind_ok, hidx_pos i9 (by omega) (by omega), bind_ok]
  obtain ⟨i11, hi11, hi11v⟩ := hstep 6#usize (by decide) (by decide)
  rw [hi11, bind_ok, hidx_pos i11 (by omega) (by omega), bind_ok]
  obtain ⟨i13, hi13, hi13v⟩ := hstep 7#usize (by decide) (by decide)
  rw [hi13, bind_ok, hidx_pos i13 (by omega) (by omega), bind_ok]
  rfl

private theorem key_word_oneKey_pos (off : Usize) (h1 : 1 ≤ off.val) (h2 : off.val + 7 < 32) :
    fictionet_core.siphash.key_word oneKey off = ok 0#u64 := by
  have hnb : 32 ≤ 2 ^ System.Platform.numBits := by
    rcases System.Platform.numBits_eq with e | e <;> rw [e] <;> norm_num
  have h1u : (1#usize : Usize).val = 1 := rfl
  have h2u : (2#usize : Usize).val = 2 := rfl
  have h3u : (3#usize : Usize).val = 3 := rfl
  have h4u : (4#usize : Usize).val = 4 := rfl
  have h5u : (5#usize : Usize).val = 5 := rfl
  have h6u : (6#usize : Usize).val = 6 := rfl
  have h7u : (7#usize : Usize).val = 7 := rfl
  have hone_el : ∀ k : Fin 32, 1 ≤ k.val → oneKey.val[k.val]'(by show k.val < 32; exact k.isLt) = 0#u8 := by decide
  have hidx_pos : ∀ (i : Usize), 1 ≤ i.val → i.val < 32 → Array.index_usize oneKey i = ok 0#u8 := by
    intro i ha hb
    obtain ⟨v, hv, hveq⟩ := ok_of_spec (Array.index_usize_spec oneKey i (by simpa using hb))
    rw [hv, hveq]
    exact congrArg ok (hone_el ⟨i.val, hb⟩ ha)
  have hstep : ∀ (k : Usize), k.val ≤ 7 → ∃ i : Usize, off + k = ok i ∧ i.val = off.val + k.val := by
    intro k hk
    obtain ⟨i, hi, _⟩ := ok_of_spec (UScalar.add_spec (x := off) (y := k) (by
      simp only [UScalar.max, UScalarTy.numBits]; omega))
    exact ⟨i, hi, add_ok off k i hi⟩
  unfold fictionet_core.siphash.key_word
  rw [hidx_pos off (by omega) (by omega), bind_ok]
  obtain ⟨i1, hi1, hi1v⟩ := hstep 1#usize (by decide)
  rw [hi1, bind_ok, hidx_pos i1 (by omega) (by omega), bind_ok]
  obtain ⟨i3, hi3, hi3v⟩ := hstep 2#usize (by decide)
  rw [hi3, bind_ok, hidx_pos i3 (by omega) (by omega), bind_ok]
  obtain ⟨i5, hi5, hi5v⟩ := hstep 3#usize (by decide)
  rw [hi5, bind_ok, hidx_pos i5 (by omega) (by omega), bind_ok]
  obtain ⟨i7, hi7, hi7v⟩ := hstep 4#usize (by decide)
  rw [hi7, bind_ok, hidx_pos i7 (by omega) (by omega), bind_ok]
  obtain ⟨i9, hi9, hi9v⟩ := hstep 5#usize (by decide)
  rw [hi9, bind_ok, hidx_pos i9 (by omega) (by omega), bind_ok]
  obtain ⟨i11, hi11, hi11v⟩ := hstep 6#usize (by decide)
  rw [hi11, bind_ok, hidx_pos i11 (by omega) (by omega), bind_ok]
  obtain ⟨i13, hi13, hi13v⟩ := hstep 7#usize (by decide)
  rw [hi13, bind_ok, hidx_pos i13 (by omega) (by omega), bind_ok]
  rfl

private theorem fold_key_zeroKey : fictionet_core.siphash.fold_key zeroKey = ok (0#u64, 0#u64) := by
  unfold fictionet_core.siphash.fold_key
  rw [key_word_zeroKey_at 0#usize (by decide), bind_ok,
    key_word_zeroKey_at 8#usize (by decide), bind_ok,
    key_word_zeroKey_at 16#usize (by decide), bind_ok,
    key_word_zeroKey_at 24#usize (by decide), bind_ok]
  simp only [lift, bind_ok]
  rfl

private theorem fold_key_oneKey : fictionet_core.siphash.fold_key oneKey = ok (1#u64, 0#u64) := by
  unfold fictionet_core.siphash.fold_key
  rw [key_word_oneKey_zero, bind_ok,
    key_word_oneKey_pos 8#usize (by decide) (by decide), bind_ok,
    key_word_oneKey_pos 16#usize (by decide) (by decide), bind_ok,
    key_word_oneKey_pos 24#usize (by decide) (by decide), bind_ok]
  simp only [lift, bind_ok]
  rfl

private def sipInitPure (k0 k1 : U64) : fictionet_core.siphash.State :=
  { v0 := fictionet_core.siphash.IV0 ^^^ k0
    v1 := fictionet_core.siphash.IV1 ^^^ k1
    v2 := fictionet_core.siphash.IV2 ^^^ k0
    v3 := fictionet_core.siphash.IV3 ^^^ k1 }

private def sipRoundPure (s : fictionet_core.siphash.State) : fictionet_core.siphash.State :=
  let i := core.num.U64.wrapping_add s.v0 s.v1
  let i1 := core.num.U64.rotate_left s.v1 13#u32
  let i2 := i1 ^^^ i
  let i3 := core.num.U64.rotate_left i 32#u32
  let i4 := core.num.U64.wrapping_add s.v2 s.v3
  let i5 := core.num.U64.rotate_left s.v3 16#u32
  let i6 := i5 ^^^ i4
  let i7 := core.num.U64.wrapping_add i3 i6
  let i8 := core.num.U64.rotate_left i6 21#u32
  let i9 := i8 ^^^ i7
  let i10 := core.num.U64.wrapping_add i4 i2
  let i11 := core.num.U64.rotate_left i2 17#u32
  let i12 := i11 ^^^ i10
  let i13 := core.num.U64.rotate_left i10 32#u32
  { v0 := i7, v1 := i12, v2 := i13, v3 := i9 }

private def sipCompressPure (s : fictionet_core.siphash.State) (m : U64) : fictionet_core.siphash.State :=
  let s1 := sipRoundPure { s with v3 := s.v3 ^^^ m }
  let s2 := sipRoundPure s1
  { s2 with v0 := s2.v0 ^^^ m }

private def sipFinalizePure (s : fictionet_core.siphash.State) : U64 :=
  let s1 := sipRoundPure { s with v2 := s.v2 ^^^ 255#u64 }
  let s2 := sipRoundPure s1
  let s3 := sipRoundPure s2
  let s4 := sipRoundPure s3
  ((s4.v0 ^^^ s4.v1) ^^^ s4.v2) ^^^ s4.v3

private def sipHash24_2blocksPure (k0 k1 m0 m1 : U64) : U64 :=
  sipFinalizePure (sipCompressPure (sipCompressPure (sipInitPure k0 k1) m0) m1)

private theorem siphash_init_eq (k0 k1 : U64) :
    fictionet_core.siphash.init k0 k1 = ok (sipInitPure k0 k1) := by
  unfold fictionet_core.siphash.init sipInitPure; simp only [lift, bind_ok]

private theorem siphash_round_eq (s : fictionet_core.siphash.State) :
    fictionet_core.siphash.sip_round s = ok (sipRoundPure s) := by
  unfold fictionet_core.siphash.sip_round sipRoundPure; simp only [lift, bind_ok]

private theorem siphash_compress_eq (s : fictionet_core.siphash.State) (m : U64) :
    fictionet_core.siphash.compress s m = ok (sipCompressPure s m) := by
  unfold fictionet_core.siphash.compress sipCompressPure
  simp only [lift, bind_ok, siphash_round_eq]

private theorem siphash_finalize_eq (s : fictionet_core.siphash.State) :
    fictionet_core.siphash.finalize s = ok (sipFinalizePure s) := by
  unfold fictionet_core.siphash.finalize sipFinalizePure
  simp only [lift, bind_ok, siphash_round_eq]

private theorem siphash24_2blocks_eq (k0 k1 m0 m1 : U64) :
    fictionet_core.siphash.siphash24_2blocks k0 k1 m0 m1 = ok (sipHash24_2blocksPure k0 k1 m0 m1) := by
  unfold fictionet_core.siphash.siphash24_2blocks sipHash24_2blocksPure
  rw [siphash_init_eq, bind_ok, siphash_compress_eq, bind_ok, siphash_compress_eq, bind_ok,
    siphash_finalize_eq]

private theorem isn_hash_v4_zero_eval (key : Std.Array U8 32#usize) (k0 k1 : U64)
    (hfold : fictionet_core.siphash.fold_key key = ok (k0, k1))
    (lp : U16) {lpLo lpHi8 : U8} {lpHi : U16}
    (hlp_lo : UScalar.cast .U8 lp = lpLo) (hlp_hi : lp >>> 8#i32 = ok lpHi)
    (hhi_cast : UScalar.cast .U8 lpHi = lpHi8) :
    let z4 : Std.Array U8 4#usize := Std.Array.make 4#usize [0#u8, 0#u8, 0#u8, 0#u8]
    let a0 : fictionet_core.addresses.Address := .V4 z4
    let m0 := core.num.U64.from_le_bytes
      (Std.Array.make 8#usize [fictionet_core.endpoints.DOMAIN_ISN, 4#u8, 0#u8, 0#u8, 0#u8, 0#u8, lpLo, lpHi8])
    let m1 := core.num.U64.from_le_bytes
      (Std.Array.make 8#usize [4#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 15#u8])
    fictionet_core.endpoints.isn_hash key a0 lp a0 0#u16 =
      ok (UScalar.cast .U32 (sipHash24_2blocksPure k0 k1 m0 m1)) := by
  dsimp only
  unfold fictionet_core.endpoints.isn_hash fictionet_core.endpoints.endpoint_4tuple_hash
  rw [hfold, bind_ok]
  have hz4 : ∀ k : Fin 4, (Std.Array.make 4#usize [0#u8, 0#u8, 0#u8, 0#u8]).val[k.val]'(by show k.val < 4; exact k.isLt) = 0#u8 := by decide
  have hidx4 : ∀ (i : Usize), i.val < 4 →
      Array.index_usize (Std.Array.make 4#usize [0#u8, 0#u8, 0#u8, 0#u8]) i = ok 0#u8 := by
    intro i hi
    obtain ⟨v, hv, hveq⟩ := ok_of_spec
      (Array.index_usize_spec (Std.Array.make 4#usize [0#u8, 0#u8, 0#u8, 0#u8]) i (by simpa using hi))
    rw [hv, hveq]
    exact congrArg ok (hz4 ⟨i.val, hi⟩)
  have hshr0 : (0#u16 >>> 8#i32) = ok 0#u16 := rfl
  simp only [hidx4 0#usize (by decide), hidx4 1#usize (by decide),
    hidx4 2#usize (by decide), hidx4 3#usize (by decide),
    hlp_lo, hlp_hi, hhi_cast, hshr0, lift, bind_ok, siphash24_2blocks_eq]
  rfl

private theorem tcpCoreAddrOf_v4_zero :
    tcpCoreAddrOf (.v4 0#32) = .V4 (Std.Array.make 4#usize [0#u8, 0#u8, 0#u8, 0#u8]) := by
  unfold tcpCoreAddrOf
  dsimp only
  congr 1
  apply Aeneas.Std.Array.ext
  unfold core.num.U32.to_be_bytes
  rw [Std.Array.from_val]
  have hbe : (0#32 : BitVec 32).toBEBytes = [0#8, 0#8, 0#8, 0#8] := by
    have hlen : (0#32 : BitVec 32).toBEBytes.length = 4 := by
      simp [BitVec.toBEBytes, BitVec.toLEBytes]
    apply List.ext_getElem (by simp [hlen])
    intro i hi1 hi2
    have hi4 : i < 4 := by simpa using hi2
    have h4 : ([0#8, 0#8, 0#8, 0#8] : List (BitVec 8))[i] = 0#8 := by
      rcases i with _ | _ | _ | _ | i <;> first | rfl | omega
    rw [h4]
    apply BitVec.eq_of_getElem_eq
    intro k hk
    have hget_be : (0#32 : BitVec 32).toBEBytes[i]'hi1 =
        (0#32 : BitVec 32).toLEBytes[(0#32 : BitVec 32).toLEBytes.length - 1 - i]'(by
          simp [BitVec.toLEBytes]; omega) := by
      simp only [BitVec.toBEBytes, List.getElem_reverse]
    rw [hget_be]
    have hget := BitVec.toLEBytes_getElem!_testBit (0#32 : BitVec 32)
      ((0#32 : BitVec 32).toLEBytes.length - 1 - i) k hk
    rw [List.Inhabited_getElem_eq_getElem!]
    · have h0_zero : ((0#32 : BitVec 32))[8 * ((0#32 : BitVec 32).toLEBytes.length - 1 - i) + k]! = false := by
        rw [BitVec.getElem!_eq_testBit_toNat]
        have hv0 : (0#32 : BitVec 32).toNat = 0 := rfl
        rw [hv0, Nat.zero_testBit]
      have hrhs : (0#8 : BitVec 8)[k] = false := by
        rw [BitVec.getElem_eq_testBit_toNat]
        have hv0 : (0#8 : BitVec 8).toNat = 0 := rfl
        rw [hv0, Nat.zero_testBit]
      rw [hrhs, BitVec.getElem_eq_testBit_toNat]
      simpa [Byte.testBit] using hget.trans h0_zero
    · simp [BitVec.toLEBytes]; omega
  have h0 : (@UScalar.mk UScalarTy.U8 0#8) = 0#u8 := (UScalar.eq_equiv_bv_eq _ _).mpr rfl
  change (0#32 : BitVec 32).toBEBytes.map (@UScalar.mk UScalarTy.U8) = [0#u8, 0#u8, 0#u8, 0#u8]
  rw [hbe]
  simp only [List.map_cons, List.map_nil, h0]

private theorem tcpIsnOffset_eq_of_ok (key : Std.Array U8 32#usize) (lp : UInt16) (v : U32)
    (h : fictionet_core.endpoints.isn_hash key (tcpCoreAddrOf (.v4 0#32)) (UScalar.mk lp.toBitVec)
      (tcpCoreAddrOf (.v4 0#32)) (UScalar.mk (0 : UInt16).toBitVec) = ok v) :
    tcpIsnOffset key (.ipv4 0#32 0#32) lp 0 = v.val := by
  unfold tcpIsnOffset
  dsimp only
  have hex : ∃ u, fictionet_core.endpoints.isn_hash key (tcpCoreAddrOf (.v4 0#32)) (UScalar.mk lp.toBitVec)
      (tcpCoreAddrOf (.v4 0#32)) (UScalar.mk (0 : UInt16).toBitVec) = ok u := ⟨v, h⟩
  rw [dite_eq_left hex]
  have hch := Classical.choose_spec hex
  have heq : Classical.choose hex = v := ok_inj (hch.symm.trans h)
  rw [heq]

private structure SipBVState where
  v0 : BitVec 64
  v1 : BitVec 64
  v2 : BitVec 64
  v3 : BitVec 64

private def sipInitBV (k0 k1 : BitVec 64) : SipBVState :=
  { v0 := (8317987319222330741 : BitVec 64) ^^^ k0
    v1 := (7237128888997146477 : BitVec 64) ^^^ k1
    v2 := (7816392313619706465 : BitVec 64) ^^^ k0
    v3 := (8387220255154660723 : BitVec 64) ^^^ k1 }

private def sipRoundBV (s : SipBVState) : SipBVState :=
  let i := s.v0 + s.v1
  let i1 := s.v1.rotateLeft 13
  let i2 := i1 ^^^ i
  let i3 := i.rotateLeft 32
  let i4 := s.v2 + s.v3
  let i5 := s.v3.rotateLeft 16
  let i6 := i5 ^^^ i4
  let i7 := i3 + i6
  let i8 := i6.rotateLeft 21
  let i9 := i8 ^^^ i7
  let i10 := i4 + i2
  let i11 := i2.rotateLeft 17
  let i12 := i11 ^^^ i10
  let i13 := i10.rotateLeft 32
  { v0 := i7, v1 := i12, v2 := i13, v3 := i9 }

private def sipCompressBV (s : SipBVState) (m : BitVec 64) : SipBVState :=
  let s1 := sipRoundBV { s with v3 := s.v3 ^^^ m }
  let s2 := sipRoundBV s1
  { s2 with v0 := s2.v0 ^^^ m }

private def sipFinalizeBV (s : SipBVState) : BitVec 64 :=
  let s1 := sipRoundBV { s with v2 := s.v2 ^^^ (255 : BitVec 64) }
  let s2 := sipRoundBV s1
  let s3 := sipRoundBV s2
  let s4 := sipRoundBV s3
  ((s4.v0 ^^^ s4.v1) ^^^ s4.v2) ^^^ s4.v3

private def sipHash24_2blocksBV (k0 k1 m0 m1 : BitVec 64) : BitVec 64 :=
  sipFinalizeBV (sipCompressBV (sipCompressBV (sipInitBV k0 k1) m0) m1)

private def stateToBV (s : fictionet_core.siphash.State) : SipBVState :=
  { v0 := s.v0.bv, v1 := s.v1.bv, v2 := s.v2.bv, v3 := s.v3.bv }

private theorem stateToBV_init (k0 k1 : U64) :
    stateToBV (sipInitPure k0 k1) = sipInitBV k0.bv k1.bv := by
  unfold stateToBV sipInitPure sipInitBV
  simp only [fictionet_core.siphash.IV0, fictionet_core.siphash.IV1,
    fictionet_core.siphash.IV2, fictionet_core.siphash.IV3]
  rfl

private theorem stateToBV_round (s : fictionet_core.siphash.State) :
    stateToBV (sipRoundPure s) = sipRoundBV (stateToBV s) := rfl

private theorem stateToBV_compress (s : fictionet_core.siphash.State) (m : U64) :
    stateToBV (sipCompressPure s m) = sipCompressBV (stateToBV s) m.bv := by
  unfold sipCompressPure sipCompressBV
  dsimp only
  have h0 : SipBVState.mk (stateToBV s).v0 (stateToBV s).v1 (stateToBV s).v2 ((stateToBV s).v3 ^^^ m.bv) =
      stateToBV { s with v3 := s.v3 ^^^ m } := rfl
  rw [h0, ← stateToBV_round, ← stateToBV_round]
  rfl

private theorem bv_finalize (s : fictionet_core.siphash.State) :
    (sipFinalizePure s).bv = sipFinalizeBV (stateToBV s) := by
  unfold sipFinalizePure sipFinalizeBV
  dsimp only
  have h0 : SipBVState.mk (stateToBV s).v0 (stateToBV s).v1 ((stateToBV s).v2 ^^^ (255 : BitVec 64)) (stateToBV s).v3 =
      stateToBV { s with v2 := s.v2 ^^^ 255#u64 } := rfl
  rw [h0, ← stateToBV_round, ← stateToBV_round, ← stateToBV_round, ← stateToBV_round]
  rfl

private theorem sipHash24_2blocksPure_bv (k0 k1 m0 m1 : U64) :
    (sipHash24_2blocksPure k0 k1 m0 m1).bv = sipHash24_2blocksBV k0.bv k1.bv m0.bv m1.bv := by
  unfold sipHash24_2blocksPure sipHash24_2blocksBV
  rw [bv_finalize, stateToBV_compress, stateToBV_compress, stateToBV_init]

private theorem u64_from_le_bytes_bv (b0 b1 b2 b3 b4 b5 b6 b7 : U8) (w : BitVec 64)
    (h : ∀ j : Fin 64, ([b0.bv, b1.bv, b2.bv, b3.bv, b4.bv, b5.bv, b6.bv, b7.bv][j.val / 8]'(by simp; omega)).getLsbD (j.val % 8) = w.getLsbD j.val) :
    (core.num.U64.from_le_bytes (Std.Array.make 8#usize [b0, b1, b2, b3, b4, b5, b6, b7])).bv = w := by
  apply BitVec.eq_of_getElem_eq
  intro j hj
  dsimp only [core.num.U64.from_le_bytes]
  rw [BitVec.getElem_cast]
  have hlst : (Std.Array.make 8#usize [b0, b1, b2, b3, b4, b5, b6, b7]).val.map U8.bv =
      [b0.bv, b1.bv, b2.bv, b3.bv, b4.bv, b5.bv, b6.bv, b7.bv] := rfl
  rw [BitVec.fromLEBytes_getElem _ j (by rw [hlst]; simp; omega)]
  simp only [hlst, Byte.testBit]
  have hj8 : j % 8 < 8 := Nat.mod_lt j (by decide)
  rw [← BitVec.getElem_eq_testBit_toNat _ (j % 8) hj8]
  have h' := h ⟨j, hj⟩
  rw [BitVec.getLsbD_eq_getElem hj8, BitVec.getLsbD_eq_getElem hj] at h'
  exact h'

private theorem m0_bv_eq :
    (core.num.U64.from_le_bytes
      (Std.Array.make 8#usize [fictionet_core.endpoints.DOMAIN_ISN, 4#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8])).bv =
    (1025 : BitVec 64) := by
  unfold fictionet_core.endpoints.DOMAIN_ISN
  exact u64_from_le_bytes_bv _ _ _ _ _ _ _ _ _ (by decide)

private theorem m0'_bv_eq :
    (core.num.U64.from_le_bytes
      (Std.Array.make 8#usize [fictionet_core.endpoints.DOMAIN_ISN, 4#u8, 0#u8, 0#u8, 0#u8, 0#u8, 1#u8, 0#u8])).bv =
    (281474976711681 : BitVec 64) := by
  unfold fictionet_core.endpoints.DOMAIN_ISN
  exact u64_from_le_bytes_bv _ _ _ _ _ _ _ _ _ (by decide)

private theorem m1_bv_eq :
    (core.num.U64.from_le_bytes
      (Std.Array.make 8#usize [4#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 15#u8])).bv =
    (1080863910568919044 : BitVec 64) :=
  u64_from_le_bytes_bv _ _ _ _ _ _ _ _ _ (by decide)

private theorem siphash_isn_key_ne :
    (sipHash24_2blocksBV 0 0 1025 1080863910568919044).setWidth 32 ≠
      (sipHash24_2blocksBV 1 0 1025 1080863910568919044).setWidth 32 := by
  decide

private theorem siphash_isn_port_ne :
    (sipHash24_2blocksBV 0 0 1025 1080863910568919044).setWidth 32 ≠
      (sipHash24_2blocksBV 0 0 281474976711681 1080863910568919044).setWidth 32 := by
  decide

/-- **100% unconditional `IsnKeyedOk` for `tcpLocalConfigOf`** (RFC 9293 §3.4.1 / RFC 6528):
the ISN clock `fun t => 250 * t` is key-independent, and SipHash-2-4 ISN offsets depend
nontrivially on both the 32-byte secret key and the connection 4-tuple. -/
theorem isnKeyedOk_tcp (receiveBytes : Usize) :
    IsnKeyedOk (tcpLocalConfigOf receiveBytes) := by
  refine ⟨fun _ _ => rfl, ?_, ?_⟩
  · refine ⟨zeroKey, oneKey, .ipv4 0#32 0#32, 0, 0, ?_⟩
    have h0 := isn_hash_v4_zero_eval zeroKey 0#u64 0#u64 fold_key_zeroKey 0#u16 (lpLo := 0#u8) (lpHi := 0#u16) (lpHi8 := 0#u8) rfl rfl rfl
    have h1 := isn_hash_v4_zero_eval oneKey 1#u64 0#u64 fold_key_oneKey 0#u16 (lpLo := 0#u8) (lpHi := 0#u16) (lpHi8 := 0#u8) rfl rfl rfl
    dsimp only at h0 h1
    rw [← tcpCoreAddrOf_v4_zero] at h0 h1
    have he0 := tcpIsnOffset_eq_of_ok zeroKey 0 _ h0
    have he1 := tcpIsnOffset_eq_of_ok oneKey 0 _ h1
    change tcpIsnOffset zeroKey (.ipv4 0#32 0#32) 0 0 ≠ tcpIsnOffset oneKey (.ipv4 0#32 0#32) 0 0
    rw [he0, he1]
    intro hval
    have hbv : (UScalar.cast .U32 (sipHash24_2blocksPure 0#u64 0#u64 _ _)).bv =
        (UScalar.cast .U32 (sipHash24_2blocksPure 1#u64 0#u64 _ _)).bv :=
      congrArg UScalar.bv (UScalar.eq_of_val_eq hval)
    change (sipHash24_2blocksPure 0#u64 0#u64 _ _).bv.setWidth 32 =
      (sipHash24_2blocksPure 1#u64 0#u64 _ _).bv.setWidth 32 at hbv
    rw [sipHash24_2blocksPure_bv, sipHash24_2blocksPure_bv, m0_bv_eq, m1_bv_eq] at hbv
    exact siphash_isn_key_ne hbv
  · refine ⟨zeroKey, .ipv4 0#32 0#32, .ipv4 0#32 0#32, 0, 0, 1, 0, by decide, ?_⟩
    have h0 := isn_hash_v4_zero_eval zeroKey 0#u64 0#u64 fold_key_zeroKey 0#u16 (lpLo := 0#u8) (lpHi := 0#u16) (lpHi8 := 0#u8) rfl rfl rfl
    have h1 := isn_hash_v4_zero_eval zeroKey 0#u64 0#u64 fold_key_zeroKey 1#u16 (lpLo := 1#u8) (lpHi := 0#u16) (lpHi8 := 0#u8) rfl rfl rfl
    dsimp only at h0 h1
    rw [← tcpCoreAddrOf_v4_zero] at h0 h1
    have he0 := tcpIsnOffset_eq_of_ok zeroKey 0 _ h0
    have he1 := tcpIsnOffset_eq_of_ok zeroKey 1 _ h1
    change tcpIsnOffset zeroKey (.ipv4 0#32 0#32) 0 0 ≠ tcpIsnOffset zeroKey (.ipv4 0#32 0#32) 1 0
    rw [he0, he1]
    intro hval
    have hbv : (UScalar.cast .U32 (sipHash24_2blocksPure 0#u64 0#u64 _ _)).bv =
        (UScalar.cast .U32 (sipHash24_2blocksPure 0#u64 0#u64 _ _)).bv :=
      congrArg UScalar.bv (UScalar.eq_of_val_eq hval)
    change (sipHash24_2blocksPure 0#u64 0#u64 _ _).bv.setWidth 32 =
      (sipHash24_2blocksPure 0#u64 0#u64 _ _).bv.setWidth 32 at hbv
    rw [sipHash24_2blocksPure_bv, sipHash24_2blocksPure_bv, m0_bv_eq, m0'_bv_eq, m1_bv_eq] at hbv
    exact siphash_isn_port_ne hbv

/-- **100% unconditional TIME-WAIT non-expiry bound** (`ValidTraceUntimed` TIME-WAIT clause):
whenever a TIME-WAIT row's 2-MSL timer is strictly ahead of `s'.clock`, `s'.clock < twAnchor + 2 * mslMs`. -/
theorem not_timeWait_expired_after_emit {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {at_ : Usize} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (hNB : NotBeforeInv mem laws s' cs l)
    (hact : ActiveRowInc mem laws s' cs l at_ row inc)
    (hft : HasFourTuple row.state)
    (hrm0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    (htw_live : s'.clock.val < row.timers.time_wait.val) :
    timeWait inc.agreed inc.proto = true →
      s'.clock.val < twAnchor inc.agreed inc.proto + 2 * mslMs := by
  intro htw
  have hst : row.state = .TimeWait := by
    have hs := (hrm0.state_sync hft).1
    rw [htw] at hs
    cases h : row.state <;> simp [h] at hs
    rfl
  have hex := (hNB.time_wait_exact at_ row inc hact hst).1
  rw [hex] at htw_live
  exact lt_of_lt_of_le htw_live (Nat.min_le_left _ _)

/-- **Direct `ReopenIsnOk` discharge** from the TIME-WAIT reopen ISS condition proved by
`TcpLayerTopTimersEmitRow.seat_syn_iss_spec` / `TcpLayerTier1.plan_row_reopen_isn_rfc`. -/
theorem reopenIsnOk_of_reopen_seat {a : Agreed} {old : List Event} {prevMax iss : U64}
    (hpos : 1 ≤ prevMax.val)
    (hnxt : (sndState a old).nxt = UInt32.ofNat prevMax.val)
    (hlt : lt32 (UInt32.ofNat ((prevMax.val - 1) % 4294967296)) (UInt32.ofNat iss.val) = true) :
    ReopenIsnOk a old (UInt32.ofNat iss.val) := by
  unfold ReopenIsnOk
  rw [hnxt]
  have hsub : UInt32.ofNat prevMax.val - 1 = UInt32.ofNat ((prevMax.val - 1) % 4294967296) := by
    apply UInt32.toNat_inj.mp
    rw [UInt32.toNat_sub, UInt32.toNat_ofNat', UInt32.toNat_ofNat']
    have h1 : (1 : UInt32).toNat = 1 := rfl
    rw [h1, Nat.mod_mod]
    omega
  rw [hsub]
  exact hlt

/-- **100% unconditional `TsClockOk` discharge** from the per-millisecond `bytesSent` bound in
`RowMatchesInc.ts_sync`. -/
theorem tsClockOk_of_ts_sync (rb : Usize) (key : Std.Array U8 32#usize) (p : List Event)
    (hstep : ∀ t, bytesSent p t - (if t = 0 then 0 else bytesSent p (t - 1)) < 2 ^ 31) :
    TsClockOk (tcpLocalConfigOf rb key).clock 0 (bytesSent p) mslMs :=
  TcpLayerTopTimersSendRfc.tsClockOk_of_bytesSent_step p hstep

/-- **`AgreedOk` preservation on any non-SYN send**: none of `peerSyn`, `peerSyns`, `ourSyns`,
`handshakeSeen`, `crossingSyns`, `windowScaleSeen`, or `crossingOptionsSettled` change. -/
theorem agreedOk_after_emit_nonSyn {v : IpVersion} {r : Nat} {p : List Event} {a : Agreed} {tx : Tx}
    (hag : AgreedOk v r p a) (hns : tx.seg.isSyn = false) :
    AgreedOk v r (p ++ [.sent tx]) a := by
  have hps : peerSyn (p ++ [.sent tx]) = peerSyn p := TcpLayerTopTimersSendRfc.peerSyn_snoc_sent p tx
  have hpss : peerSyns (p ++ [.sent tx]) = peerSyns p := TcpLayerTopTimersSendRfc.peerSyns_snoc_sent p tx
  have hos : ourSyns (p ++ [.sent tx]) = ourSyns p := by
    rw [TcpLayerTopTimersSendRfc.ourSyns_snoc_sent, hns]; simp
  have hhs : handshakeSeen (p ++ [.sent tx]) = handshakeSeen p := by
    unfold handshakeSeen; rw [hps, hos]
  have hcs : crossingSyns (p ++ [.sent tx]) = crossingSyns p := by
    unfold crossingSyns
    rw [TcpLayerTopTimersSendRfc.rxs_snoc_sent, hos]
  have hws : windowScaleSeen (p ++ [.sent tx]) = windowScaleSeen p := by
    unfold windowScaleSeen; rw [hpss, hos]
  have hca : crossingAckSeen (p ++ [.sent tx]) = crossingAckSeen p := by
    have hnis : tx.seg.isInitialSyn = false := by
      unfold Segment.isInitialSyn; unfold Segment.isSyn at hns; rw [hns]; rfl
    exact TcpProtoSpec.Progress.crossingAckSeen_snoc_sent p tx hnis
  have hcos : crossingOptionsSettled (p ++ [.sent tx]) = crossingOptionsSettled p := by
    unfold crossingOptionsSettled; rw [hca, hos, hpss]
  unfold AgreedOk at hag ⊢
  rw [hps, hhs, hpss, hos, hcs, hws, hcos]
  exact hag

/-- **`AgreedOk` preservation on `SYN-SENT`** (`peerSyn = none` → `handshakeSeen = false`). -/
theorem agreedOk_after_emit_synSent {v : IpVersion} {r : Nat} {p : List Event} {a : Agreed} {tx : Tx}
    (hps_none : peerSyn p = none) :
    AgreedOk v r (p ++ [.sent tx]) a := by
  have hps : peerSyn (p ++ [.sent tx]) = none := by
    rw [TcpLayerTopTimersSendRfc.peerSyn_snoc_sent, hps_none]
  unfold AgreedOk
  refine ⟨(fun ps h => by rw [hps] at h; cases h), (fun hhs => ?_)⟩
  unfold handshakeSeen at hhs
  rw [hps] at hhs
  cases hhs

/-- **`AgreedOk` preservation on a non-crossing `SYN-ACK`** (`crossingSyns = false`, `tx.seg.isSynAck = true`). -/
theorem agreedOk_after_emit_synAck_nonCrossing {v : IpVersion} {r : Nat} {p : List Event} {a : Agreed} {tx : Tx}
    (hag : AgreedOk v r p a)
    (hsa : tx.seg.isSynAck = true)
    (hnc : crossingSyns p = false)
    (hws_match : (a.rcvShift = 0 ∧ a.sndShift = 0 ∧ tx.seg.wsValues.isEmpty = true) ∨
      (a.rcvShift = r ∧ (∃ ps ∈ peerSyns p, ∃ sc ∈ ps.wsValues, a.sndShift = effectiveShift sc) ∧
        (!tx.seg.wsValues.isEmpty) = true))
    (hts_match : (a.tsOk = false ∧ tx.seg.tsValues.isEmpty = true) ∨
      (a.tsOk = true ∧ (peerSyns p).any (fun o => !o.tsValues.isEmpty) = true ∧
        (!tx.seg.tsValues.isEmpty) = true)) :
    AgreedOk v r (p ++ [.sent tx]) a := by
  have hsyn : tx.seg.isSyn = true := by
    unfold Segment.isSynAck at hsa; exact (Bool.and_eq_true _ _ |>.mp hsa).1
  have hack : tx.seg.header.flags.ack = true := by
    unfold Segment.isSynAck at hsa; exact (Bool.and_eq_true _ _ |>.mp hsa).2
  have hps : peerSyn (p ++ [.sent tx]) = peerSyn p := TcpLayerTopTimersSendRfc.peerSyn_snoc_sent p tx
  have hpss : peerSyns (p ++ [.sent tx]) = peerSyns p := TcpLayerTopTimersSendRfc.peerSyns_snoc_sent p tx
  have hos : ourSyns (p ++ [.sent tx]) = ourSyns p ++ [tx.seg] := by
    rw [TcpLayerTopTimersSendRfc.ourSyns_snoc_sent, hsyn]; simp
  have hcs : crossingSyns (p ++ [.sent tx]) = false := by
    unfold crossingSyns at hnc ⊢
    rw [TcpLayerTopTimersSendRfc.rxs_snoc_sent, hos, List.any_append]
    simp only [List.any_cons, List.any_nil, Bool.or_false, Segment.isInitialSyn, hack, Bool.not_true,
      Bool.and_false, Bool.or_false]
    exact hnc
  unfold AgreedOk at hag ⊢
  rw [hps, hpss, hos, hcs]
  refine ⟨hag.1, fun _ => ?_⟩
  simp only [Bool.false_eq_true, ↓reduceIte]
  constructor
  · rcases hws_match with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · left; refine ⟨⟨h1, h2⟩, Or.inr ?_⟩; simp [h3]
    · right; refine ⟨h1, h2, ?_⟩; simp [h3]
  · rcases hts_match with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
    · left; refine ⟨h1, Or.inr ?_⟩; simp [h2]
    · right; refine ⟨h1, h2, by simp [h3]⟩

end ValidTraceAndReopen

/-! ## Section 2: Core Active `RowMatchesInc` Fields -/

section CoreActiveFields

private theorem le32_of_nat_le {a b : Nat} (hle : a ≤ b) (hdiff : b - a < 2147483648) :
    le32 (UInt32.ofNat a) (UInt32.ofNat b) = true := by
  rw [← TcpProtoSpec.SerialEquivalence.le32_eq]
  unfold TcpProtoSpec.Before.le32 TcpProtoSpec.Before.lt32
  have hsub : (UInt32.ofNat b - UInt32.ofNat a).toNat = b - a := by
    rw [UInt32.toNat_sub, UInt32.toNat_ofNat', UInt32.toNat_ofNat']
    omega
  rw [hsub]
  by_cases he : UInt32.ofNat a = UInt32.ofNat b
  · rw [he]; exact Bool.or_eq_true_iff.mpr (Or.inl (beq_self_eq_true _))
  · have hbeq : (UInt32.ofNat a == UInt32.ofNat b) = false := beq_false_of_ne he
    rw [hbeq]
    simp only [Bool.false_or, Bool.and_eq_true, decide_eq_true_eq]
    have hne : a ≠ b := fun h => he (congrArg UInt32.ofNat h)
    omega

private theorem lt32_of_nat_lt {a b : Nat} (hlt : a < b) (hdiff : b - a < 2147483648) :
    lt32 (UInt32.ofNat a) (UInt32.ofNat b) = true := by
  rw [← TcpProtoSpec.SerialEquivalence.lt32_eq]
  unfold TcpProtoSpec.Before.lt32
  have hsub : (UInt32.ofNat b - UInt32.ofNat a).toNat = b - a := by
    rw [UInt32.toNat_sub, UInt32.toNat_ofNat', UInt32.toNat_ofNat']
    omega
  rw [hsub]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  omega

private theorem lt32_false_of_nat_le {a b : Nat} (hle : a ≤ b) (hdiff : b - a < 2147483648) :
    lt32 (UInt32.ofNat b) (UInt32.ofNat a) = false := by
  rw [← TcpProtoSpec.SerialEquivalence.lt32_eq]
  unfold TcpProtoSpec.Before.lt32
  have hsub : (UInt32.ofNat a - UInt32.ofNat b).toNat =
      if a = b then 0 else 4294967296 - (b - a) := by
    rw [UInt32.toNat_sub, UInt32.toNat_ofNat', UInt32.toNat_ofNat']
    split_ifs <;> omega
  rw [hsub]
  by_cases hab : a = b
  · simp [hab]
  · simp only [hab, ↓reduceIte, Bool.and_eq_false_iff, decide_eq_false_iff_not]
    right; omega

/-- `activeClose` across `.sent tx` (non-RST): unchanged when an earlier `.closeRequested`/FIN
exists, and equals `(peerFinSeq a p).isNone` when `tx` is the first close/FIN event. -/
theorem activeClose_snoc_sent (a : Agreed) (p : List Event) (tx : Tx)
    (hno_rst : tx.seg.header.flags.rst = false) :
    activeClose a (p ++ [.sent tx]) =
      if (withPrefix p).any (fun pe =>
          match pe.2 with
          | .closeRequested _ => true
          | .sent t => t.seg.header.flags.fin && !t.seg.header.flags.rst
          | _ => false)
      then activeClose a p
      else if tx.seg.header.flags.fin then (peerFinSeq a p).isNone
      else false := by
  let pred : List Event × Event → Bool := fun pe =>
    match pe.2 with
    | .closeRequested _ => true
    | .sent t => t.seg.header.flags.fin && !t.seg.header.flags.rst
    | _ => false
  unfold activeClose
  change (match (withPrefix (p ++ [.sent tx])).find? pred with
      | some pe => (peerFinSeq a pe.1).isNone
      | none => false) =
    if (withPrefix p).any pred then
      (match (withPrefix p).find? pred with | some pe => (peerFinSeq a pe.1).isNone | none => false)
    else if tx.seg.header.flags.fin then (peerFinSeq a p).isNone else false
  rw [TcpLayerTopHandshakeReclaim.withPrefix_snoc, List.find?_append]
  cases hf : (withPrefix p).find? pred with
  | some pe =>
    have hany : (withPrefix p).any pred = true :=
      List.any_eq_true.mpr ⟨pe, List.mem_of_find?_eq_some hf, List.find?_some hf⟩
    simp only [hany, ↓reduceIte, Option.some_or]
  | none =>
    have hany : (withPrefix p).any pred = false := by
      rw [List.any_eq_false]
      intro x hx
      have := List.find?_eq_none.mp hf x hx
      simpa using this
    simp only [hany, Bool.false_eq_true, ↓reduceIte, Option.none_or, List.find?_cons]
    have hpred_tx : pred (p, .sent tx) = tx.seg.header.flags.fin := by
      dsimp only [pred]; rw [hno_rst]; simp
    rw [hpred_tx]
    cases tx.seg.header.flags.fin <;> simp

private theorem sndState_una_snoc_sent_of_not_first_syn (a : Agreed) (p : List Event) (tx : Tx)
    (hnot_first : (sndState a p).iss.isSome = true ∨ tx.seg.isSyn = false) :
    (sndState a (p ++ [.sent tx])).una = (sndState a p).una := by
  rw [TcpLayerTopTimersSendRfc.sndState_snoc_sent]
  unfold sndStep; dsimp only
  split
  · rfl
  · cases hi : (sndState a p).iss with
    | some _ => rfl
    | none =>
      rcases hnot_first with hs | hns
      · rw [hi] at hs; cases hs
      · simp [hns]

/-- `ourFinAcked` across a non-RST `.sent tx` is unchanged whenever `tx` does not carry SYN
when `ourFinSeq` is already set and any newly sent FIN has `una ≤ finSeq`. -/
theorem ourFinAcked_snoc_sent {a : Agreed} {p : List Event} {tx : Tx}
    (hno_rst : tx.seg.header.flags.rst = false)
    (hfin_una : ourFinSeq p = none → tx.seg.header.flags.fin = true →
      lt32 (finSeqOf tx.seg) (sndState a (p ++ [.sent tx])).una = false)
    (hnot_first : (ourFinSeq p).isSome = true → (sndState a p).iss.isSome = true ∨ tx.seg.isSyn = false) :
    ourFinAcked a (p ++ [.sent tx]) = ourFinAcked a p := by
  unfold ourFinAcked
  rw [TcpLayerTopTimersSendRfc.ourFinSeq_snoc_sent]
  cases hof : ourFinSeq p with
  | some fs =>
    simp only [Option.some_or]
    rw [sndState_una_snoc_sent_of_not_first_syn a p tx (hnot_first (by simp [hof]))]
  | none =>
    simp only [Option.none_or, hno_rst, Bool.not_false, Bool.and_true]
    cases hfin : tx.seg.header.flags.fin with
    | false => simp
    | true => simp [hfin_una hof hfin]

private theorem closeRequested_in_proto_of_closeCall {M : Type} (tr : List (Entry M)) :
    tr.any Entry.closeCall = true →
    (withPrefix (proj tr)).any (fun pe =>
      match pe.2 with | .closeRequested _ => true | _ => false) = true := by
  intro h
  let q : Event → Bool := fun e => match e with | .closeRequested _ => true | _ => false
  have hmem : ∀ (p : List Event), (withPrefix p).any (fun pe => q pe.2) = p.any q := by
    intro p
    induction p using List.reverseRecOn with
    | nil => rfl
    | append_singleton init e ih =>
      rw [TcpLayerTopHandshakeReclaim.withPrefix_snoc, List.any_append, List.any_append, ih]
      simp
  change (withPrefix (proj tr)).any (fun pe => q pe.2) = true
  rw [hmem]
  unfold proj
  simp only [List.any_eq_true, List.mem_filterMap] at h ⊢
  obtain ⟨e, he, hcc⟩ := h
  cases e with
  | user t c =>
    cases c <;> simp [Entry.closeCall] at hcc
    exact ⟨.closeRequested t, ⟨.user t .close, he, rfl⟩, rfl⟩
  | _ => simp [Entry.closeCall] at hcc

/-- **Unconditional `RowMatchesInc.state_sync` discharge** across `Layer.emit`
(handling all 9 live states including `SynReceived → FinWait1`, `Established → FinWait1`,
and `CloseWait → LastAck`). -/
theorem state_sync_after_emit {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row row' : conn.Conn Bf Rn}
    {inc : Inc Msg} {pl : output.Plan} {tx : Tx} {more : SendMore}
    (hft : HasFourTuple row.state)
    (hrm0 : RowMatchesInc lwB lwE l nm row inc)
    (hno_rst : tx.seg.header.flags.rst = false)
    (hrcv_eq : receiveState inc.agreed (inc.proto ++ [.sent tx]) = receiveState inc.agreed inc.proto)
    (hseq : tx.seg.header.seq = UInt32.ofNat pl.seq.val)
    (hdlen : tx.seg.data.length = pl.text.val)
    (hfin_step : row'.incarnation.state =
      (if tx.seg.header.flags.fin then
        match row.incarnation.state with
        | .SynReceived | .Established => .FinWait1
        | .CloseWait => .LastAck
        | s => s
      else row.incarnation.state))
    (hfin_no_syn : tx.seg.header.flags.fin = true → tx.seg.header.flags.syn = false)
    (hfin_has_iss : tx.seg.header.flags.fin = true → row.send.iss.val < row.send.max.val)
    (hfin_seq_ge : tx.seg.header.flags.fin = true → row.send.una.val ≤ pl.seq.val)
    (hfin_span_lt : tx.seg.header.flags.fin = true → pl.seq.val + pl.text.val - row.send.una.val < 2147483648)
    (hsyn_fin_iss : tx.seg.isSyn = true → (ourFinSeq inc.proto).isSome = true →
      (sndState inc.agreed inc.proto).iss.isSome = true)
    (hfin_not_tw : tx.seg.header.flags.fin = true → row.state ≠ .TimeWait ∧ row.state ≠ .FinWait2)
    (hfin_not_synSent : tx.seg.header.flags.fin = true → row.state ≠ .SynSent)
    (hfin_called : tx.seg.header.flags.fin = true → row.send.fin ≠ conn.Fin.None)
    (hpeer_fin : tx.seg.header.flags.fin = true →
      ((row.state = .SynReceived ∨ row.state = .Established ∨ row.state = .FinWait1) →
        row.recv.fin = false) ∧
      (row.state = .CloseWait → row.recv.fin = true)) :
    let inc2 := Inc.appendOwn inc [.entry (.sent tx more)]
    HasFourTuple row'.state →
      timeWait inc2.agreed inc2.proto = (match row'.state with | .TimeWait => true | _ => false) ∧
      closing inc2.agreed inc2.proto = (match row'.state with | .Closing => true | _ => false) ∧
      lastAck inc2.agreed inc2.proto = (match row'.state with | .LastAck => true | _ => false) ∧
      ourFinAcked inc2.agreed inc2.proto =
        (match row'.state with | .FinWait2 | .TimeWait => true | _ => false) := by
  intro inc2 _
  have hproto2 : inc2.proto = inc.proto ++ [.sent tx] := by rw [appendOwn_proto]; rfl
  have hag2 : inc2.agreed = inc.agreed := rfl
  rw [hproto2, hag2]
  have hst0 := hrm0.state_sync hft
  have hpfin_eq : peerFinSeq inc.agreed (inc.proto ++ [.sent tx]) = peerFinSeq inc.agreed inc.proto := by
    unfold peerFinSeq; rw [hrcv_eq]
  have hofa_eq : ourFinAcked inc.agreed (inc.proto ++ [.sent tx]) = ourFinAcked inc.agreed inc.proto := by
    apply ourFinAcked_snoc_sent hno_rst
    · intro _ hfin
      have hns := hfin_no_syn hfin
      have his := hfin_has_iss hfin
      have hsnd0 := hrm0.snd_sync hft his
      have huna' : (sndState inc.agreed (inc.proto ++ [.sent tx])).una = UInt32.ofNat row.send.una.val := by
        rw [sndState_una_snoc_sent_of_not_first_syn _ _ _ (Or.inl (by rw [hsnd0.1]; rfl)), hsnd0.2.1]
      rw [huna']
      have hfseq : finSeqOf tx.seg = UInt32.ofNat (pl.seq.val + pl.text.val) := by
        unfold finSeqOf Segment.segLen
        rw [hseq, hdlen, hns, hfin]
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Nat.add_sub_cancel]
        apply UInt32.toNat_inj.mp
        rw [UInt32.toNat_add, UInt32.toNat_ofNat', UInt32.toNat_ofNat', UInt32.toNat_ofNat']
        exact (Nat.add_mod _ _ _).symm
      rw [hfseq]
      exact lt32_false_of_nat_le (by have := hfin_seq_ge hfin; omega) (hfin_span_lt hfin)
    · intro hof
      by_cases hs : tx.seg.isSyn = true
      · exact Or.inl (hsyn_fin_iss hs hof)
      · exact Or.inr (Bool.eq_false_iff.mpr hs)
  -- When `tx.seg.header.flags.fin = false`, `activeClose` and `ourFinSeq` and `row'.state` are all unchanged!
  by_cases hfin : tx.seg.header.flags.fin = true
  · have hcc_any : (entries inc.log).any Entry.closeCall = true :=
      (hrm0.fin_called_iff hft).mp (hfin_called hfin)
    have hcr_any : (withPrefix inc.proto).any (fun pe =>
        match pe.2 with
        | .closeRequested _ => true
        | .sent t => t.seg.header.flags.fin && !t.seg.header.flags.rst
        | _ => false) = true := by
      have h1 := closeRequested_in_proto_of_closeCall (entries inc.log) hcc_any
      rw [show proj (entries inc.log) = inc.proto from rfl] at h1
      obtain ⟨pe, hpe, hq⟩ := List.any_eq_true.mp h1
      refine List.any_eq_true.mpr ⟨pe, hpe, ?_⟩
      cases he : pe.2 <;> simp [he] at hq ⊢
    have hac_eq : activeClose inc.agreed (inc.proto ++ [.sent tx]) = activeClose inc.agreed inc.proto := by
      rw [activeClose_snoc_sent _ _ _ hno_rst, hcr_any]; rfl
    have hof_some : (ourFinSeq (inc.proto ++ [.sent tx])).isSome = true := by
      rw [TcpLayerTopTimersSendRfc.ourFinSeq_snoc_sent, hfin, hno_rst]
      cases ourFinSeq inc.proto <;> simp
    have hst' : row'.state = match row.state with
        | .SynReceived | .Established => .FinWait1
        | .CloseWait => .LastAck
        | s => s := by
      show row'.incarnation.state = _; rw [hfin_step, hfin]; rfl
    have hnss : row.state ≠ .SynSent := hfin_not_synSent hfin
    obtain ⟨_, _, _, _, _, hpfin_r, _, _, _⟩ := hrm0.rcv_sync hft hnss
    have hpfin_st := hpeer_fin hfin
    rw [hst']
    cases hrs : row.state with
    | Closed | Listen => rw [hrs] at hft; cases hft
    | SynSent => exact absurd hrs hnss
    | FinWait2 => exact absurd hrs (hfin_not_tw hfin).2
    | TimeWait => exact absurd hrs (hfin_not_tw hfin).1
    | SynReceived | Established =>
      rw [hrs] at hst0
      have hpn : (peerFinSeq inc.agreed inc.proto).isSome = false :=
        hpfin_r.trans (hpfin_st.1 (by rw [hrs]; simp))
      refine ⟨?_, ?_, ?_, ?_⟩
      · unfold timeWait; rw [hpfin_eq, hpn]; simp
      · unfold closing; rw [hpfin_eq, hpn]; simp
      · unfold lastAck; rw [hpfin_eq, hpn]; simp
      · rw [hofa_eq]; exact hst0.2.2.2
    | CloseWait =>
      rw [hrs] at hst0
      have hps : (peerFinSeq inc.agreed inc.proto).isSome = true := hpfin_r.trans (hpfin_st.2 hrs)
      have hofa_f : ourFinAcked inc.agreed inc.proto = false := hst0.2.2.2
      have hcl_f : closing inc.agreed inc.proto = false := hst0.2.1
      have hac_f : activeClose inc.agreed inc.proto = false := by
        unfold closing at hcl_f; rw [hps, hofa_f] at hcl_f; simpa using hcl_f
      refine ⟨?_, ?_, ?_, ?_⟩
      · unfold timeWait; rw [hac_eq, hac_f]; simp
      · unfold closing; rw [hac_eq, hac_f]; simp
      · unfold lastAck; rw [hac_eq, hac_f, hof_some, hpfin_eq, hps]; rfl
      · rw [hofa_eq, hofa_f]
    | FinWait1 =>
      rw [hrs] at hst0
      have hpn : (peerFinSeq inc.agreed inc.proto).isSome = false :=
        hpfin_r.trans (hpfin_st.1 (by rw [hrs]; simp))
      refine ⟨?_, ?_, ?_, ?_⟩
      · unfold timeWait; rw [hpfin_eq, hpn]; simp
      · unfold closing; rw [hpfin_eq, hpn]; simp
      · unfold lastAck; rw [hpfin_eq, hpn]; simp
      · rw [hofa_eq]; exact hst0.2.2.2
    | Closing =>
      rw [hrs] at hst0
      have hcl : closing inc.agreed inc.proto = true := hst0.2.1
      have hac : activeClose inc.agreed inc.proto = true := by
        unfold closing at hcl; simp only [Bool.and_eq_true] at hcl; exact hcl.1.1
      refine ⟨?_, ?_, ?_, ?_⟩
      · unfold timeWait; rw [hac_eq, hofa_eq, hpfin_eq]; exact hst0.1
      · unfold closing; rw [hac_eq, hofa_eq, hpfin_eq]; exact hst0.2.1
      · unfold lastAck; rw [hac_eq, hac]; simp
      · rw [hofa_eq]; exact hst0.2.2.2
    | LastAck =>
      rw [hrs] at hst0
      have hla : lastAck inc.agreed inc.proto = true := hst0.2.2.1
      have hla' := hla
      unfold lastAck at hla'
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hla'
      have hps : (peerFinSeq inc.agreed inc.proto).isSome = true := hla'.2
      have hac_f : activeClose inc.agreed inc.proto = false := hla'.1.1
      refine ⟨?_, ?_, ?_, ?_⟩
      · unfold timeWait; rw [hac_eq, hac_f]; simp
      · unfold closing; rw [hac_eq, hac_f]; simp
      · unfold lastAck; rw [hac_eq, hac_f, hof_some, hpfin_eq, hps]; rfl
      · rw [hofa_eq]; exact hst0.2.2.2
  · have hff : tx.seg.header.flags.fin = false := Bool.eq_false_iff.mpr hfin
    have hst' : row'.state = row.state := by
      show row'.incarnation.state = row.incarnation.state; rw [hfin_step, hff]; rfl
    have hac_eq : activeClose inc.agreed (inc.proto ++ [.sent tx]) = activeClose inc.agreed inc.proto := by
      let pred : List Event × Event → Bool := fun pe =>
        match pe.2 with
        | .closeRequested _ => true
        | .sent t => t.seg.header.flags.fin && !t.seg.header.flags.rst
        | _ => false
      rw [activeClose_snoc_sent _ _ _ hno_rst, hff]
      change (if (withPrefix inc.proto).any pred then activeClose inc.agreed inc.proto else if false = true then _ else false) = _
      cases hany : (withPrefix inc.proto).any pred with
      | true => rfl
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        unfold activeClose
        change false = match (withPrefix inc.proto).find? pred with | some pe => (peerFinSeq inc.agreed pe.1).isNone | none => false
        cases hf : (withPrefix inc.proto).find? pred with
        | none => rfl
        | some pe =>
          exfalso
          have h1 : (withPrefix inc.proto).any pred = true :=
            List.any_eq_true.mpr ⟨pe, List.mem_of_find?_eq_some hf, List.find?_some hf⟩
          rw [h1] at hany; cases hany
    have hof_eq : ourFinSeq (inc.proto ++ [.sent tx]) = ourFinSeq inc.proto := by
      rw [TcpLayerTopTimersSendRfc.ourFinSeq_snoc_sent, hff]; simp
    rw [hst']
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold timeWait; rw [hac_eq, hofa_eq, hpfin_eq]; exact hst0.1
    · unfold closing; rw [hac_eq, hofa_eq, hpfin_eq]; exact hst0.2.1
    · unfold lastAck; rw [hac_eq, hof_eq, hpfin_eq]; exact hst0.2.2.1
    · rw [hofa_eq]; exact hst0.2.2.2

/-- **Unconditional `RowMatchesInc.phase_eq` discharge** across `Layer.emit`. -/
theorem phase_eq_after_emit {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row row' : conn.Conn Bf Rn}
    {inc : Inc Msg} {tx : Tx} {more : SendMore}
    (hft : HasFourTuple row.state)
    (hrm0 : RowMatchesInc lwB lwE l nm row inc)
    (hno_rst : tx.seg.header.flags.rst = false)
    (hfin_step : row'.incarnation.state =
      (if tx.seg.header.flags.fin then
        match row.incarnation.state with
        | .SynReceived | .Established => .FinWait1
        | .CloseWait => .LastAck
        | s => s
      else row.incarnation.state))
    (hfin_not_synSent : tx.seg.header.flags.fin = true → row.state ≠ .SynSent)
    (hiss_max : row.send.iss.val ≤ row.send.max.val)
    (hss_syn : row.state = .SynSent → row.send.max.val = row.send.iss.val → tx.seg.isSyn = true)
    (hss_max_gt : row.state = .SynSent → row'.send.iss.val < row'.send.max.val)
    (hsyn_sent_emitted : row.state = .SynSent → row.send.iss.val < row.send.max.val →
      (ourSyns inc.proto).isEmpty = false) :
    let inc2 := Inc.appendOwn inc [.entry (.sent tx more)]
    phase inc2.agreed inc2.proto = rowPhase row' := by
  intro inc2
  have hproto2 : inc2.proto = inc.proto ++ [.sent tx] := by rw [appendOwn_proto]; rfl
  have hag2 : inc2.agreed = inc.agreed := rfl
  rw [hproto2, hag2]
  have hph0 := hrm0.phase_eq
  have hest : established inc.agreed (inc.proto ++ [.sent tx]) = established inc.agreed inc.proto :=
    TcpLayerTopTimersSendRfc.established_snoc_sent inc.agreed inc.proto tx
  have hps : peerSyn (inc.proto ++ [.sent tx]) = peerSyn inc.proto :=
    TcpLayerTopTimersSendRfc.peerSyn_snoc_sent inc.proto tx
  have hof : ourFinSeq (inc.proto ++ [.sent tx]) =
      (ourFinSeq inc.proto).or (if tx.seg.header.flags.fin && !tx.seg.header.flags.rst then some (finSeqOf tx.seg) else none) :=
    TcpLayerTopTimersSendRfc.ourFinSeq_snoc_sent inc.proto tx
  have hos : ourSyns (inc.proto ++ [.sent tx]) = ourSyns inc.proto ++ if tx.seg.isSyn then [tx.seg] else [] :=
    TcpLayerTopTimersSendRfc.ourSyns_snoc_sent inc.proto tx
  unfold phase at hph0 ⊢
  rw [hest, hps, hof, hos, hno_rst, Bool.not_false, Bool.and_true]
  cases hrs : row.state with
  | Closed | Listen => rw [hrs] at hft; cases hft
  | SynSent =>
    have hff : tx.seg.header.flags.fin = false :=
      Bool.eq_false_iff.mpr (fun hf => hfin_not_synSent hf hrs)
    have hst' : row'.state = .SynSent := by
      show row'.incarnation.state = .SynSent; rw [hfin_step, hff]; exact hrs
    unfold rowPhase at hph0 ⊢; rw [hrs] at hph0; rw [hst']
    dsimp only at hph0 ⊢
    rw [ite_eq_left (hss_max_gt hrs)]
    cases hps0 : peerSyn inc.proto with
    | some _ =>
      rw [hps0] at hph0; simp only [Option.isSome_some, Bool.true_and, ↓reduceIte] at hph0
      split_ifs at hph0
    | none =>
      rw [hps0] at hph0
      have hest0 : established inc.agreed inc.proto = false := by
        cases he : established inc.agreed inc.proto
        · rfl
        · rw [he] at hph0; simp only [Bool.true_or, ↓reduceIte] at hph0; split_ifs at hph0
      rw [hest0] at hph0 ⊢
      simp only [Option.isSome_none, Bool.false_and, Bool.or_false, Bool.false_eq_true, ↓reduceIte] at hph0 ⊢
      cases hne0 : (ourSyns inc.proto).isEmpty with
      | false =>
        have : (ourSyns inc.proto ++ if tx.seg.isSyn then [tx.seg] else []).isEmpty = false := by
          cases h : ourSyns inc.proto with
          | nil => rw [h] at hne0; cases hne0
          | cons _ _ => rfl
        rw [this]; rfl
      | true =>
        have hmi : row.send.max.val = row.send.iss.val := by
          by_contra hne
          have hlt : row.send.iss.val < row.send.max.val := by omega
          exact absurd (hsyn_sent_emitted hrs hlt) (by rw [hne0]; decide)
        rw [hss_syn hrs hmi]; simp
  | SynReceived =>
    unfold rowPhase at hph0 ⊢; rw [hrs] at hph0
    dsimp only at hph0
    have hps_some : (peerSyn inc.proto).isSome = true := by
      cases hp : peerSyn inc.proto with
      | some _ => rfl
      | none =>
        rw [hp] at hph0; simp only [Option.isSome_none, Bool.false_and, Bool.or_false,
          Bool.false_eq_true, ↓reduceIte] at hph0
        split_ifs at hph0
    have hest_f : established inc.agreed inc.proto = false := by
      cases he : established inc.agreed inc.proto
      · rfl
      · rw [he] at hph0; simp at hph0
    have hof_none : (ourFinSeq inc.proto).isSome = false := by
      cases ho : (ourFinSeq inc.proto).isSome
      · rfl
      · rw [hps_some, ho] at hph0; simp at hph0
    have hof0 : ourFinSeq inc.proto = none := by
      cases ho : ourFinSeq inc.proto
      · rfl
      · rw [ho] at hof_none; cases hof_none
    have hrs' : row.incarnation.state = .SynReceived := hrs
    cases hfin : tx.seg.header.flags.fin with
    | false =>
      have hst' : row'.state = .SynReceived := by
        show row'.incarnation.state = .SynReceived; rw [hfin_step, hfin]; exact hrs'
      rw [hst', hest_f, hps_some, hof0]; rfl
    | true =>
      have hst' : row'.state = .FinWait1 := by
        show row'.incarnation.state = .FinWait1
        rw [hfin_step, hfin, hrs']; rfl
      rw [hst', hest_f, hps_some, hof0]; rfl
  | Established | FinWait1 | FinWait2 | CloseWait | Closing | LastAck | TimeWait =>
    unfold rowPhase at hph0 ⊢; rw [hrs] at hph0
    dsimp only at hph0
    have hsync0 : (established inc.agreed inc.proto || ((peerSyn inc.proto).isSome && (ourFinSeq inc.proto).isSome)) = true := by
      cases h : (established inc.agreed inc.proto || ((peerSyn inc.proto).isSome && (ourFinSeq inc.proto).isSome))
      · rw [h] at hph0; simp only [Bool.false_eq_true, ↓reduceIte] at hph0
        split_ifs at hph0
      · rfl
    have hsync' : (established inc.agreed inc.proto ||
        ((peerSyn inc.proto).isSome && ((ourFinSeq inc.proto).or (if tx.seg.header.flags.fin then some (finSeqOf tx.seg) else none)).isSome)) = true := by
      rcases Bool.or_eq_true_iff.mp hsync0 with h1 | h2
      · rw [h1]; rfl
      · rcases Bool.and_eq_true _ _ |>.mp h2 with ⟨hp, ho⟩
        cases hf0 : ourFinSeq inc.proto with
        | none => rw [hf0] at ho; cases ho
        | some _ => simp [hp]
    rw [hsync']
    simp only [↓reduceIte]
    have hst' : row'.state = (if tx.seg.header.flags.fin then
        match row.state with | .SynReceived | .Established => .FinWait1 | .CloseWait => .LastAck | s => s
      else row.state) := hfin_step
    rw [hst', hrs]
    cases tx.seg.header.flags.fin <;> rfl

/-- The SYN bit of a plan's SYN/FIN mask is bit 1 of its flags. -/
theorem synMask_testBit (f : U8) :
    (((f &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8) = f.val.testBit 1 := by
  have h1 : ((f &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN).val =
      if f.val.testBit 1 then 2 else 0 := by
    rw [UScalar.val_and, UScalar.val_and, UScalar.val_or]
    have hs : (arrive.SYN : U8).val = 2 := by simp [arrive.SYN]
    have hf : (arrive.FIN : U8).val = 1 := by simp [arrive.FIN]
    rw [hs, hf]
    have : f.val &&& 3 &&& 2 = f.val &&& 2 := by
      apply Nat.eq_of_testBit_eq; intro k
      simp only [Nat.testBit_and]
      have h2 : (2 : Nat).testBit k = decide (k = 1) := by
        cases k with
        | zero => rfl
        | succ k => cases k with
          | zero => rfl
          | succ k =>
            have hlt : 2 < 2 ^ (k + 2) := by
              have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ k + 2 by omega)
              omega
            rw [Nat.testBit_lt_two_pow hlt]; simp
      have h3 : (3 : Nat).testBit 1 = true := rfl
      rw [h2]; cases h : decide (k = 1) with
      | false => simp [h]
      | true => have hk : k = 1 := of_decide_eq_true h; subst hk; simp [h3]
    rw [show (2 : Nat) ||| 1 = 3 from rfl, this]
    have h2p : (2 : Nat) = 2 ^ 1 := rfl
    rw [h2p, Nat.and_two_pow]; cases f.val.testBit 1 <;> simp
  cases hb : f.val.testBit 1 with
  | true => rw [hb] at h1; simp only [↓reduceIte] at h1; apply bne_iff_ne.mpr; intro hc; rw [hc] at h1; cases h1
  | false => rw [hb] at h1; simp only [Bool.false_eq_true, ↓reduceIte] at h1; apply bne_eq_false_iff_eq.mpr; exact UScalar.eq_of_val_eq h1

/-- **`RowMatchesInc.snd_sync` discharge** across `Layer.emit`:
handles both subsequent sends (`row.send.iss.val < row.send.max.val`, unconditional) and the
first SYN / SYN-ACK (`row.send.max.val = row.send.iss.val`, requiring native `max_window` = the peer SYN window, or 0 with none
which `start_sending` and `accept_syn` both establish). -/
theorem snd_sync_after_emit {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row row' : conn.Conn Bf Rn}
    {inc : Inc Msg} {pl : output.Plan} {tx : Tx} {more : SendMore} {end1 : U64}
    (hft : HasFourTuple row.state)
    (hrm0 : RowMatchesInc lwB lwE l nm row inc)
    (hcore : SentCorePreserved row row')
    (hcur : SentCursor row pl row' end1)
    (hno_rst : tx.seg.header.flags.rst = false)
    (hseq : tx.seg.header.seq = UInt32.ofNat pl.seq.val)
    (hdlen : tx.seg.data.length = pl.text.val)
    (hsyn : tx.seg.header.flags.syn = pl.flags.val.testBit 1)
    (hfin : tx.seg.header.flags.fin = pl.flags.val.testBit 0)
    (hiss_le : row.incarnation.send.iss.val ≤ row.incarnation.send.una.val)
    (_huna_next : row.incarnation.send.una.val ≤ row.incarnation.send.next.val)
    (huna_le : row.incarnation.send.una.val ≤ row.incarnation.send.max.val)
    (hmax_span : row.incarnation.send.max.val - row.incarnation.send.una.val ≤ 1073741826)
    (hseq_ge : row.incarnation.send.una.val ≤ pl.seq.val ∨
      pl.seq.val + 1 = row.incarnation.send.una.val)
    (hseq_le : pl.seq.val ≤ row.incarnation.send.max.val)
    (hmax_bound : row.incarnation.send.max.val < end1.val →
      end1.val - row.incarnation.send.una.val ≤ 1073741826)
    (hfirst_syn : row.incarnation.send.max.val = row.incarnation.send.iss.val →
      row.incarnation.send.iss.val < row'.incarnation.send.max.val →
      tx.seg.isSyn = true ∧ pl.seq = row.incarnation.send.iss ∧
      row.incarnation.send.max_window.val = (peerSyn inc.proto).elim 0 (fun r => peerWindow r.seg 0) ∧
      (sndState inc.agreed inc.proto).maxWnd = 0 ∧ (sndState inc.agreed inc.proto).wnd = none ∧
      WndUnsetSync row.send.wl1 row.recv.irs row.send.wl2 row.send.iss
        (peerSyn inc.proto) (sndState inc.agreed inc.proto).wnd) :
    let inc2 := Inc.appendOwn inc [.entry (.sent tx more)]
    HasFourTuple row'.state → row'.send.iss.val < row'.send.max.val →
      let st := sndState inc2.agreed inc2.proto
      st.iss = some (UInt32.ofNat row'.send.iss.val) ∧
      st.una = UInt32.ofNat row'.send.una.val ∧
      st.nxt = UInt32.ofNat row'.send.max.val ∧
      st.synAcked = decide (row'.send.iss.val < row'.send.una.val) ∧
      st.maxWnd = row'.send.max_window.val ∧
      (row'.state ≠ .TimeWait →
        ∀ wl1 wl2 wnd, st.wnd = some (wl1, wl2, wnd) →
          wl1 = UInt32.ofNat row'.send.wl1.val ∧
          wl2 = UInt32.ofNat row'.send.wl2.val ∧
          st.effWnd = row'.send.window.val) ∧
      (row'.state ≠ .TimeWait → WndUnsetSync row'.send.wl1 row'.recv.irs row'.send.wl2 row'.send.iss
        (peerSyn inc2.proto) st.wnd) := by
  intro inc2 _ hlt'
  have hproto2 : inc2.proto = inc.proto ++ [.sent tx] := by rw [appendOwn_proto]; rfl
  have hag2 : inc2.agreed = inc.agreed := rfl
  -- The wnd-none conjunct: a sent segment keeps the log's window and the peer's SYN, and
  -- emitting keeps SND.WL1, SND.WL2, IRS and ISS (`SentCorePreserved`).
  have h7 : row'.state ≠ .TimeWait →
      WndUnsetSync row'.send.wl1 row'.recv.irs row'.send.wl2 row'.send.iss
        (peerSyn inc2.proto) (sndState inc2.agreed inc2.proto).wnd := by
    intro hntw ps hps hw
    have hwk : (sndStep inc.agreed (sndState inc.agreed inc.proto) (inc.proto, .sent tx)).wnd =
        (sndState inc.agreed inc.proto).wnd := by
      unfold sndStep; dsimp only
      split <;> (try split) <;> (try split) <;> rfl
    rw [hproto2, hag2, TcpLayerTopTimersSendRfc.sndState_snoc_sent, hwk] at hw
    rw [hproto2, TcpLayerTopInv.peerSyn_snoc_nonRx_keep _ _ (fun _ h => by cases h)] at hps
    have htw0 : row.state ≠ .TimeWait := by
      intro h
      apply hntw
      have h' : row.incarnation.state = .TimeWait := h
      rcases hcore.state_step with e | ⟨e1, _⟩ | ⟨e1, _⟩ | ⟨e1, _⟩
      · exact e.trans h'
      · rw [h'] at e1; cases e1
      · rw [h'] at e1; cases e1
      · rw [h'] at e1; cases e1
    show row'.incarnation.send.wl1 = row'.incarnation.recv.irs ∧
      UInt32.ofNat row'.incarnation.send.wl2.val =
        initialWl2 ps (UInt32.ofNat row'.incarnation.send.iss.val) ∧
      ps.seg.header.seq = UInt32.ofNat row'.incarnation.recv.irs.val
    rw [hcore.send_wl1_eq, hcore.send_wl2_eq, hcore.recv_irs_eq, hcore.send_iss_eq]
    by_cases hlt0 : row.incarnation.send.iss.val < row.incarnation.send.max.val
    · exact (hrm0.snd_sync hft hlt0).2.2.2.2.2.2 htw0 ps hps hw
    · have hmi : row.incarnation.send.max.val = row.incarnation.send.iss.val := by omega
      exact (hfirst_syn hmi (by rw [← hcore.send_iss_eq]; exact hlt')).2.2.2.2.2 ps hps hw
  suffices H : let st := sndState inc2.agreed inc2.proto
      st.iss = some (UInt32.ofNat row'.send.iss.val) ∧
      st.una = UInt32.ofNat row'.send.una.val ∧
      st.nxt = UInt32.ofNat row'.send.max.val ∧
      st.synAcked = decide (row'.send.iss.val < row'.send.una.val) ∧
      st.maxWnd = row'.send.max_window.val ∧
      (row'.state ≠ .TimeWait →
        ∀ wl1 wl2 wnd, st.wnd = some (wl1, wl2, wnd) →
          wl1 = UInt32.ofNat row'.send.wl1.val ∧
          wl2 = UInt32.ofNat row'.send.wl2.val ∧
          st.effWnd = row'.send.window.val) by
    exact ⟨H.1, H.2.1, H.2.2.1, H.2.2.2.1, H.2.2.2.2.1, H.2.2.2.2.2, h7⟩
  dsimp only [conn.Conn.send] at hlt' ⊢
  rw [hproto2, hag2, TcpLayerTopTimersSendRfc.sndState_snoc_sent]
  have htw_iff : row'.state = .TimeWait ↔ row.state = .TimeWait := by
    constructor
    · intro h
      have h' : row'.incarnation.state = .TimeWait := h
      rcases hcore.state_step with e | ⟨_, e2⟩ | ⟨_, e2⟩ | ⟨_, e2⟩
      · exact e.symm.trans h'
      · rw [e2] at h'; cases h'
      · rw [e2] at h'; cases h'
      · rw [e2] at h'; cases h'
    · intro h
      have h' : row.incarnation.state = .TimeWait := h
      rcases hcore.state_step with e | ⟨e1, _⟩ | ⟨e1, _⟩ | ⟨e1, _⟩
      · exact e.trans h'
      · rw [h'] at e1; cases e1
      · rw [h'] at e1; cases e1
      · rw [h'] at e1; cases e1
  have hsyn_b : (((pl.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8) = pl.flags.val.testBit 1 :=
    synMask_testBit pl.flags
  have hfin_b : (((pl.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = pl.flags.val.testBit 0 := by
    have h1 : ((pl.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN).val =
        if pl.flags.val.testBit 0 then 1 else 0 := by
      rw [UScalar.val_and, UScalar.val_and, UScalar.val_or]
      have hs : (arrive.SYN : U8).val = 2 := by simp [arrive.SYN]
      have hf : (arrive.FIN : U8).val = 1 := by simp [arrive.FIN]
      rw [hs, hf]
      have : pl.flags.val &&& 3 &&& 1 = pl.flags.val &&& 1 := by
        apply Nat.eq_of_testBit_eq; intro k
        simp only [Nat.testBit_and]
        have h1b : (1 : Nat).testBit k = decide (k = 0) := by
          cases k with
          | zero => rfl
          | succ k =>
            have hlt : 1 < 2 ^ (k + 1) := by
              have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ k + 1 by omega)
              omega
            rw [Nat.testBit_lt_two_pow hlt]; simp
        have h30 : (3 : Nat).testBit 0 = true := rfl
        rw [h1b]; cases h : decide (k = 0) with
        | false => simp [h]
        | true => have hk : k = 0 := of_decide_eq_true h; subst hk; simp [h30]
      rw [show (2 : Nat) ||| 1 = 3 from rfl, this]
      have h1p : (1 : Nat) = 2 ^ 0 := rfl
      rw [h1p, Nat.and_two_pow]; cases pl.flags.val.testBit 0 <;> simp
    cases hb : pl.flags.val.testBit 0 with
    | true => rw [hb] at h1; simp only [↓reduceIte] at h1; apply bne_iff_ne.mpr; intro hc; rw [hc] at h1; cases h1
    | false => rw [hb] at h1; simp only [Bool.false_eq_true, ↓reduceIte] at h1; apply bne_eq_false_iff_eq.mpr; exact UScalar.eq_of_val_eq h1
  have hseglen : tx.seg.segLen =
      pl.text.val +
      (if ((pl.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8 then 1 else 0) +
      (if ((pl.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8 then 1 else 0) := by
    unfold Segment.segLen
    rw [hdlen, hsyn, hfin, hsyn_b, hfin_b]
  have hend_u32 : tx.seg.header.seq + UInt32.ofNat tx.seg.segLen = UInt32.ofNat end1.val := by
    rw [hseq, hseglen, hcur.end_val]
    apply UInt32.toNat_inj.mp
    rw [UInt32.toNat_add, UInt32.toNat_ofNat', UInt32.toNat_ofNat', UInt32.toNat_ofNat', ← Nat.add_mod]
    congr 1; omega
  by_cases hlt0 : row.incarnation.send.iss.val < row.incarnation.send.max.val
  · obtain ⟨hiss0, huna0, hnxt0, hsa0, hmw0, hwnd0, -⟩ := hrm0.snd_sync hft hlt0
    dsimp only [conn.Conn.send] at hiss0 huna0 hnxt0
    unfold sndStep; dsimp only
    rw [hno_rst, Bool.false_or]
    by_cases hka : keepAliveForm (sndState inc.agreed inc.proto) tx.seg = true
    · simp only [hka, ↓reduceIte]
      -- Keep-alive probe: `!syn`, `!fin`, `data.length ≤ 1`, `seq == nxt - 1`, `una == nxt`, so `end1 ≤ max`!
      unfold keepAliveForm at hka
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq] at hka
      have hns : pl.flags.val.testBit 1 = false := hsyn.symm.trans hka.1.1.1.1.1.2
      have hnf : pl.flags.val.testBit 0 = false := hfin.symm.trans hka.1.1.1.1.2
      have hdl1 : pl.text.val ≤ 1 := by rw [← hdlen]; exact hka.2
      have hseq_eq : UInt32.ofNat pl.seq.val = UInt32.ofNat row.incarnation.send.max.val - 1 := by
        rw [← hseq, hka.1.2, hnxt0]
      have hpl_lt : pl.seq.val + 1 = row.incarnation.send.max.val := by
        have h1 : pl.seq.val ≠ row.incarnation.send.max.val := by
          intro heq
          rw [heq] at hseq_eq
          have ht := congrArg UInt32.toNat hseq_eq
          rw [UInt32.toNat_sub, UInt32.toNat_ofNat'] at ht
          have h1n : (1 : UInt32).toNat = 1 := rfl
          rw [h1n] at ht; omega
        have h2 : row.incarnation.send.max.val = row.incarnation.send.una.val := by
          have hu := hka.1.1.1.1.1.1.1.2
          rw [huna0, hnxt0] at hu
          have ht := congrArg UInt32.toNat hu
          rw [UInt32.toNat_ofNat', UInt32.toNat_ofNat'] at ht
          omega
        rcases hseq_ge with hg | hg <;> omega
      have hend_le : end1.val ≤ row.incarnation.send.max.val := by
        rw [hcur.end_val, hsyn_b, hfin_b, hns, hnf]
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        omega
      have hmax_eq : row'.incarnation.send.max.val = row.incarnation.send.max.val := by
        rw [hcur.max_val]; omega
      rw [hcore.send_iss_eq, hcore.send_una_eq, hmax_eq, hcore.send_max_window_eq,
        hcore.send_wl1_eq, hcore.send_wl2_eq, hcore.send_window_eq]
      exact ⟨hiss0, huna0, hnxt0, hsa0, hmw0, fun hntw => hwnd0 (fun h => hntw (htw_iff.mpr h))⟩
    · have hkf : keepAliveForm (sndState inc.agreed inc.proto) tx.seg = false := Bool.eq_false_iff.mpr hka
      simp only [hkf, Bool.false_eq_true, ↓reduceIte, hiss0, hend_u32, hnxt0]
      have hnxt_eq : (if lt32 (UInt32.ofNat row.incarnation.send.max.val) (UInt32.ofNat end1.val) then
          UInt32.ofNat end1.val else UInt32.ofNat row.incarnation.send.max.val) =
          UInt32.ofNat row'.incarnation.send.max.val := by
        rw [hcur.max_val]
        by_cases hgrow : row.incarnation.send.max.val < end1.val
        · have hdiff : end1.val - row.incarnation.send.max.val < 2147483648 := by
            have := hmax_bound hgrow; omega
          rw [lt32_of_nat_lt hgrow hdiff, ite_eq_left rfl, max_eq_left (Nat.le_of_lt hgrow)]
        · have hle : end1.val ≤ row.incarnation.send.max.val := by omega
          have hdiff : row.incarnation.send.max.val - end1.val < 2147483648 := by
            have he_ge : pl.seq.val ≤ end1.val := by rw [hcur.end_val]; omega
            have h1 : row.incarnation.send.una.val - 1 ≤ pl.seq.val := by
              rcases hseq_ge with h | h <;> omega
            omega
          rw [lt32_false_of_nat_le hle hdiff]; simp [max_eq_right hle]
      rw [hcore.send_iss_eq, hcore.send_una_eq, hcore.send_max_window_eq,
        hcore.send_wl1_eq, hcore.send_wl2_eq, hcore.send_window_eq]
      exact ⟨rfl, huna0, hnxt_eq, hsa0, hmw0, fun hntw => hwnd0 (fun h => hntw (htw_iff.mpr h))⟩
  · -- First SYN / SYN-ACK (`row.send.max.val = row.send.iss.val`, `row'.send.max.val > row'.send.iss.val`)
    have hmi : row.incarnation.send.max.val = row.incarnation.send.iss.val := by omega
    have hlt'_row : row.incarnation.send.iss.val < row'.incarnation.send.max.val := by
      rw [← hcore.send_iss_eq]; exact hlt'
    obtain ⟨hsyn_t, hseq_iss, hmw_zero, hmw_st0, hwnd_none, -⟩ := hfirst_syn hmi hlt'_row
    have hns := hrm0.unsent_syn_no_syns hft hmi
    have hiss_none : (sndState inc.agreed inc.proto).iss = none ∧
        (sndState inc.agreed inc.proto).synAcked = false := by
      have hgen : ∀ (p : List Event), ourSyns p = [] →
          (sndState inc.agreed p).iss = none ∧ (sndState inc.agreed p).synAcked = false := by
        intro p hp
        induction p using List.reverseRecOn with
        | nil => exact ⟨rfl, rfl⟩
        | append_singleton init e ih =>
          have hinit : ourSyns init = [] := by
            cases e with
            | sent t =>
              rw [TcpLayerTopTimersSendRfc.ourSyns_snoc_sent] at hp
              cases hs : t.seg.isSyn <;> simp [hs] at hp; exact hp
            | _ =>
              simp only [ourSyns, txs, List.filterMap_append, List.filterMap_cons, List.filterMap_nil,
                Event.tx?, List.append_nil] at hp
              exact hp
          obtain ⟨hi, hsa⟩ := ih hinit
          unfold sndState; rw [TcpLayerTopHandshakeReclaim.withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
          change (sndStep inc.agreed (sndState inc.agreed init) (init, e)).iss = none ∧
            (sndStep inc.agreed (sndState inc.agreed init) (init, e)).synAcked = false
          cases e with
          | sent t =>
            have hns_t : t.seg.isSyn = false := by
              rw [TcpLayerTopTimersSendRfc.ourSyns_snoc_sent] at hp
              cases hs : t.seg.isSyn <;> simp [hs] at hp; rfl
            unfold sndStep; dsimp only; split
            · exact ⟨hi, hsa⟩
            · simp [hi, hns_t, hsa]
          | received r => unfold sndStep; dsimp only; simp [hi, hsa]
          | _ => exact ⟨hi, hsa⟩
      exact hgen inc.proto hns.1
    have hkf : keepAliveForm (sndState inc.agreed inc.proto) tx.seg = false := by
      unfold keepAliveForm; simp [hiss_none.2]
    unfold sndStep; dsimp only
    simp only [hno_rst, hkf, Bool.false_or, Bool.false_eq_true, ↓reduceIte, hiss_none.1, hsyn_t]
    have huna_iss : row.incarnation.send.una.val = row.incarnation.send.iss.val := by omega
    have hmax_end : row'.incarnation.send.max.val = end1.val := by
      rw [hcur.max_val]; rw [hcur.max_val] at hlt'_row; omega
    rw [hcore.send_iss_eq, hcore.send_una_eq, hcore.send_max_window_eq, hend_u32, hseq, hseq_iss, hmax_end]
    -- (a''): our first SYN takes the peer SYN's window (0 with none) into MAX.SND.WND; the native
    -- row already holds it (accept_syn, a3e0445d86)
    refine ⟨rfl, congrArg UInt32.ofNat huna_iss.symm, rfl, ?_,
      by rw [hmw_st0, Nat.zero_max]; exact hmw_zero.symm, fun _ _ _ _ h => by rw [hwnd_none] at h; cases h⟩
    rw [huna_iss]; simp [hiss_none.2]

/-- **100% unconditional `RowMatchesInc.crossing_offers` discharge** across `Layer.emit`
(monotonicity of `List.any` on `ourSyns` + `peerSyns` / `established` preservation). -/
theorem crossing_offers_after_emit {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row row' : conn.Conn Bf Rn}
    {inc : Inc Msg} {tx : Tx} {more : SendMore}
    (hft : HasFourTuple row.state)
    (hrm0 : RowMatchesInc lwB lwE l nm row inc)
    (hcore : SentCorePreserved row row')
    (hsyn_not_initial_if_cs : crossingSyns (inc.proto ++ [.sent tx]) = true →
      crossingSyns inc.proto = true) :
    let inc2 := Inc.appendOwn inc [.entry (.sent tx more)]
    HasFourTuple row'.state → established inc2.agreed inc2.proto = false →
      crossingSyns inc2.proto = true → crossingOptionsSettled inc2.proto = false →
      (ourSyns inc2.proto).any (fun s => !s.wsValues.isEmpty) = true ∧
      (row'.agreed.stamps = .On →
        (peerSyns inc2.proto).any (fun s => !s.tsValues.isEmpty) = true ∧
        (ourSyns inc2.proto).any (fun s => !s.tsValues.isEmpty) = true) := by
  intro inc2 _ hest' hcs' hcos'
  have hproto2 : inc2.proto = inc.proto ++ [.sent tx] := by rw [appendOwn_proto]; rfl
  have hag2 : inc2.agreed = inc.agreed := rfl
  rw [hproto2] at hest' hcs' hcos' ⊢
  rw [hag2] at hest'
  have hest0 : established inc.agreed inc.proto = false := by
    rw [TcpLayerTopTimersSendRfc.established_snoc_sent] at hest'; exact hest'
  have hcs0 : crossingSyns inc.proto = true := hsyn_not_initial_if_cs hcs'
  have hca_eq : crossingAckSeen (inc.proto ++ [.sent tx]) = crossingAckSeen inc.proto := by
    have hour_init : (ourSyns inc.proto).any (fun s => s.isInitialSyn) = true := by
      unfold crossingSyns at hcs0
      exact (Bool.and_eq_true _ _ |>.mp hcs0).1
    have htx_init : (txs inc.proto).any (fun t => t.seg.isInitialSyn) = true := by
      obtain ⟨s, hs, hsi⟩ := List.any_eq_true.mp hour_init
      unfold ourSyns at hs
      obtain ⟨hs_map, _⟩ := List.mem_filter.mp hs
      obtain ⟨t, ht, hseg⟩ := List.mem_map.mp hs_map
      refine List.any_eq_true.mpr ⟨t, ht, by rw [hseg]; exact hsi⟩
    apply TcpProtoSpec.Progress.crossingAckSeen_snoc_of _ _ _
      (TcpProtoSpec.Progress.ourSynAcked_snoc_sent _ _)
    rw [TcpLayerTopTimersSendRfc.txs_snoc_sent, List.any_append, htx_init]
    rfl
  have hcos0 : crossingOptionsSettled inc.proto = false := by
    unfold crossingOptionsSettled at hcos' ⊢
    rw [hca_eq, TcpLayerTopTimersSendRfc.ourSyns_snoc_sent, TcpLayerTopTimersSendRfc.peerSyns_snoc_sent,
      List.any_append] at hcos'
    cases h1 : crossingAckSeen inc.proto <;>
      cases h2 : (ourSyns inc.proto).any (fun s => s.isSynAck) <;>
      cases h3 : (peerSyns inc.proto).any (fun s => s.isSynAck) <;>
      simp [h1, h2, h3] at hcos' ⊢
  obtain ⟨hws0, hts0⟩ := hrm0.crossing_offers hft hest0 hcs0 hcos0
  rw [TcpLayerTopTimersSendRfc.ourSyns_snoc_sent, TcpLayerTopTimersSendRfc.peerSyns_snoc_sent]
  refine ⟨by rw [List.any_append, hws0]; rfl, fun hst => ?_⟩
  have hst0 : row.agreed.stamps = .On := by
    change row'.incarnation.agreed.stamps = .On at hst; rw [hcore.agreed_eq] at hst; exact hst
  obtain ⟨hp, ho⟩ := hts0 hst0
  exact ⟨hp, by rw [List.any_append, ho]; rfl⟩

/-- **100% unconditional `RowMatchesInc.ack_allowance_sync` discharge** across `Layer.emit`:
for every non-`SynSent` row, `output.Conn.plan` sets `ACK = 1`, so `output.Conn.sent` clears
`ack_owed := false` and `recv.unacknowledged := 0#u8`, closing all three clauses directly. -/
theorem ack_allowance_sync_after_emit {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {lwB : PoolProofs.Lawful bR bM}
    {row row' : conn.Conn Bf Rn}
    {inc : Inc Msg} {tx : Tx} {more : SendMore}
    (hcore : SentCorePreserved row row')
    (hnon_synSent_ack : row.state ≠ .SynSent → tx.seg.header.flags.ack = true)
    (hack_set : tx.seg.header.flags.ack = true →
      row'.incarnation.ack_owed = false ∧ row'.incarnation.recv.unacknowledged = 0#u8) :
    let inc2 := Inc.appendOwn inc [.entry (.sent tx more)]
    HasFourTuple row'.state → row'.state ≠ .SynSent →
      row'.recv.unacknowledged.val ≤ (ackAllowance inc2.agreed inc2.proto).1 ∧
      ((ackAllowance inc2.agreed inc2.proto).2 = true → row'.recv.unacknowledged = 0#u8) ∧
      (row'.ack_owed = true →
        0 < (ackAllowance inc2.agreed inc2.proto).1 ∨
        owedReplies inc2.agreed inc2.proto ≠ [] ∨
        (let room := ((lwB.view row'.recv_buffer.storage).length - row'.recv_buffer.len.val)
         let offered := row'.recv.edge.val - row'.recv.next.val
         let newWnd := (min (room >>> row'.agreed.receive_shift.val) 65535) <<< row'.agreed.receive_shift.val
         offered < newWnd)) := by
  intro inc2 _ hnss'
  have hproto2 : inc2.proto = inc.proto ++ [.sent tx] := by rw [appendOwn_proto]; rfl
  have hag2 : inc2.agreed = inc.agreed := rfl
  rw [hproto2, hag2]
  have hnss0 : row.state ≠ .SynSent := by
    intro hss; apply hnss'
    have hss' : row.incarnation.state = .SynSent := hss
    rcases hcore.state_step with e | ⟨e1, _⟩ | ⟨e1, _⟩ | ⟨e1, _⟩
    · exact e.trans hss'
    · rw [hss'] at e1; cases e1
    · rw [hss'] at e1; cases e1
    · rw [hss'] at e1; cases e1
  have ha : tx.seg.header.flags.ack = true := hnon_synSent_ack hnss0
  obtain ⟨hao_f, hun_0⟩ := hack_set ha
  dsimp only [conn.Conn.recv, conn.Conn.ack_owed]
  rw [hun_0, hao_f]
  exact ⟨Nat.zero_le _, fun _ => rfl, fun h => by cases h⟩

end CoreActiveFields

/-! ## Section 3: Wire-Level Options, Flags, & SYN Active Fields -/

section WireAndSynActiveFields

private theorem testBit_and_mask_ne_zero (f mask : U8) (k : Nat)
    (hm : mask.val = 2 ^ k) :
    ((f &&& mask) != 0#u8) = f.val.testBit k := by
  have hval : (f &&& mask).val = if f.val.testBit k then 2 ^ k else 0 := by
    rw [UScalar.val_and, hm, Nat.and_two_pow]
    cases f.val.testBit k <;> simp
  cases hb : f.val.testBit k with
  | true =>
    rw [hb] at hval
    simp only [↓reduceIte] at hval
    apply bne_iff_ne.mpr
    intro heq
    have hv := congrArg UScalar.val heq
    rw [hval] at hv
    have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
    change 2 ^ k = 0 at hv
    omega
  | false =>
    rw [hb] at hval
    simp only [Bool.false_eq_true, ↓reduceIte] at hval
    apply bne_eq_false_iff_eq.mpr
    exact UScalar.eq_of_val_eq hval

private theorem testBit_and_mask_eq_zero (f mask : U8) (k : Nat)
    (hm : mask.val = 2 ^ k) :
    decide ((f &&& mask) = 0#u8) = !(f.val.testBit k) := by
  have h := testBit_and_mask_ne_zero f mask k hm
  cases hb : f.val.testBit k with
  | true =>
    rw [hb] at h
    have hne : f &&& mask ≠ 0#u8 := bne_iff_ne.mp h
    simp [hne]
  | false =>
    rw [hb] at h
    have heq : f &&& mask = 0#u8 := bne_eq_false_iff_eq.mp h
    simp [heq]

private theorem fill_sack_loop0_preserves
    (a : Array U64 4#usize) (max_blocks : Usize) (rows : Slice assemble.Run)
    (len rlen : Usize) :
    ∀ n (opts : fictionet_proto_tcp.segment.Summary) (used : Array Usize 4#usize)
      (out r : Usize) (opts' : fictionet_proto_tcp.segment.Summary)
      (used' : Array Usize 4#usize) (out' : Usize),
      4 - r.val = n →
      output.Conn.fill_sack_loop0 a opts max_blocks rows len used out r rlen =
        ok (opts', used', out') →
      opts'.mss = opts.mss ∧ opts'.window_scale = opts.window_scale ∧
      opts'.timestamps = opts.timestamps ∧ opts'.sack_permitted = opts.sack_permitted := by
  intro n
  induction n with
  | zero =>
    intro opts used out r opts' used' out' hn h
    rw [output.Conn.fill_sack_loop0] at h
    have hge : ¬ (r < 4#usize) := by
      intro hlt; have : r.val < 4 := hlt; omega
    have hcond : ¬ (((r < rlen) && (r < 4#usize)) && (out < max_blocks)) = true := by
      simp [hge]
    rw [ite_eq_right hcond] at h
    obtain ⟨rfl, _⟩ := Prod.mk.inj (ok_inj h)
    exact ⟨rfl, rfl, rfl, rfl⟩
  | succ n ih =>
    intro opts used out r opts' used' out' hn h
    rw [output.Conn.fill_sack_loop0] at h
    split at h
    · rename_i hcond
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain ⟨⟨opts1, used1, out1⟩, h1, h⟩ := bind_ok_inv h
      have ho1 : opts1.mss = opts.mss ∧ opts1.window_scale = opts.window_scale ∧
          opts1.timestamps = opts.timestamps ∧ opts1.sack_permitted = opts.sack_permitted := by
        split at h1
        · obtain ⟨_, _, h1⟩ := bind_ok_inv h1
          obtain ⟨_, _, h1⟩ := bind_ok_inv h1
          obtain ⟨_, _, h1⟩ := bind_ok_inv h1
          obtain ⟨_, _, h1⟩ := bind_ok_inv h1
          obtain ⟨_, _, h1⟩ := bind_ok_inv h1
          obtain ⟨_, _, h1⟩ := bind_ok_inv h1
          obtain ⟨rfl, _⟩ := Prod.mk.inj (ok_inj h1)
          exact ⟨rfl, rfl, rfl, rfl⟩
        · obtain ⟨rfl, _⟩ := Prod.mk.inj (ok_inj h1)
          exact ⟨rfl, rfl, rfl, rfl⟩
      simp only [uncurry_apply_pair] at h
      obtain ⟨r1, hr1, h⟩ := bind_ok_inv h
      have hr1v : r1.val = r.val + 1 := add_ok _ _ _ hr1
      have hr_lt : r.val < 4 := by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        exact hcond.1.2
      have hres := ih opts1 used1 out1 r1 opts' used' out' (by omega) h
      exact ⟨hres.1.trans ho1.1, hres.2.1.trans ho1.2.1,
        hres.2.2.1.trans ho1.2.2.1, hres.2.2.2.trans ho1.2.2.2⟩
    · obtain ⟨rfl, _⟩ := Prod.mk.inj (ok_inj h)
      exact ⟨rfl, rfl, rfl, rfl⟩

private theorem fill_sack_loop1_preserves
    (max_blocks : Usize) (rows : Slice assemble.Run) (len : Usize) :
    ∀ n (opts : fictionet_proto_tcp.segment.Summary) (used : Array Usize 4#usize)
      (out i : Usize) (opts' : fictionet_proto_tcp.segment.Summary) (out' : Usize),
      len.val - i.val = n →
      output.Conn.fill_sack_loop1 opts max_blocks rows len used out i = ok (opts', out') →
      opts'.mss = opts.mss ∧ opts'.window_scale = opts.window_scale ∧
      opts'.timestamps = opts.timestamps ∧ opts'.sack_permitted = opts.sack_permitted := by
  intro n
  induction n with
  | zero =>
    intro opts used out i opts' out' hn h
    rw [output.Conn.fill_sack_loop1] at h
    have hge : ¬ (i < len) := by
      intro hlt; have : i.val < len.val := hlt; omega
    have hcond : ¬ ((i < len) && (out < max_blocks)) = true := by
      simp [hge]
    rw [ite_eq_right hcond] at h
    obtain ⟨rfl, _⟩ := Prod.mk.inj (ok_inj h)
    exact ⟨rfl, rfl, rfl, rfl⟩
  | succ n ih =>
    intro opts used out i opts' out' hn h
    rw [output.Conn.fill_sack_loop1] at h
    split at h
    · rename_i hcond
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain ⟨⟨opts1, used1, out1⟩, h1, h⟩ := bind_ok_inv h
      have ho1 : opts1.mss = opts.mss ∧ opts1.window_scale = opts.window_scale ∧
          opts1.timestamps = opts.timestamps ∧ opts1.sack_permitted = opts.sack_permitted := by
        split at h1
        · obtain ⟨_, _, h1⟩ := bind_ok_inv h1
          obtain ⟨_, _, h1⟩ := bind_ok_inv h1
          obtain ⟨_, _, h1⟩ := bind_ok_inv h1
          obtain ⟨_, _, h1⟩ := bind_ok_inv h1
          obtain ⟨_, _, h1⟩ := bind_ok_inv h1
          obtain ⟨_, _, h1⟩ := bind_ok_inv h1
          obtain ⟨rfl, _⟩ := Prod.mk.inj (ok_inj h1)
          exact ⟨rfl, rfl, rfl, rfl⟩
        · obtain ⟨rfl, _⟩ := Prod.mk.inj (ok_inj h1)
          exact ⟨rfl, rfl, rfl, rfl⟩
      simp only [uncurry_apply_pair] at h
      obtain ⟨i1, hi1, h⟩ := bind_ok_inv h
      have hi1v : i1.val = i.val + 1 := add_ok _ _ _ hi1
      have hi_lt : i.val < len.val := by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        exact hcond.1
      have hres := ih opts1 used1 out1 i1 opts' out' (by omega) h
      exact ⟨hres.1.trans ho1.1, hres.2.1.trans ho1.2.1,
        hres.2.2.1.trans ho1.2.2.1, hres.2.2.2.trans ho1.2.2.2⟩
    · obtain ⟨rfl, _⟩ := Prod.mk.inj (ok_inj h)
      exact ⟨rfl, rfl, rfl, rfl⟩

/-- `output.Conn.fill_sack` modifies only SACK blocks and `sack_len`, preserving MSS,
window scale, timestamps, and SACK-Permitted options. -/
theorem fill_sack_preserves_header_opts {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (opts opts' : fictionet_proto_tcp.segment.Summary) (cap : Usize)
    (h : output.Conn.fill_sack iR iM eR eM c opts cap = ok opts') :
    opts'.mss = opts.mss ∧ opts'.window_scale = opts.window_scale ∧
    opts'.timestamps = opts.timestamps ∧ opts'.sack_permitted = opts.sack_permitted := by
  unfold output.Conn.fill_sack at h
  split at h
  · obtain rfl := ok_inj h; exact ⟨rfl, rfl, rfl, rfl⟩
  · obtain ⟨rows, _, h⟩ := bind_ok_inv h
    obtain ⟨first, _, h⟩ := bind_ok_inv h
    obtain ⟨⟨opts1, used1, out1⟩, h1, h⟩ := bind_ok_inv h
    have ho1 : opts1.mss = opts.mss ∧ opts1.window_scale = opts.window_scale ∧
        opts1.timestamps = opts.timestamps ∧ opts1.sack_permitted = opts.sack_permitted := by
      split at h1
      · obtain ⟨_, _, h1⟩ := bind_ok_inv h1
        obtain ⟨_, _, h1⟩ := bind_ok_inv h1
        obtain ⟨_, _, h1⟩ := bind_ok_inv h1
        obtain ⟨_, _, h1⟩ := bind_ok_inv h1
        obtain ⟨_, _, h1⟩ := bind_ok_inv h1
        obtain ⟨rfl, _⟩ := Prod.mk.inj (ok_inj h1)
        exact ⟨rfl, rfl, rfl, rfl⟩
      · obtain ⟨rfl, _⟩ := Prod.mk.inj (ok_inj h1)
        exact ⟨rfl, rfl, rfl, rfl⟩
    simp only [uncurry_apply_pair] at h
    obtain ⟨⟨opts2, used2, out2⟩, h2, h⟩ := bind_ok_inv h
    have ho2 := fill_sack_loop0_preserves _ _ _ _ _ _ _ _ _ _ _ _ _ rfl h2
    simp only [uncurry_apply_pair] at h
    obtain ⟨⟨opts3, out3⟩, h3, h⟩ := bind_ok_inv h
    have ho3 := fill_sack_loop1_preserves _ _ _ _ _ _ _ _ _ _ rfl h3
    simp only [uncurry_apply_pair, lift, bind_ok] at h
    obtain rfl := ok_inj h
    exact ⟨ho3.1.trans (ho2.1.trans ho1.1), ho3.2.1.trans (ho2.2.1.trans ho1.2.1),
      ho3.2.2.1.trans (ho2.2.2.1.trans ho1.2.2.1), ho3.2.2.2.trans (ho2.2.2.2.trans ho1.2.2.2)⟩

/-- Exact option-summary specification for `output.Conn.options`. -/
theorem options_wire_facts {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (flags : U8) (has_text : Bool)
    (s : fictionet_proto_tcp.segment.Summary)
    (h : output.Conn.options iR iM eR eM c flags has_text = ok s) :
    s.mss = (if flags.val.testBit 1 then some (UScalar.cast .U16 c.incarnation.agreed.receive_mss) else none) ∧
    s.window_scale = (if flags.val.testBit 1 && (!flags.val.testBit 4 || scalingIsOn c.incarnation.agreed.scaling)
      then some c.incarnation.agreed.receive_shift else none) ∧
    s.sack_permitted = (if flags.val.testBit 1 && (!flags.val.testBit 4 || sackIsOn c.incarnation.agreed.sack)
      then fictionet_proto_tcp.segment.Permitted.Yes else fictionet_proto_tcp.segment.Permitted.No) ∧
    s.timestamps.isSome = (stampsIsOn c.incarnation.agreed.stamps ||
      (flags.val.testBit 1 && !flags.val.testBit 4 && TcpLayerUser.connSynTimestampOffer c)) ∧
    ∀ ts, s.timestamps = some ts →
      conn.Conn.tx_tsval iR iM eR eM c = ok ts.value ∧
      ts.echo = (if flags.val.testBit 1 && !flags.val.testBit 4 then 0#u32 else c.incarnation.ts_recent) := by
  have hsyn_ne : ((flags &&& arrive.SYN) != 0#u8) = flags.val.testBit 1 :=
    testBit_and_mask_ne_zero flags arrive.SYN 1 (by simp [arrive.SYN])
  have hack_eq0 : decide ((flags &&& arrive.ACK) = 0#u8) = !flags.val.testBit 4 :=
    testBit_and_mask_eq_zero flags arrive.ACK 4 (by simp [arrive.ACK])
  unfold output.Conn.options at h
  obtain ⟨opts0, hopts0, h⟩ := bind_ok_inv h
  have hopt0_f : opts0.mss = none ∧ opts0.window_scale = none ∧ opts0.timestamps = none ∧
      opts0.sack_permitted = .No := by
    unfold fictionet_proto_tcp.segment.Summary.absent at hopts0
    obtain rfl := ok_inj hopts0; exact ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨⟨st0, stamps_on⟩, hst0, h⟩ := bind_ok_inv h
  have hst_eq : st0 = c.incarnation.agreed.stamps ∧ stamps_on = stampsIsOn c.incarnation.agreed.stamps := by
    cases hs : c.incarnation.agreed.stamps <;> rw [hs] at hst0 <;>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hst0) <;> exact ⟨rfl, rfl⟩
  obtain ⟨hst0_eq, hst_on⟩ := hst_eq
  have hc_st : { c with incarnation := { c.incarnation with agreed := { c.incarnation.agreed with stamps := st0 } } } = c := by
    rw [hst0_eq]
  simp only [uncurry_apply_pair, lift, bind_ok, hc_st] at h
  obtain ⟨b_offer, hb_offer, h⟩ := bind_ok_inv h
  have hb_eq : b_offer = TcpLayerUser.connSynTimestampOffer c := by
    rw [TcpLayerUser.syn_timestamp_offer_readback] at hb_offer
    exact (ok_inj hb_offer).symm
  subst hb_eq
  obtain ⟨opts1, hopts1, h⟩ := bind_ok_inv h
  have hopts1_f : opts1.mss = none ∧ opts1.window_scale = none ∧ opts1.sack_permitted = .No ∧
      opts1.timestamps.isSome = (stampsIsOn c.incarnation.agreed.stamps ||
        (flags.val.testBit 1 && !flags.val.testBit 4 && TcpLayerUser.connSynTimestampOffer c)) ∧
      ∀ ts, opts1.timestamps = some ts →
        conn.Conn.tx_tsval iR iM eR eM c = ok ts.value ∧
        ts.echo = (if flags.val.testBit 1 && !flags.val.testBit 4 then 0#u32 else c.incarnation.ts_recent) := by
    rw [hst_on, hsyn_ne, hack_eq0] at hopts1
    split at hopts1
    · rename_i hts_on
      obtain ⟨tv, htv, hopts1⟩ := bind_ok_inv hopts1
      obtain ⟨ec, hec, hopts1⟩ := bind_ok_inv hopts1
      obtain rfl := ok_inj hopts1
      have hec_eq : ec = if flags.val.testBit 1 && !flags.val.testBit 4 then 0#u32 else c.incarnation.ts_recent := by
        split at hec
        · rename_i h1; rw [h1]; exact (ok_inj hec).symm
        · rename_i h1; rw [ite_eq_right h1]; exact (ok_inj hec).symm
      refine ⟨hopt0_f.1, hopt0_f.2.1, hopt0_f.2.2.2, by simp [hts_on], fun ts hts => ?_⟩
      obtain rfl := Option.some.inj hts
      exact ⟨htv, hec_eq⟩
    · rename_i hts_off
      obtain rfl := ok_inj hopts1
      have hts_f : (stampsIsOn c.incarnation.agreed.stamps ||
          (flags.val.testBit 1 && !flags.val.testBit 4 && TcpLayerUser.connSynTimestampOffer c)) = false :=
        Bool.eq_false_iff.mpr hts_off
      refine ⟨hopt0_f.1, hopt0_f.2.1, hopt0_f.2.2.2, by rw [hopt0_f.2.2.1, hts_f]; rfl,
        fun ts hts => by rw [hopt0_f.2.2.1] at hts; cases hts⟩
  rw [hsyn_ne] at h
  cases hsyn : flags.val.testBit 1 with
  | true =>
    simp only [hsyn, ↓reduceIte, lift, bind_ok] at h
    obtain ⟨scaled, hsc, h⟩ := bind_ok_inv h
    have hsc_eq : scaled = scalingIsOn c.incarnation.agreed.scaling := by
      cases hs : c.incarnation.agreed.scaling <;> rw [hs] at hsc <;> exact (ok_inj hsc).symm
    obtain ⟨o_ws, ho_ws, h⟩ := bind_ok_inv h
    have hows_eq : o_ws = if !flags.val.testBit 4 || scalingIsOn c.incarnation.agreed.scaling
        then some c.incarnation.agreed.receive_shift else none := by
      rw [Bool.true_and, hack_eq0, hsc_eq] at ho_ws
      split at ho_ws
      · rename_i hc; rw [hc]; exact (ok_inj ho_ws).symm
      · rename_i hc; rw [ite_eq_right hc]; exact (ok_inj ho_ws).symm.trans hopts1_f.2.1
    obtain ⟨sack_on, hsack, h⟩ := bind_ok_inv h
    have hsack_eq : sack_on = sackIsOn c.incarnation.agreed.sack := by
      cases hs : c.incarnation.agreed.sack <;> rw [hs] at hsack <;> exact (ok_inj hsack).symm
    rw [Bool.true_and, hack_eq0, hsack_eq] at h
    split at h
    · rename_i hsp; obtain rfl := ok_inj h
      refine ⟨rfl, by rw [hows_eq]; simp, by rw [hsp]; simp, ?_, ?_⟩
      · simpa [hsyn] using hopts1_f.2.2.2.1
      · simpa [hsyn] using hopts1_f.2.2.2.2
    · rename_i hsp; obtain rfl := ok_inj h
      refine ⟨rfl, by rw [hows_eq]; simp, by simp only [Bool.true_and]; rw [ite_eq_right hsp], ?_, ?_⟩
      · simpa [hsyn] using hopts1_f.2.2.2.1
      · simpa [hsyn] using hopts1_f.2.2.2.2
  | false =>
    simp only [hsyn, Bool.false_eq_true, ↓reduceIte, lift, bind_ok] at h
    have hs_pres : s.mss = opts1.mss ∧ s.window_scale = opts1.window_scale ∧
        s.timestamps = opts1.timestamps ∧ s.sack_permitted = opts1.sack_permitted := by
      split at h
      · obtain ⟨cap, _, h⟩ := bind_ok_inv h
        split at h
        · exact fill_sack_preserves_header_opts iR iM eR eM c opts1 s cap h
        · obtain rfl := ok_inj h; exact ⟨rfl, rfl, rfl, rfl⟩
      · obtain rfl := ok_inj h; exact ⟨rfl, rfl, rfl, rfl⟩
    rw [hs_pres.1, hs_pres.2.1, hs_pres.2.2.1, hs_pres.2.2.2]
    exact ⟨hopts1_f.1, hopts1_f.2.1, hopts1_f.2.2.1,
      by simpa [hsyn] using hopts1_f.2.2.2.1, by simpa [hsyn] using hopts1_f.2.2.2.2⟩

/-- Exact wire-flag and option-summary specification for `output.Conn.outgoing`
(for planned segments whose base flags carry none of URG/ECE/CWR). -/
theorem outgoing_wire_facts {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (pl : output.Plan) (win : U16)
    (o : fictionet_proto_tcp.segment.Outgoing)
    (hno_urg : pl.flags.val.testBit 5 = false)
    (hno_ece : pl.flags.val.testBit 6 = false)
    (hno_cwr : pl.flags.val.testBit 7 = false)
    (h : output.Conn.outgoing iR iM eR eM c pl win = ok o) :
    let syn := pl.flags.val.testBit 1
    let ack := pl.flags.val.testBit 4
    let ecnOn := ecnIsOn c.incarnation.agreed.ecn
    let ecnEn := ecnIsOn c.incarnation.ecn.enabled
    let eceBit :=
      if syn then
        if !ack && ecnEn then true else (ack && ecnOn)
      else ecnOn && c.incarnation.ecn.ece_owed && ack
    let cwrBit :=
      if syn then !ack && ecnEn
      else ecnOn && c.incarnation.ecn.cwr_owed && decide (0 < pl.text.val) &&
        decide (c.incarnation.send.max.val < min (pl.seq.val + pl.text.val) seq.FAR.val) &&
        decide (0 < c.incarnation.send.window.val)
    let urgBit :=
      c.incarnation.send_cold.urgent_active && !syn &&
        decide (c.incarnation.send.una.val ≤ pl.seq.val) &&
        decide (pl.seq.val < c.incarnation.send_cold.urgent.val)
    o.flags.val.testBit 6 = eceBit ∧
    o.flags.val.testBit 7 = cwrBit ∧
    o.flags.val.testBit 5 = urgBit ∧
    o.options.mss = (if syn then some (UScalar.cast .U16 c.incarnation.agreed.receive_mss) else none) ∧
    o.options.window_scale = (if syn && (!ack || scalingIsOn c.incarnation.agreed.scaling)
      then some c.incarnation.agreed.receive_shift else none) ∧
    o.options.sack_permitted = (if syn && (!ack || sackIsOn c.incarnation.agreed.sack)
      then fictionet_proto_tcp.segment.Permitted.Yes else fictionet_proto_tcp.segment.Permitted.No) ∧
    o.options.timestamps.isSome = (stampsIsOn c.incarnation.agreed.stamps ||
      (syn && !ack && TcpLayerUser.connSynTimestampOffer c)) ∧
    (∀ ts, o.options.timestamps = some ts →
      conn.Conn.tx_tsval iR iM eR eM c = ok ts.value ∧
      ts.echo = (if syn && !ack then 0#u32 else c.incarnation.ts_recent)) := by
  have hsyn_ne : ((pl.flags &&& arrive.SYN) != 0#u8) = pl.flags.val.testBit 1 :=
    testBit_and_mask_ne_zero pl.flags arrive.SYN 1 (by simp [arrive.SYN])
  have hack_ne : ((pl.flags &&& arrive.ACK) != 0#u8) = pl.flags.val.testBit 4 :=
    testBit_and_mask_ne_zero pl.flags arrive.ACK 4 (by simp [arrive.ACK])
  have hack_eq0 : decide ((pl.flags &&& arrive.ACK) = 0#u8) = !pl.flags.val.testBit 4 :=
    testBit_and_mask_eq_zero pl.flags arrive.ACK 4 (by simp [arrive.ACK])
  have hece5 : arrive.ECE.val.testBit 5 = false := by unfold arrive.ECE; decide
  have hece6 : arrive.ECE.val.testBit 6 = true := by unfold arrive.ECE; decide
  have hece7 : arrive.ECE.val.testBit 7 = false := by unfold arrive.ECE; decide
  have hcwr5 : arrive.CWR.val.testBit 5 = false := by unfold arrive.CWR; decide
  have hcwr6 : arrive.CWR.val.testBit 6 = false := by unfold arrive.CWR; decide
  have hcwr7 : arrive.CWR.val.testBit 7 = true := by unfold arrive.CWR; decide
  have hurg5 : arrive.URG.val.testBit 5 = true := by unfold arrive.URG; decide
  have hurg6 : arrive.URG.val.testBit 6 = false := by unfold arrive.URG; decide
  have hurg7 : arrive.URG.val.testBit 7 = false := by unfold arrive.URG; decide
  have hsat : (core.num.U64.saturating_add pl.seq pl.text).val =
      min (pl.seq.val + pl.text.val) seq.FAR.val :=
    TcpLayerTopTimersTickRow.u64_sat_add_val pl.seq pl.text
  unfold output.Conn.outgoing at h
  simp only [lift, bind_ok] at h
  obtain ⟨⟨c1, ack⟩, hc1, h⟩ := bind_ok_inv h
  have hc1_eq : c1 = c := by
    split at hc1
    · obtain ⟨_, _, hc1⟩ := bind_ok_inv hc1; exact (Prod.mk.inj (ok_inj hc1)).1.symm
    · exact (Prod.mk.inj (ok_inj hc1)).1.symm
  rw [hc1_eq] at h
  simp only [uncurry_apply_pair, lift, bind_ok] at h
  obtain ⟨⟨e0, ecn_on⟩, he0, h⟩ := bind_ok_inv h
  have he0_eq : e0 = c.incarnation.agreed.ecn ∧ ecn_on = ecnIsOn c.incarnation.agreed.ecn := by
    cases he : c.incarnation.agreed.ecn <;> rw [he] at he0 <;>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj he0) <;> exact ⟨rfl, rfl⟩
  obtain ⟨he0_eq, hecn_on⟩ := he0_eq
  obtain ⟨⟨e1, ecn_en⟩, he1, h⟩ := bind_ok_inv h
  have he1_eq : e1 = c.incarnation.ecn.enabled ∧ ecn_en = ecnIsOn c.incarnation.ecn.enabled := by
    cases he : c.incarnation.ecn.enabled <;> rw [he] at he1 <;>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj he1) <;> exact ⟨rfl, rfl⟩
  obtain ⟨he1_eq, hecn_en⟩ := he1_eq
  simp only [uncurry_apply_pair] at h
  obtain ⟨⟨s0, fl0⟩, hfl0, h⟩ := bind_ok_inv h
  have hfl0_facts : s0 = c.incarnation.send ∧
      fl0.val.testBit 5 = false ∧
      fl0.val.testBit 6 = (if pl.flags.val.testBit 1 then
          if !pl.flags.val.testBit 4 && ecnIsOn c.incarnation.ecn.enabled then true
          else (pl.flags.val.testBit 4 && ecnIsOn c.incarnation.agreed.ecn)
        else ecnIsOn c.incarnation.agreed.ecn && c.incarnation.ecn.ece_owed && pl.flags.val.testBit 4) ∧
      fl0.val.testBit 7 = (if pl.flags.val.testBit 1 then
          !pl.flags.val.testBit 4 && ecnIsOn c.incarnation.ecn.enabled
        else ecnIsOn c.incarnation.agreed.ecn && c.incarnation.ecn.cwr_owed &&
          decide (0 < pl.text.val) &&
          decide (c.incarnation.send.max.val < min (pl.seq.val + pl.text.val) seq.FAR.val) &&
          decide (0 < c.incarnation.send.window.val)) := by
    rw [hsyn_ne, hecn_on, hecn_en] at hfl0
    cases hsyn : pl.flags.val.testBit 1 with
    | true =>
      simp only [hsyn, ↓reduceIte, lift, bind_ok] at hfl0
      obtain ⟨fl', hfl', hfl0⟩ := bind_ok_inv hfl0
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hfl0)
      rw [hack_eq0] at hfl'
      cases h1 : (!pl.flags.val.testBit 4 && ecnIsOn c.incarnation.ecn.enabled) with
      | true =>
        simp only [h1, ↓reduceIte, lift, bind_ok] at hfl'
        obtain rfl := ok_inj hfl'
        refine ⟨rfl, ?_, ?_, ?_⟩ <;>
          simp [UScalar.val_or, Nat.testBit_or, hno_urg, hno_ece, hno_cwr, hece5, hece6, hece7,
            hcwr5, hcwr6, hcwr7]
      | false =>
        simp only [h1, Bool.false_eq_true, ↓reduceIte, lift, bind_ok, hack_ne] at hfl'
        cases h2 : (pl.flags.val.testBit 4 && ecnIsOn c.incarnation.agreed.ecn) with
        | true =>
          simp only [h2, ↓reduceIte] at hfl'
          obtain rfl := ok_inj hfl'
          refine ⟨rfl, ?_, ?_, ?_⟩ <;>
            simp [UScalar.val_or, Nat.testBit_or, hno_urg, hno_ece, hno_cwr, hece5, hece6, hece7]
        | false =>
          simp only [h2, Bool.false_eq_true, ↓reduceIte] at hfl'
          obtain rfl := ok_inj hfl'
          exact ⟨rfl, hno_urg, hno_ece, hno_cwr⟩
    | false =>
      simp only [hsyn, Bool.false_eq_true, ↓reduceIte] at hfl0
      cases hon : ecnIsOn c.incarnation.agreed.ecn with
      | false =>
        simp only [hon, Bool.false_eq_true, ↓reduceIte, Bool.false_and] at hfl0 ⊢
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hfl0)
        exact ⟨rfl, hno_urg, hno_ece, hno_cwr⟩
      | true =>
        simp only [hon, ↓reduceIte, lift, bind_ok, Bool.true_and, hack_ne] at hfl0 ⊢
        obtain ⟨fl_a, hfla, hfl0⟩ := bind_ok_inv hfl0
        have hfla_b : fl_a.val.testBit 5 = false ∧
            fl_a.val.testBit 6 = (c.incarnation.ecn.ece_owed && pl.flags.val.testBit 4) ∧
            fl_a.val.testBit 7 = false := by
          cases hece_c : (c.incarnation.ecn.ece_owed && pl.flags.val.testBit 4) with
          | true =>
            simp only [hece_c, ↓reduceIte] at hfla; obtain rfl := ok_inj hfla
            refine ⟨?_, ?_, ?_⟩ <;>
              simp [UScalar.val_or, Nat.testBit_or, hno_urg, hno_ece, hno_cwr, hece5, hece6, hece7]
          | false =>
            simp only [hece_c, Bool.false_eq_true, ↓reduceIte] at hfla; obtain rfl := ok_inj hfla
            exact ⟨hno_urg, hno_ece, hno_cwr⟩
        obtain ⟨fl_b, hflb, hfl0⟩ := bind_ok_inv hfl0
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hfl0)
        have hcwr_eq :
            (((c.incarnation.ecn.cwr_owed && decide (pl.text > 0#u64)) &&
              decide (core.num.U64.saturating_add pl.seq pl.text > c.incarnation.send.max)) &&
              decide (c.incarnation.send.window > 0#u64)) =
            (c.incarnation.ecn.cwr_owed && decide (0 < pl.text.val) &&
              decide (c.incarnation.send.max.val < min (pl.seq.val + pl.text.val) seq.FAR.val) &&
              decide (0 < c.incarnation.send.window.val)) := by
          have h0 : (0#u64 : U64).val = 0 := rfl
          simp only [TcpLayerTopTimersTickRow.uscalar_gt_iff, hsat, h0]
        rw [hcwr_eq] at hflb
        cases hcwr_c : (c.incarnation.ecn.cwr_owed && decide (0 < pl.text.val) &&
            decide (c.incarnation.send.max.val < min (pl.seq.val + pl.text.val) seq.FAR.val) &&
            decide (0 < c.incarnation.send.window.val)) with
        | true =>
          simp only [hcwr_c, ↓reduceIte] at hflb; obtain rfl := ok_inj hflb
          refine ⟨rfl, ?_, ?_, ?_⟩ <;>
            simp [UScalar.val_or, Nat.testBit_or, hfla_b.1, hfla_b.2.1, hfla_b.2.2, hcwr5, hcwr6, hcwr7]
        | false =>
          simp only [hcwr_c, Bool.false_eq_true, ↓reduceIte] at hflb; obtain rfl := ok_inj hflb
          exact ⟨rfl, hfla_b.1, hfla_b.2.1, hfla_b.2.2⟩
  obtain ⟨hs0_eq, hfl0_5, hfl0_6, hfl0_7⟩ := hfl0_facts
  subst hs0_eq
  simp only [uncurry_apply_pair] at h
  obtain ⟨⟨fl1, urg⟩, hfl1, h⟩ := bind_ok_inv h
  have hurg_cond :
      (((c.incarnation.send_cold.urgent_active && decide (¬ ((pl.flags &&& arrive.SYN) != 0#u8) = true)) &&
        decide (pl.seq >= c.incarnation.send.una)) &&
        decide (c.incarnation.send_cold.urgent > pl.seq)) =
      (c.incarnation.send_cold.urgent_active && !pl.flags.val.testBit 1 &&
        decide (c.incarnation.send.una.val ≤ pl.seq.val) &&
        decide (pl.seq.val < c.incarnation.send_cold.urgent.val)) := by
    rw [hsyn_ne]
    simp only [Bool.not_eq_true, decide_eq_decide, TcpLayerTopTimersTickRow.uscalar_ge_iff,
      TcpLayerTopTimersTickRow.uscalar_gt_iff]
    cases pl.flags.val.testBit 1 <;> simp
  have hfl1_b : fl1.val.testBit 5 =
        (c.incarnation.send_cold.urgent_active && !pl.flags.val.testBit 1 &&
          decide (c.incarnation.send.una.val ≤ pl.seq.val) &&
          decide (pl.seq.val < c.incarnation.send_cold.urgent.val)) ∧
      fl1.val.testBit 6 = fl0.val.testBit 6 ∧
      fl1.val.testBit 7 = fl0.val.testBit 7 := by
    rw [hurg_cond] at hfl1
    cases hu : (c.incarnation.send_cold.urgent_active && !pl.flags.val.testBit 1 &&
        decide (c.incarnation.send.una.val ≤ pl.seq.val) &&
        decide (pl.seq.val < c.incarnation.send_cold.urgent.val)) with
    | true =>
      simp only [hu, ↓reduceIte, lift, bind_ok] at hfl1
      obtain ⟨_, _, hfl1⟩ := bind_ok_inv hfl1
      obtain ⟨_, _, hfl1⟩ := bind_ok_inv hfl1
      obtain ⟨rfl, _⟩ := Prod.mk.inj (ok_inj hfl1)
      refine ⟨?_, ?_, ?_⟩ <;>
        simp [UScalar.val_or, Nat.testBit_or, hfl0_5, hurg5, hurg6, hurg7]
    | false =>
      simp only [hu, Bool.false_eq_true, ↓reduceIte] at hfl1
      obtain ⟨rfl, _⟩ := Prod.mk.inj (ok_inj hfl1)
      exact ⟨hfl0_5, rfl, rfl⟩
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  have hc_rest : { c with incarnation := { c.incarnation with
      agreed := { c.incarnation.agreed with ecn := e0 },
      send := c.incarnation.send,
      ecn := { c.incarnation.ecn with enabled := e1 } } } = c := by
    rw [he0_eq, he1_eq]
  rw [hc_rest] at h
  obtain ⟨opts, hopts, h⟩ := bind_ok_inv h
  obtain rfl := ok_inj h
  obtain ⟨hmss, hws, hsp, hts_some, hts_val⟩ := options_wire_facts iR iM eR eM c pl.flags _ opts hopts
  refine ⟨hfl1_b.2.1.trans hfl0_6, hfl1_b.2.2.trans hfl0_7, hfl1_b.1,
    hmss, hws, hsp, hts_some, hts_val⟩

private theorem seg_mssValues_of_opts (seg : Segment) (s : fictionet_proto_tcp.segment.Summary)
    (h : seg.options = TcpSegmentRfc.optsOf s) :
    seg.mssValues = match s.mss with | some m => [m.val] | none => [] := by
  unfold Segment.mssValues; rw [h]; unfold TcpSegmentRfc.optsOf
  cases s.mss <;> cases s.window_scale <;> cases s.timestamps <;> cases s.sack_permitted <;>
    (by_cases hlen : 0 < s.sack_len.val <;> simp [hlen, TcpSegmentRfc.u16_toNat])

private theorem seg_wsValues_of_opts (seg : Segment) (s : fictionet_proto_tcp.segment.Summary)
    (h : seg.options = TcpSegmentRfc.optsOf s) :
    seg.wsValues = match s.window_scale with | some c => [c.val] | none => [] := by
  unfold Segment.wsValues; rw [h]; unfold TcpSegmentRfc.optsOf
  cases s.mss <;> cases s.window_scale <;> cases s.timestamps <;> cases s.sack_permitted <;>
    (by_cases hlen : 0 < s.sack_len.val <;> simp [hlen, TcpSegmentRfc.toNat_ofNat_u8])

private theorem seg_tsValues_of_opts (seg : Segment) (s : fictionet_proto_tcp.segment.Summary)
    (h : seg.options = TcpSegmentRfc.optsOf s) :
    seg.tsValues = match s.timestamps with
      | some t => [(UInt32.ofNat t.value.val, UInt32.ofNat t.echo.val)]
      | none => [] := by
  unfold Segment.tsValues; rw [h]; unfold TcpSegmentRfc.optsOf
  cases s.mss <;> cases s.window_scale <;> cases s.timestamps <;> cases s.sack_permitted <;>
    (by_cases hlen : 0 < s.sack_len.val <;> simp [hlen])

private theorem seg_hasSackPermitted_of_opts (seg : Segment) (s : fictionet_proto_tcp.segment.Summary)
    (h : seg.options = TcpSegmentRfc.optsOf s) :
    seg.hasSackPermitted = match s.sack_permitted with | .Yes => true | .No => false := by
  unfold Segment.hasSackPermitted; rw [h]; unfold TcpSegmentRfc.optsOf
  cases s.mss <;> cases s.window_scale <;> cases s.timestamps <;> cases s.sack_permitted <;>
    (by_cases hlen : 0 < s.sack_len.val <;> simp [hlen])

private theorem finish_write_segOf_eq {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (b : output.Built) (o : fictionet_proto_tcp.segment.Outgoing)
    (out out' s1 s2 : Slice U8) (back : Slice U8 → Slice U8) (text : Usize)
    (sum : fictionet_codec.checksum.Internet)
    (hol : out.length = b.header.val + text.val)
    (htv : text.val = b.plan.text.val % 2 ^ System.Platform.numBits)
    (hsz : b.plan.text.val % 2 ^ System.Platform.numBits + 8 ≤ Usize.max)
    (hs1l : s1.length = b.header.val)
    (hback : ∀ s', (back s').val = out.val.setSlice! 0 s'.val)
    (hhl : TcpSegmentRfc.HlOut c.ends.network o 0 text.val (some (Slice.len s1)))
    (hs2v : s2.val = TcpSegmentRfc.hdrR o [] s1.length)
    (hsum : CodecMeaning.Holds sum
      (TcpSegmentRfc.pseudoBytes c.ends.network (s1.length + text.val) ++ s2.val))
    (h : (do
      let (out1, sum1) ←
        if text > 0#usize then do
          let i5 ← seq.sub0 b.plan.seq c.incarnation.send.una
          let (s4, index_mut_back1) ←
            core.slice.index.Slice.index_mut
              (core.slice.index.SliceIndexRangeFromUsizeSlice U8) (back s2)
              { start := b.header }
          let (s5, s6) ← output.Conn.copy_text iR iM eR eM c sum (UScalar.cast .Usize i5) s4
          ok (index_mut_back1 s6, s5)
        else ok (back s2, sum)
      let (s4, index_mut_back1) ←
        core.slice.index.Slice.index_mut
          (core.slice.index.SliceIndexRangeToUsizeSlice U8) out1
          { «end» := b.header }
      let s5 ← fictionet_proto_tcp.segment.seal s4 sum1
      ok (true, index_mut_back1 s5)) = ok (true, out')) :
    ∃ (pay : List U8),
      Encodes (rowNet c.ends.network)
        (WireRoundTrip.sent (rowNet c.ends.network) (TcpSegmentRfc.segOf o [] pay))
        (tcpOcts out'.val) := by
  have hs2l : s2.val.length = b.header.val := by
    rw [hs2v, TcpLayerSegmentOut.hdrR_length _ _ _ (by
      simp only [TcpSegmentRfc.HlOut, Slice.len_val] at hhl
      simp only [List.length_nil]; omega)]
    exact hs1l
  have hout1_base : (back s2).val = s2.val ++ out.val.drop b.header.val := by
    rw [hback]; unfold List.setSlice!
    simp only [List.take_zero, List.nil_append, Nat.zero_add]
    rw [show min s2.val.length (out.val.length - 0) = b.header.val by
      simp only [Slice.length] at hol; omega, List.take_of_length_le (by omega)]
  obtain ⟨⟨out1, sum1⟩, hmid, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  have hmid_facts : ∃ (s4 : Slice U8),
      out1.val = s2.val ++ s4.val ∧ s4.val.length = text.val ∧
      sum1 = s4.val.foldl CodecMeaning.ibyte sum := by
    split at hmid
    · obtain ⟨i2, hi2, hmid⟩ := bind_ok_inv hmid
      obtain ⟨⟨s3, back1⟩, hs3, hmid⟩ := bind_ok_inv hmid
      obtain ⟨⟨s3', back1'⟩, hs3', hs3v, _, hback1⟩ := ok_of_spec
        (core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut.step_spec { start := b.header }
          (back s2) (by show b.header.val ≤ (back s2).val.length; rw [hout1_base]; simp; omega))
      rw [Slice.index_mut_SliceIndexRangeFromUsizeSliceInst, hs3'] at hs3
      obtain ⟨e3, e4⟩ := Prod.mk.inj (ok_inj hs3); subst e3 e4
      obtain ⟨⟨sum1', s4⟩, hct, hmid⟩ := bind_ok_inv hmid
      obtain ⟨e5, e6⟩ := Prod.mk.inj (ok_inj hmid); subst e5 e6
      have hs3val : s3'.val = out.val.drop b.header.val := by
        have : s3'.val = (back s2).val.drop b.header.val := hs3v
        rw [this, hout1_base, List.drop_left' hs2l]
      have hs3len : s3'.length = text.val := by
        show s3'.val.length = _; rw [hs3val, List.length_drop]; simp only [Slice.length] at hol; omega
      obtain ⟨_, _, _, hs4l, hsum1⟩ :=
        TcpLayerSegmentOut.copy_text_facts iR iM eR eM _ _ _ _ _ _
          (by rw [hs3len, htv]; exact hsz) hct
      have hs4len : s4.val.length = text.val := by rw [hs4l, hs3len]
      have hback1' : ∀ s', (back1' s').val = (back s2).val.setSlice! b.header.val s'.val := hback1
      have hout2 : (back1' s4).val = s2.val ++ s4.val := by
        rw [hback1', hout1_base,
          CodecMeaning.setSlice_eq _ _ _ (by simp; simp only [Slice.length] at hol; omega),
          List.take_left' hs2l,
          List.drop_eq_nil_of_le (by simp; simp only [Slice.length] at hol; omega),
          List.append_nil]
      exact ⟨s4, hout2, hs4len, hsum1⟩
    · rename_i hle0
      have ht0 : text.val = 0 := by
        have := mt (TcpLayerArrive.uscalar_lt_iff 0#usize text).mpr hle0
        change ¬ 0 < text.val at this; omega
      obtain ⟨e1, e2⟩ := Prod.mk.inj (ok_inj hmid); subst e1 e2
      have hdrop0 : out.val.drop b.header.val = [] :=
        List.drop_eq_nil_of_le (by simp only [Slice.length] at hol; omega)
      refine ⟨(Std.Array.empty U8).to_slice, ?_, ?_, ?_⟩
      · rw [hout1_base, hdrop0]; simp [Std.Array.empty]
      · simp [Std.Array.empty, ht0]
      · simp [Std.Array.empty]
  obtain ⟨s4, hout2, hs4len, hsum1⟩ := hmid_facts
  obtain ⟨⟨s5, back2⟩, hs5, h⟩ := bind_ok_inv h
  obtain ⟨⟨s5', back2'⟩, hs5', hs5v, _, hback2⟩ := ok_of_spec
    (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec { «end» := b.header }
      out1 (by show b.header.val ≤ out1.val.length; rw [hout2]; simp; omega))
  rw [Slice.index_mut_SliceIndexRangeToUsizeSliceInst, hs5'] at hs5
  obtain ⟨e5, e6⟩ := Prod.mk.inj (ok_inj hs5); subst e5 e6
  have hs52 : s5' = s2 := by
    apply Slice.ext
    have : s5'.val = out1.val.slice 0 b.header.val := hs5v
    rw [this, hout2, List.slice]; simp only [List.drop_zero, Nat.sub_zero]
    rw [List.take_left' hs2l]
  obtain ⟨s6, hs6, h⟩ := bind_ok_inv h
  rw [hs52] at hs6
  have hs6l : s6.val.length = b.header.val := by
    have := TcpLayerSegmentOut.seal_length _ _ _ (by
      show 18 ≤ s2.val.length; rw [hs2l]
      simp only [TcpSegmentRfc.HlOut, Slice.len_val] at hhl; omega) hs6
    exact this.trans hs2l
  obtain ⟨-, rfl⟩ := Prod.mk.inj (ok_inj h)
  have hback2' : ∀ s', (back2' s').val = out1.val.setSlice! 0 s'.val := hback2
  have hout3 : (back2' s6).val = s6.val ++ s4.val := by
    rw [hback2', hout2]; unfold List.setSlice!
    simp only [List.take_zero, List.nil_append, Nat.zero_add, List.length_append]
    rw [show min s6.val.length (s2.val.length + s4.val.length - 0) = b.header.val by omega,
      List.take_of_length_le (by omega), List.drop_left' hs2l]
  have hh3 := CodecMeaning.holds_foldl s4.val _ _ hsum
  rw [← hsum1] at hh3
  obtain ⟨csum, hcsum_ok, hcsum_val⟩ := ok_of_spec (CodecMeaning.value_holds _ _ hh3)
  have h16 : (16#usize : Usize).val = 16 := rfl
  have hbh20 : 20 ≤ b.header.val := by
    have hlen := hhl.2.2.1
    rw [Slice.len_val] at hlen
    have hs1v : s1.val.length = b.header.val := hs1l
    omega
  obtain ⟨sealed, hseal_ok, hseal_val⟩ := ok_of_spec
    (TcpSegmentRfc.put16_spec s2 16#usize csum (by
      show (16#usize : Usize).val + 2 ≤ s2.val.length
      rw [h16, hs2l]; omega))
  have hseal_eq : fictionet_proto_tcp.segment.seal s2 sum1 = ok sealed := by
    unfold fictionet_proto_tcp.segment.seal; rw [hcsum_ok, bind_ok]; exact hseal_ok
  rw [hs6] at hseal_eq; obtain rfl := ok_inj hseal_eq
  have hhl' := hhl
  simp only [TcpSegmentRfc.HlOut, Slice.len_val] at hhl'
  obtain ⟨hs_sack, hL_opt, hlen_opt, hmax_opt⟩ := hhl'
  have hnet_eq : TcpSegmentRfc.netOf c.ends.network = rowNet c.ends.network := by
    cases c.ends.network <;> rfl
  have henc : tcpOcts (s6.val ++ s4.val) =
      WireRoundTrip.encode (rowNet c.ends.network) (TcpSegmentRfc.segOf o [] s4.val) := by
    have hx0 : TcpSegmentRfc.tb ([] : List U8) = WireRoundTrip.optionBytes [] := rfl
    change TcpSegmentRfc.tb (s6.val ++ s4.val) = _
    rw [← hnet_eq, hseal_val, hcsum_val, hs2v, h16, ← hs4len]
    unfold TcpSegmentRfc.hdrR
    exact TcpSegmentRfc.encode_eq c.ends.network o [] [] s4.val hx0 hs_sack (by simpa using hL_opt)
      s1.length (by simpa using hlen_opt)
  refine ⟨s4.val, ?_⟩
  rw [hout3, henc]
  have hal := TcpSegmentRfc.area_length o [] [] rfl hs_sack
  simp only [List.append_nil, List.length_nil] at hal
  apply WireRoundTrip.encode_encodes
  · refine ⟨?_, ?_⟩
    · intro x hxm
      simp only [TcpSegmentRfc.segOf, List.append_nil] at hxm
      exact TcpSegmentRfc.optsOf_encodable _ hs_sack x hxm
    · simp only [TcpSegmentRfc.segOf, List.append_nil]; rw [hal]; omega
  · simp only [TcpSegmentRfc.segOf, List.append_nil, TcpSegmentRfc.tb_length, fixedHeaderLen]
    rw [hal, hs4len, ← hnet_eq]
    exact Nat.le_trans (by omega) hmax_opt

/-- **Complete wire-level option & flag readback** from `output.Conn.write` + `Encodes`
(covering BOTH the full-header path and the fast established path via `ColdMaskSound`). -/
theorem write_wire_facts {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (b : output.Built) (len : Usize) (out out' : Slice U8)
    (seg : Segment)
    (ready : PreparedRowReady iR iM eR eM c b len)
    (hspan : TcpLayerSegmentFin.PlanTextSpan c b.plan)
    (hno_urg : b.plan.flags.val.testBit 5 = false)
    (hno_ece : b.plan.flags.val.testBit 6 = false)
    (hno_cwr : b.plan.flags.val.testBit 7 = false)
    (hwr : output.Conn.write iR iM eR eM c b out = ok (true, out'))
    (hencs : Encodes (rowNet c.ends.network) seg (tcpOcts out'.val)) :
    let syn := b.plan.flags.val.testBit 1
    let ack := b.plan.flags.val.testBit 4
    let ecnOn := ecnIsOn c.incarnation.agreed.ecn
    let ecnEn := ecnIsOn c.incarnation.ecn.enabled
    seg.mssValues = (if syn then [(UScalar.cast .U16 c.incarnation.agreed.receive_mss).val] else []) ∧
    seg.wsValues = (if syn && (!ack || scalingIsOn c.incarnation.agreed.scaling)
      then [c.incarnation.agreed.receive_shift.val] else []) ∧
    seg.hasSackPermitted = (syn && (!ack || sackIsOn c.incarnation.agreed.sack)) ∧
    (!seg.tsValues.isEmpty) = (stampsIsOn c.incarnation.agreed.stamps ||
      (syn && !ack && TcpLayerUser.connSynTimestampOffer c)) ∧
    (∀ q ∈ seg.tsValues,
      (∃ tv, conn.Conn.tx_tsval iR iM eR eM c = ok tv ∧ q.1 = UInt32.ofNat tv.val) ∧
      q.2 = (if syn && !ack then 0 else UInt32.ofNat c.incarnation.ts_recent.val)) ∧
    seg.header.flags.ece = (if syn then
        if !ack && ecnEn then true else (ack && ecnOn)
      else ecnOn && c.incarnation.ecn.ece_owed && ack) ∧
    seg.header.flags.cwr = (if syn then !ack && ecnEn
      else ecnOn && c.incarnation.ecn.cwr_owed && decide (0 < b.plan.text.val) &&
        decide (c.incarnation.send.max.val < min (b.plan.seq.val + b.plan.text.val) seq.FAR.val) &&
        decide (0 < c.incarnation.send.window.val)) ∧
    seg.header.flags.urg = (c.incarnation.send_cold.urgent_active && !syn &&
      decide (c.incarnation.send.una.val ≤ b.plan.seq.val) &&
      decide (b.plan.seq.val < c.incarnation.send_cold.urgent.val)) := by
  have htxt_le : b.plan.text.val ≤ 65535 := by
    obtain ⟨_, htot_le, _, _, _⟩ :=
      TcpLayerTopTimersBurstHost.build_header_and_len iR iM eR eM c b.plan b
        ready.cold_tx_sound ready.tx_ok ready.built_ok
    by_cases h0 : b.plan.text.val = 0
    · omega
    · have hp := Nat.pos_of_ne_zero h0
      have htv : (UScalar.cast .Usize b.plan.text).val = b.plan.text.val := by
        rw [UScalar.cast_val_eq]
        have h1 := (hspan hp).1; have h2 := (hspan hp).2.1
        have h3 : c.send_buffer.len.val < 2 ^ UScalarTy.Usize.numBits := c.send_buffer.len.hBounds
        exact Nat.mod_eq_of_lt (by omega)
      rw [htv] at htot_le; omega
  have hpow : 4294967296 ≤ 2 ^ System.Platform.numBits := by
    rcases System.Platform.numBits_eq with e | e <;> rw [e] <;> norm_num
  have hmax_u : 4294967295 ≤ Usize.max := by
    rw [Usize.max_def]; rcases System.Platform.numBits_eq with e | e <;> simp [Usize.numBits, e]
  have hsz : b.plan.text.val % 2 ^ System.Platform.numBits + 8 ≤ Usize.max := by
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  have h := hwr
  unfold output.Conn.write at h
  simp only [lift, bind_ok] at h
  have htv : (UScalar.cast UScalarTy.Usize b.plan.text).val =
      b.plan.text.val % 2 ^ System.Platform.numBits := by rw [UScalar.cast_val_eq]; rfl
  generalize UScalar.cast UScalarTy.Usize b.plan.text = text at h htv
  obtain ⟨i1, hi1, h⟩ := bind_ok_inv h
  have hi1v := add_ok _ _ _ hi1
  split at h
  · simp at h
  rename_i hne
  have hol : out.length = b.header.val + text.val := by
    have : (↑out : List U8).length = i1.val := by simpa using hne
    show out.val.length = _; rw [this, hi1v]
  obtain ⟨nf, hnf, h⟩ := bind_ok_inv h
  split at h
  · -- Full-header path (`begin_syn` -> `outgoing` -> `segment.begin`).
    obtain ⟨⟨s1, back⟩, hs1, h⟩ := bind_ok_inv h
    obtain ⟨⟨s1', back'⟩, hs1', _, hs1l, hback⟩ := ok_of_spec
      (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec { «end» := b.header } out
        (by show b.header.val ≤ out.length; omega))
    rw [Slice.index_mut_SliceIndexRangeToUsizeSliceInst, hs1'] at hs1
    obtain ⟨e1, e2⟩ := Prod.mk.inj (ok_inj hs1); subst e1 e2
    obtain ⟨⟨osum, s2⟩, hbeg, h⟩ := bind_ok_inv h
    simp only [uncurry_apply_pair] at h
    split at h
    · simp at h
    rename_i sum
    unfold output.Conn.begin_syn at hbeg
    obtain ⟨o, ho, hbeg⟩ := bind_ok_inv hbeg
    simp only [lift, bind_ok] at hbeg
    have hemp : ((Std.Array.empty U8).to_slice).val = [] := by simp [Std.Array.empty]
    obtain ⟨r0, hr0, hp0⟩ := ok_of_spec (TcpSegmentRfc.begin_spec c.ends.network o
      (Std.Array.empty U8).to_slice s1' text)
    rw [hbeg] at hr0; obtain rfl := ok_inj hr0
    simp only [hemp] at hp0; obtain ⟨hhl, hs2v, hhs⟩ := hp0
    obtain ⟨pay, hencs_s⟩ := finish_write_segOf_eq iR iM eR eM c b o out out' s1' s2 back' text sum
      hol htv hsz hs1l hback hhl hs2v hhs h
    have hseg_eq : seg = WireRoundTrip.sent (rowNet c.ends.network) (TcpSegmentRfc.segOf o [] pay) :=
      Except.ok.inj (hencs.1.symm.trans hencs_s.1)
    subst hseg_eq
    obtain ⟨hece, hcwr, hurg, hmss, hws, hsp, hts_some, hts_val⟩ :=
      outgoing_wire_facts iR iM eR eM c b.plan b.window o hno_urg hno_ece hno_cwr ho
    have hopt_eq : (WireRoundTrip.sent (rowNet c.ends.network) (TcpSegmentRfc.segOf o [] pay)).options =
        TcpSegmentRfc.optsOf o.options := by
      simp [WireRoundTrip.sent, TcpSegmentRfc.segOf]
    have hfl_eq : (WireRoundTrip.sent (rowNet c.ends.network) (TcpSegmentRfc.segOf o [] pay)).header.flags =
        Flags.ofNat o.flags.val := rfl
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [seg_mssValues_of_opts _ _ hopt_eq, hmss]
      cases b.plan.flags.val.testBit 1 <;> rfl
    · rw [seg_wsValues_of_opts _ _ hopt_eq, hws]
      cases (b.plan.flags.val.testBit 1 && (!b.plan.flags.val.testBit 4 || scalingIsOn c.incarnation.agreed.scaling)) <;> rfl
    · rw [seg_hasSackPermitted_of_opts _ _ hopt_eq, hsp]
      cases (b.plan.flags.val.testBit 1 && (!b.plan.flags.val.testBit 4 || sackIsOn c.incarnation.agreed.sack)) <;> rfl
    · rw [seg_tsValues_of_opts _ _ hopt_eq]
      cases ht : o.options.timestamps <;> rw [ht] at hts_some <;> simp [← hts_some]
    · intro q hq
      rw [seg_tsValues_of_opts _ _ hopt_eq] at hq
      cases ht : o.options.timestamps with
      | none => rw [ht] at hq; cases hq
      | some ts =>
        rw [ht] at hq; simp only [List.mem_singleton] at hq; subst hq
        obtain ⟨htv_ok, hec_eq⟩ := hts_val ts ht
        refine ⟨⟨ts.value, htv_ok, rfl⟩, ?_⟩
        rw [hec_eq]; cases (b.plan.flags.val.testBit 1 && !b.plan.flags.val.testBit 4) <;> rfl
    · rw [hfl_eq]; exact hece
    · rw [hfl_eq]; exact hcwr
    · rw [hfl_eq]; exact hurg
  · -- Fast established path (`needs_full_header = false` → `SYN = 0` and `cold_mask &&& COLD_TX = 0`).
    rename_i hfast
    have hnf_f : nf = false := Bool.eq_false_iff.mpr hfast
    unfold output.Conn.needs_full_header at hnf
    simp only [lift, bind_ok] at hnf
    have hor_f : ((b.plan.flags &&& arrive.SYN != 0#u8) || (c.incarnation.cold_mask &&& conn.COLD_TX != 0#u8)) = false :=
      (ok_inj hnf).trans hnf_f
    have hsyn_f : b.plan.flags.val.testBit 1 = false := by
      have h1 := (Bool.or_eq_false_iff.mp hor_f).1
      rwa [testBit_and_mask_ne_zero b.plan.flags arrive.SYN 1 (by simp [arrive.SYN])] at h1
    have hcm0 : (c.cold_mask.val &&& conn.COLD_TX.val) = 0 := by
      have h2 := (Bool.or_eq_false_iff.mp hor_f).2
      have heq := bne_eq_false_iff_eq.mp h2
      have hv := congrArg UScalar.val heq
      rwa [UScalar.val_and] at hv
    have hcold_f : coldTx c = false := by
      by_contra hne_c
      exact ready.cold_tx_sound (Bool.eq_true_of_not_eq_false hne_c) hcm0
    have hece_f : c.incarnation.ecn.ece_owed = false := by
      unfold coldTx at hcold_f; simp only [Bool.or_eq_false_iff] at hcold_f; exact hcold_f.1.1.1.1.1.1.1.2
    have hcwr_f : c.incarnation.ecn.cwr_owed = false := by
      unfold coldTx at hcold_f; simp only [Bool.or_eq_false_iff] at hcold_f; exact hcold_f.1.1.1.1.1.1.2
    have hurg_f : c.incarnation.send_cold.urgent_active = false := by
      unfold coldTx at hcold_f; simp only [Bool.or_eq_false_iff] at hcold_f; exact hcold_f.1.1.1.1.1.2
    obtain ⟨⟨c1, ack⟩, hack, h⟩ := bind_ok_inv h
    have hc1_eq : c1 = c := by
      split at hack
      · obtain ⟨_, _, hack⟩ := bind_ok_inv hack; exact (Prod.mk.inj (ok_inj hack)).1.symm
      · exact (Prod.mk.inj (ok_inj hack)).1.symm
    rw [hc1_eq] at h
    obtain ⟨⟨st0, b_st⟩, hstb, h⟩ := bind_ok_inv h
    have hst_eq : st0 = c.incarnation.agreed.stamps ∧ b_st = stampsIsOn c.incarnation.agreed.stamps := by
      cases hs : c.incarnation.agreed.stamps <;> rw [hs] at hstb <;>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hstb) <;> exact ⟨rfl, rfl⟩
    obtain ⟨hst0_eq, hbst_eq⟩ := hst_eq
    have hc_st : { c with incarnation := { c.incarnation with agreed := { c.incarnation.agreed with stamps := st0 } } } = c := by
      rw [hst0_eq]
    simp only [uncurry_apply_pair, hc_st] at h
    obtain ⟨timestamps, hts_step, h⟩ := bind_ok_inv h
    have hts_facts : timestamps.isSome = stampsIsOn c.incarnation.agreed.stamps ∧
        ∀ p, timestamps = some p → conn.Conn.tx_tsval iR iM eR eM c = ok p.1 ∧ p.2 = c.incarnation.ts_recent := by
      rw [hbst_eq] at hts_step
      cases hs : c.incarnation.agreed.stamps with
      | On =>
        simp only [hs, stampsIsOn, ↓reduceIte] at hts_step
        obtain ⟨tv, htv, hts_step⟩ := bind_ok_inv hts_step
        obtain rfl := ok_inj hts_step
        exact ⟨rfl, fun p hp => by obtain rfl := Option.some.inj hp; exact ⟨htv, rfl⟩⟩
      | Off =>
        simp only [hs, stampsIsOn, Bool.false_eq_true, ↓reduceIte] at hts_step
        obtain rfl := ok_inj hts_step
        exact ⟨rfl, fun _ hp => by cases hp⟩
    obtain ⟨sq, _, h⟩ := bind_ok_inv h
    obtain ⟨⟨s1, back⟩, hs1, h⟩ := bind_ok_inv h
    obtain ⟨⟨s1', back'⟩, hs1', _, hs1l, hback⟩ := ok_of_spec
      (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec { «end» := b.header } out
        (by show b.header.val ≤ out.length; omega))
    rw [Slice.index_mut_SliceIndexRangeToUsizeSliceInst, hs1'] at hs1
    obtain ⟨e1, e2⟩ := Prod.mk.inj (ok_inj hs1); subst e1 e2
    obtain ⟨⟨osum, s2⟩, hbeg, h⟩ := bind_ok_inv h
    simp only [uncurry_apply_pair] at h
    split at h
    · simp at h
    rename_i sum
    obtain ⟨pc, hpc, hbs⟩ := ready.tx_ok.1
    obtain ⟨hhl, hs2v, hhs⟩ := TcpLayerSegmentOut.begin_established_spec
      c.ends.network c.tx_base_sum pc c.tx_max_len
      c.ends.local_port c.ends.remote_port sq ack b.plan.flags b.window timestamps s1' text sum s2
      hpc hbs ready.tx_ok.2 hbeg
    obtain ⟨pay, hencs_s⟩ := finish_write_segOf_eq iR iM eR eM c b _ out out' s1' s2 back' text sum
      hol htv hsz hs1l hback hhl hs2v hhs h
    have hseg_eq : seg = WireRoundTrip.sent (rowNet c.ends.network) (TcpSegmentRfc.segOf _ [] pay) :=
      Except.ok.inj (hencs.1.symm.trans hencs_s.1)
    subst hseg_eq
    have hopt_eq : (WireRoundTrip.sent (rowNet c.ends.network)
        (TcpSegmentRfc.segOf
          { source_port := c.ends.local_port, destination_port := c.ends.remote_port,
            sequence := sq, acknowledgment := ack, flags := b.plan.flags,
            window := b.window, urgent := 0#u16, options := TcpLayerSegmentOut.estSummary timestamps }
          [] pay)).options = TcpSegmentRfc.optsOf (TcpLayerSegmentOut.estSummary timestamps) := by
      simp [WireRoundTrip.sent, TcpSegmentRfc.segOf]
    have hfl_eq : (WireRoundTrip.sent (rowNet c.ends.network)
        (TcpSegmentRfc.segOf
          { source_port := c.ends.local_port, destination_port := c.ends.remote_port,
            sequence := sq, acknowledgment := ack, flags := b.plan.flags,
            window := b.window, urgent := 0#u16, options := TcpLayerSegmentOut.estSummary timestamps }
          [] pay)).header.flags = Flags.ofNat b.plan.flags.val := rfl
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [seg_mssValues_of_opts _ _ hopt_eq, hsyn_f]
      cases timestamps <;> rfl
    · rw [seg_wsValues_of_opts _ _ hopt_eq, hsyn_f]
      cases timestamps <;> rfl
    · rw [seg_hasSackPermitted_of_opts _ _ hopt_eq, hsyn_f]
      cases timestamps <;> rfl
    · rw [seg_tsValues_of_opts _ _ hopt_eq, hsyn_f]
      cases ht : timestamps with
      | none => rw [ht] at hts_facts; simp [← hts_facts.1, TcpLayerSegmentOut.estSummary]
      | some p => rw [ht] at hts_facts; simp [← hts_facts.1, TcpLayerSegmentOut.estSummary]
    · intro q hq
      rw [seg_tsValues_of_opts _ _ hopt_eq] at hq
      cases ht : timestamps with
      | none => rw [ht] at hq; simp [TcpLayerSegmentOut.estSummary] at hq
      | some p =>
        rw [ht] at hq; simp [TcpLayerSegmentOut.estSummary] at hq
        rw [hq]
        obtain ⟨htv_ok, hec_eq⟩ := hts_facts.2 p ht
        rw [hsyn_f, hec_eq]
        exact ⟨⟨p.1, htv_ok, rfl⟩, rfl⟩
    · rw [hfl_eq, hsyn_f, hece_f]; simp [Flags.ofNat, hno_ece]
    · rw [hfl_eq, hsyn_f, hcwr_f]; simp [Flags.ofNat, hno_cwr]
    · rw [hfl_eq, hsyn_f, hurg_f]; simp [Flags.ofNat, hno_urg]

/-- **100% unconditional `RowMatchesInc.syn_sent_syns` discharge** across `Layer.emit`
(all 5 clauses: `wsValues`, `tsValues`, `isEcnSetup`, `isNonEcnSetup`, and `window` via
`emit_syn_window`). -/
theorem syn_sent_syns_after_emit {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row row' : conn.Conn Bf Rn}
    {inc : Inc Msg} {b : output.Built} {len : Usize} {out out' : Slice U8}
    {tx : Tx} {more : SendMore}
    (hrm0 : RowMatchesInc lwB lwE l nm row inc)
    (hcore : SentCorePreserved row row')
    (ready : PreparedRowReady bR bM eR eM row b len)
    (hspan : TcpLayerSegmentFin.PlanTextSpan row b.plan)
    (hbuf : ∃ st, bR.as_ref row.send_buffer.storage = ok st)
    (hring : RingWf lwB row.recv_buffer)
    (hempty : row.state = .SynSent → row.recv_buffer.len.val = 0)
    (hedge0 : row.state = .SynSent → row.recv.next = seq.CYCLE ∧ row.recv.edge = row.recv.next)
    (hstamps_off : row.state = .SynSent → row.agreed.stamps = .Off)
    (hno_ack_synSent : row.state = .SynSent → b.plan.flags.val.testBit 4 = false)
    (hsyn_bit : tx.seg.header.flags.syn = b.plan.flags.val.testBit 1)
    (hack_bit : tx.seg.header.flags.ack = b.plan.flags.val.testBit 4)
    (hno_urg : b.plan.flags.val.testBit 5 = false)
    (hno_ece : b.plan.flags.val.testBit 6 = false)
    (hno_cwr : b.plan.flags.val.testBit 7 = false)
    (hwr : output.Conn.write bR bM eR eM row b out = ok (true, out'))
    (hencs : Encodes (rowNet row.ends.network) tx.seg (tcpOcts out'.val))
    (hoffer_eq : TcpLayerUser.connSynTimestampOffer row' = TcpLayerUser.connSynTimestampOffer row) :
    let inc2 := Inc.appendOwn inc [.entry (.sent tx more)]
    row'.state = .SynSent →
      ∀ s ∈ ourSyns inc2.proto,
        s.wsValues = [row'.agreed.receive_shift.val] ∧
        (!s.tsValues.isEmpty) = TcpLayerUser.connSynTimestampOffer row' ∧
        s.isEcnSetup = (match row'.ecn.enabled with | .On => true | .Off => false) ∧
        s.isNonEcnSetup = (match row'.ecn.enabled with | .Off => true | .On => false) ∧
        s.header.window.toNat = min (lwB.view row'.recv_buffer.storage).length 65535 ∧
        s.hasSackPermitted = true := by
  intro inc2 hss'
  have hss0 : row.state = .SynSent := by
    have h : row'.incarnation.state = .SynSent := hss'
    rcases hcore.state_step with e | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩
    · exact e.symm.trans h
    · rw [e] at h; cases h
    · rw [e] at h; cases h
    · rw [e] at h; cases h
  have hproto2 : inc2.proto = inc.proto ++ [.sent tx] := by rw [appendOwn_proto]; rfl
  rw [hproto2, TcpLayerTopTimersSendRfc.ourSyns_snoc_sent]
  have heq_shift : row'.agreed.receive_shift = row.agreed.receive_shift := by
    show row'.incarnation.agreed.receive_shift = row.incarnation.agreed.receive_shift
    rw [hcore.agreed_eq]
  have heq_en : row'.ecn.enabled = row.ecn.enabled := by
    show row'.incarnation.ecn.enabled = row.incarnation.ecn.enabled
    exact hcore.ecn_enabled_eq
  have heq_rb : row'.recv_buffer = row.recv_buffer := hcore.recv_buffer_eq
  intro s hs
  rw [List.mem_append] at hs
  rcases hs with hold | hnew
  · rw [heq_shift, hoffer_eq, heq_en, heq_rb]
    exact hrm0.syn_sent_syns hss0 s hold
  · cases hisSyn : tx.seg.isSyn with
    | false => rw [hisSyn] at hnew; simp at hnew
    | true =>
      rw [hisSyn] at hnew; simp only [↓reduceIte, List.mem_singleton] at hnew; subst hnew
      have hsyn_t : b.plan.flags.val.testBit 1 = true := by
        unfold Segment.isSyn at hisSyn
        rwa [hsyn_bit] at hisSyn
      have hack_f : b.plan.flags.val.testBit 4 = false := hno_ack_synSent hss0
      have hwf := write_wire_facts bR bM eR eM row b len out out' tx.seg ready hspan
        hno_urg hno_ece hno_cwr hwr hencs
      obtain ⟨_, hws, hsp, hts, _, hece, hcwr, _⟩ := hwf
      have hwin := TcpLayerTopTimersRowEmitInputs.emit_syn_window bR bM eR eM lwB row b len out out'
        tx.seg ready hspan hbuf hwr hencs hsyn_t hring (hempty hss0) (hedge0 hss0).1 (hedge0 hss0).2
      have hst_off : row.incarnation.agreed.stamps = .Off := hstamps_off hss0
      have htx_ack_f : tx.seg.header.flags.ack = false := hack_bit.trans hack_f
      have hinit : tx.seg.isInitialSyn = true := by
        unfold Segment.isInitialSyn; unfold Segment.isSyn at hisSyn; simp [hisSyn, htx_ack_f]
      have hnsa : tx.seg.isSynAck = false := by
        unfold Segment.isSynAck; simp [htx_ack_f]
      rw [heq_shift, hoffer_eq, heq_en, heq_rb]
      refine ⟨?_, ?_, ?_, ?_, hwin, ?_⟩
      · simpa [hsyn_t, hack_f] using hws
      · simpa [hsyn_t, hack_f, hst_off] using hts
      · unfold Segment.isEcnSetup Segment.isEcnSetupSyn Segment.isEcnSetupSynAck
        rw [hinit, hnsa, hece, hcwr, hsyn_t, hack_f]
        cases hen : row.incarnation.ecn.enabled <;> simp [hen]
      · unfold Segment.isNonEcnSetup Segment.isEcnSetup Segment.isEcnSetupSyn Segment.isEcnSetupSynAck
        rw [hisSyn, hinit, hnsa, hece, hcwr, hsyn_t, hack_f]
        cases hen : row.incarnation.ecn.enabled <;> simp [hen]
      · simpa [hsyn_t, hack_f] using hsp

/-- **`RowMatchesInc.our_syns_ws` discharge** across non-crossing sends:
- on any non-SYN send, `ourSyns` is unchanged;
- on any initial SYN (in `SynSent`), `wsValues = [receive_shift]` (non-empty) matching all
  prior `SynSent` SYNs;
- on any non-crossing `SYN-ACK`, `wsValues.isEmpty = decide (row.agreed.scaling = .Off)`,
  matching all prior `SYN-ACK`s (and when `max = iss`, `ourSyns = []` vacuously). -/
theorem our_syns_ws_after_emit {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn}
    {inc : Inc Msg} {tx : Tx} {more : SendMore}
    (hrm0 : RowMatchesInc lwB lwE l nm row inc)
    (hsyn_match : crossingSyns (inc.proto ++ [.sent tx]) = false → tx.seg.isSyn = true →
      ∀ s ∈ ourSyns inc.proto, s.wsValues.isEmpty = tx.seg.wsValues.isEmpty) :
    let inc2 := Inc.appendOwn inc [.entry (.sent tx more)]
    crossingSyns inc2.proto = false →
      ∀ s1 ∈ ourSyns inc2.proto, ∀ s2 ∈ ourSyns inc2.proto,
        s1.wsValues.isEmpty = s2.wsValues.isEmpty := by
  intro inc2 hnc
  have hproto2 : inc2.proto = inc.proto ++ [.sent tx] := by rw [appendOwn_proto]; rfl
  rw [hproto2] at hnc ⊢
  have hnc0 : crossingSyns inc.proto = false := by
    unfold crossingSyns at hnc ⊢
    rw [TcpLayerTopTimersSendRfc.rxs_snoc_sent, TcpLayerTopTimersSendRfc.ourSyns_snoc_sent, List.any_append] at hnc
    cases h1 : (ourSyns inc.proto).any (fun s => s.isInitialSyn) <;>
      cases h2 : (rxs inc.proto).any (fun r => r.seg.isInitialSyn && r.d.action == .process) <;>
      simp [h1, h2] at hnc ⊢
  rw [TcpLayerTopTimersSendRfc.ourSyns_snoc_sent]
  intro s1 hs1 s2 hs2
  cases hisSyn : tx.seg.isSyn with
  | false =>
    simp only [hisSyn, Bool.false_eq_true, ↓reduceIte, List.append_nil] at hs1 hs2
    exact hrm0.our_syns_ws hnc0 s1 hs1 s2 hs2
  | true =>
    simp only [hisSyn, ↓reduceIte, List.mem_append, List.mem_singleton] at hs1 hs2
    rcases hs1 with h1 | rfl <;> rcases hs2 with h2 | rfl
    · exact hrm0.our_syns_ws hnc0 s1 h1 s2 h2
    · exact hsyn_match hnc hisSyn s1 h1
    · exact (hsyn_match hnc hisSyn s2 h2).symm
    · rfl

end WireAndSynActiveFields

/-! ## Section 4: Sequence, Byte-Stream, & Timestamp Active Fields -/

section SeqStreamAndTsActiveFields

private theorem foldl_sentOctets_any_iff (fseq : UInt32) (dlen : Nat) (data : Bytes) (inside : Bool)
    (y : UInt32) :
    ∀ (l : List Nat) (hs : List SentOctet),
      (l.foldl (fun hs i =>
        let z := fseq + UInt32.ofNat i
        let e := fseq + UInt32.ofNat dlen
        if hs.any (fun h => h.seq == z) then
          hs.map (fun h => if h.seq == z then
            { h with count := h.count + 1, keepUntil := if lt32 h.keepUntil e then e else h.keepUntil }
            else h)
        else hs ++ [{ seq := z, value := data.getD i 0,
                      count := 1, originalInWindow := inside, keepUntil := e }]) hs).any
        (fun h => h.seq == y) =
      (hs.any (fun h => h.seq == y) || l.any (fun i => fseq + UInt32.ofNat i == y)) := by
  intro l
  induction l with
  | nil => intro hs; simp
  | cons i rest ih =>
    intro hs
    simp only [List.foldl_cons, List.any_cons]
    rw [ih, ← Bool.or_assoc]
    congr 1
    split
    · rename_i hpres
      have hmap : ∀ (xs : List SentOctet) (z e : UInt32),
          (xs.map (fun (h : SentOctet) => if h.seq == z then
            SentOctet.mk h.seq h.value (h.count + 1) h.originalInWindow
              (if lt32 h.keepUntil e then e else h.keepUntil)
            else h)).any (fun h => h.seq == y) = xs.any (fun h => h.seq == y) := by
        intro xs z e; induction xs with
        | nil => rfl
        | cons x xs ihx =>
          simp only [List.map_cons, List.any_cons, ihx]
          congr 1; split <;> rfl
      rw [hmap]
      cases hye : (fseq + UInt32.ofNat i == y) with
      | false => simp
      | true =>
        have hy := beq_iff_eq.mp hye; subst hy
        rw [hpres]; rfl
    · simp

/-- Exact `sentBefore` transition across a non-RST, non-keepalive `.sent tx`. -/
theorem sentBefore_snoc_sent_iff (a : Agreed) (p : List Event) (tx : Tx) (y : UInt32)
    (hno_rst : tx.seg.header.flags.rst = false)
    (hno_ka : keepAliveForm (sndState a p) tx.seg = false) :
    sentBefore a (p ++ [.sent tx]) y =
      (sentBefore a p y || (List.range tx.seg.data.length).any
        (fun i => tx.seg.firstDataSeq + UInt32.ofNat i == y)) := by
  unfold sentBefore sentOctets
  rw [TcpLayerTopHandshakeReclaim.withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  dsimp only
  simp only [hno_rst, hno_ka, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
  exact foldl_sentOctets_any_iff tx.seg.firstDataSeq tx.seg.data.length tx.seg.data _ y
    (List.range tx.seg.data.length) _

private theorem keepAliveForm_false_of_pos_text {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn}
    {inc : Inc Msg} {pl : output.Plan} {tx : Tx}
    (hft : HasFourTuple row.state)
    (hrm0 : RowMatchesInc lwB lwE l nm row inc)
    (hseq : tx.seg.header.seq = UInt32.ofNat pl.seq.val)
    (htext_ge_ts : textStart row ≤ pl.seq.val)
    (htext_le_max : pl.seq.val ≤ row.send.max.val)
    (hmax_span : row.send.max.val - row.send.una.val < 2147483648) :
    keepAliveForm (sndState inc.agreed inc.proto) tx.seg = false := by
  by_contra hne
  have hka : keepAliveForm (sndState inc.agreed inc.proto) tx.seg = true :=
    Bool.eq_true_of_not_eq_false hne
  unfold keepAliveForm at hka
  simp only [Bool.and_eq_true, beq_iff_eq] at hka
  have hts_ge_iss : row.send.iss.val + 1 ≤ textStart row := by unfold textStart; omega
  have hts_ge_una : row.send.una.val ≤ textStart row := by unfold textStart; omega
  have hlt_iss : row.send.iss.val < row.send.max.val := by omega
  obtain ⟨_, huna0, hnxt0, _, _, _⟩ := hrm0.snd_sync hft hlt_iss
  have hu_eq : UInt32.ofNat row.send.una.val = UInt32.ofNat row.send.max.val := by
    rw [← huna0, ← hnxt0]; exact hka.1.1.1.1.1.1.1.2
  have huna_max : row.send.una.val = row.send.max.val := by
    have ht := congrArg UInt32.toNat hu_eq
    rw [UInt32.toNat_ofNat', UInt32.toNat_ofNat'] at ht
    omega
  have hpl_eq : pl.seq.val = row.send.max.val := by omega
  have hseq_eq : tx.seg.header.seq = UInt32.ofNat row.send.max.val - 1 := by
    rw [← hnxt0]; exact hka.1.2
  rw [hseq, hpl_eq] at hseq_eq
  have ht := congrArg UInt32.toNat hseq_eq
  rw [UInt32.toNat_sub, UInt32.toNat_ofNat'] at ht
  have h1n : (1 : UInt32).toNat = 1 := rfl
  rw [h1n] at ht; omega

private theorem ofNat32_eq_iff_of_lt {a b : Nat} (hdiff : (if a ≤ b then b - a else a - b) < 4294967296) :
    (UInt32.ofNat a == UInt32.ofNat b) = decide (a = b) := by
  by_cases heq : a = b
  · subst heq; simp
  · have hne : UInt32.ofNat a ≠ UInt32.ofNat b := by
      intro h
      have ht := congrArg UInt32.toNat h
      rw [UInt32.toNat_ofNat', UInt32.toNat_ofNat'] at ht
      split_ifs at hdiff <;> omega
    simp [hne, heq]

/-- **`RowMatchesInc.sent_before` discharge** across `Layer.emit`. -/
theorem sent_before_after_emit {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row row' : conn.Conn Bf Rn}
    {inc : Inc Msg} {pl : output.Plan} {tx : Tx} {more : SendMore} {end1 : U64}
    (hft : HasFourTuple row.state)
    (hrm0 : RowMatchesInc lwB lwE l nm row inc)
    (hcore : SentCorePreserved row row')
    (hcur : SentCursor row pl row' end1)
    (hno_rst : tx.seg.header.flags.rst = false)
    (hseq : tx.seg.header.seq = UInt32.ofNat pl.seq.val)
    (hdlen : tx.seg.data.length = pl.text.val)
    (hsyn_no_text : tx.seg.header.flags.syn = true → pl.text = 0#u64)
    (hfin_no_text_or_syn : tx.seg.header.flags.syn = false →
      (((pl.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8) = false)
    (hsyn_seq : (((pl.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8) = true →
      pl.seq = row.send.iss)
    (hfin_end : (((pl.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = true →
      textStart row + row.send_buffer.len.val ≤ pl.seq.val + pl.text.val)
    (hfin_all_sent : (((pl.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = true →
      pl.text.val = 0 → textStart row + row.send_buffer.len.val ≤ row.send.max.val)
    (htext_ge_ts : 0 < pl.text.val → textStart row ≤ pl.seq.val)
    (htext_le_max : 0 < pl.text.val → pl.seq.val ≤ row.send.max.val)
    (hzero_seq_le_max : pl.text.val = 0 →
      (((pl.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8) = false →
      (((pl.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = false →
      pl.seq.val ≤ row.send.max.val)
    (hmax_span : row'.send.max.val - row.send.una.val < 2147483648)
    (hts_ge_una : row.send.una.val ≤ textStart row) :
    let inc2 := Inc.appendOwn inc [.entry (.sent tx more)]
    HasFourTuple row'.state →
      ∀ y : Nat, textStart row' ≤ y →
        y < min (textStart row' + row'.send_buffer.len.val) (row'.send.una.val + 2147483648) →
        sentBefore inc2.agreed inc2.proto (UInt32.ofNat y) = decide (y < row'.send.max.val) := by
  intro inc2 _ y hy_ge hy_lt
  have hproto2 : inc2.proto = inc.proto ++ [.sent tx] := by rw [appendOwn_proto]; rfl
  have hag2 : inc2.agreed = inc.agreed := rfl
  have hts_eq : textStart row' = textStart row := by
    unfold textStart
    show max row'.incarnation.send.una.val (row'.incarnation.send.iss.val + 1) = _
    rw [hcore.send_una_eq, hcore.send_iss_eq]
  have huna_eq : row'.send.una = row.send.una := hcore.send_una_eq
  have hsb_eq : row'.send_buffer = row.send_buffer := hcore.send_buffer_eq
  rw [hts_eq] at hy_ge hy_lt
  rw [hsb_eq, huna_eq] at hy_lt
  rw [hproto2, hag2]
  have hold := hrm0.sent_before hft y hy_ge hy_lt
  by_cases ht0 : pl.text.val = 0
  · have hd0 : tx.seg.data.length = 0 := hdlen.trans ht0
    have hsb_eq' : sentBefore inc.agreed (inc.proto ++ [.sent tx]) (UInt32.ofNat y) =
        sentBefore inc.agreed inc.proto (UInt32.ofNat y) := by
      by_cases hka : keepAliveForm (sndState inc.agreed inc.proto) tx.seg = true
      · unfold sentBefore sentOctets
        rw [TcpLayerTopHandshakeReclaim.withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
        simp [hka]
      · rw [sentBefore_snoc_sent_iff _ _ _ _ hno_rst (Bool.eq_false_iff.mpr hka), hd0]; simp
    rw [hsb_eq', hold]
    -- With `pl.text = 0`, `end1` can only exceed `row.send.max` by SYN (at `iss < textStart ≤ y`) or FIN (at `≥ textStart + len > y`)!
    have hlt_iff : y < row'.send.max.val ↔ y < row.send.max.val := by
      show y < row'.incarnation.send.max.val ↔ y < row.incarnation.send.max.val
      rw [hcur.max_val, hcur.end_val, ht0]
      dsimp only [conn.Conn.send] at hfin_all_sent hsyn_seq hts_ge_una hzero_seq_le_max hy_ge hy_lt ⊢
      by_cases hfin_b : (((pl.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = true
      · have hall := hfin_all_sent hfin_b ht0
        rw [hfin_b]; simp only [↓reduceIte]; omega
      · by_cases hsyn_b : (((pl.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8) = true
        · have hf : (((pl.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = false :=
            Bool.eq_false_iff.mpr hfin_b
          have hs := congrArg UScalar.val (hsyn_seq hsyn_b)
          have hts_ge : row.incarnation.send.iss.val + 1 ≤ textStart row := by
            unfold textStart; dsimp only [conn.Conn.send]; omega
          rw [hs]; simp only [hf, hsyn_b, Bool.false_eq_true, ↓reduceIte]; omega
        · have hf : (((pl.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = false :=
            Bool.eq_false_iff.mpr hfin_b
          have hs : (((pl.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8) = false :=
            Bool.eq_false_iff.mpr hsyn_b
          have hle_m := hzero_seq_le_max ht0 hs hf
          simp only [hf, hs, Bool.false_eq_true, ↓reduceIte]; omega
    simp [hlt_iff]
  · have htpos : 0 < pl.text.val := Nat.pos_of_ne_zero ht0
    have hnsyn : tx.seg.header.flags.syn = false := by
      by_contra hs; have := hsyn_no_text (Bool.eq_true_of_not_eq_false hs)
      rw [this] at ht0; exact ht0 rfl
    have hka_f : keepAliveForm (sndState inc.agreed inc.proto) tx.seg = false :=
      keepAliveForm_false_of_pos_text hft hrm0 hseq (htext_ge_ts htpos) (htext_le_max htpos)
        (by
          have hle_m : row.send.max.val ≤ row'.send.max.val := by
            show row.incarnation.send.max.val ≤ row'.incarnation.send.max.val
            rw [hcur.max_val]; omega
          omega)
    rw [sentBefore_snoc_sent_iff _ _ _ _ hno_rst hka_f, hold]
    have hfds : tx.seg.firstDataSeq = UInt32.ofNat pl.seq.val := by
      unfold Segment.firstDataSeq; rw [hseq, hnsyn]; simp
    have hany_iff : (List.range tx.seg.data.length).any
        (fun i => tx.seg.firstDataSeq + UInt32.ofNat i == UInt32.ofNat y) =
        decide (pl.seq.val ≤ y ∧ y < pl.seq.val + pl.text.val) := by
      rw [hfds, hdlen]
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true, List.mem_range, decide_eq_true_eq]
      have hts_ge := htext_ge_ts htpos
      have hle_max := htext_le_max htpos
      constructor
      · rintro ⟨i, hi, heq⟩
        have hadd : UInt32.ofNat pl.seq.val + UInt32.ofNat i = UInt32.ofNat (pl.seq.val + i) := by
          apply UInt32.toNat_inj.mp
          rw [UInt32.toNat_add, UInt32.toNat_ofNat', UInt32.toNat_ofNat', UInt32.toNat_ofNat']
          exact (Nat.add_mod _ _ _).symm
        rw [hadd] at heq
        have hmax_le : pl.seq.val + pl.text.val ≤ row'.send.max.val := by
          show pl.seq.val + pl.text.val ≤ row'.incarnation.send.max.val
          rw [hcur.max_val, hcur.end_val]; omega
        have hdiff : (if pl.seq.val + i ≤ y then y - (pl.seq.val + i) else pl.seq.val + i - y) < 4294967296 := by
          split_ifs <;> omega
        rw [ofNat32_eq_iff_of_lt hdiff, decide_eq_true_eq] at heq
        omega
      · rintro ⟨h1, h2⟩
        refine ⟨y - pl.seq.val, by omega, ?_⟩
        have hadd : UInt32.ofNat pl.seq.val + UInt32.ofNat (y - pl.seq.val) = UInt32.ofNat y := by
          apply UInt32.toNat_inj.mp
          rw [UInt32.toNat_add, UInt32.toNat_ofNat', UInt32.toNat_ofNat', UInt32.toNat_ofNat']
          rw [← Nat.add_mod, show pl.seq.val + (y - pl.seq.val) = y by omega]
        rw [hadd]; simp
    rw [hany_iff]
    have hlt_iff : (y < row.send.max.val ∨ (pl.seq.val ≤ y ∧ y < pl.seq.val + pl.text.val)) ↔
        y < row'.send.max.val := by
      have hsyn_b := hfin_no_text_or_syn hnsyn
      have hle_max := htext_le_max htpos
      dsimp only [conn.Conn.send] at hle_max ⊢
      show _ ↔ y < row'.incarnation.send.max.val
      rw [hcur.max_val, hcur.end_val, hsyn_b]
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      by_cases hfin_b : (((pl.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = true
      · have hge := hfin_end hfin_b; rw [hfin_b]; simp only [↓reduceIte]; omega
      · have hf : (((pl.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = false :=
          Bool.eq_false_iff.mpr hfin_b
        rw [hf]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; omega
    by_cases h1 : y < row.send.max.val <;>
      by_cases h2 : pl.seq.val ≤ y ∧ y < pl.seq.val + pl.text.val <;>
      simp [h1, h2] at hlt_iff ⊢ <;> simp [hlt_iff]

/-- Exact `newOctets` count for a stream segment over a row satisfying `RowMatchesInc.sent_before`. -/
theorem newOctets_of_sentBefore {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn}
    {inc : Inc Msg} {pl : output.Plan} {tx : Tx}
    (hft : HasFourTuple row.state)
    (hrm0 : RowMatchesInc lwB lwE l nm row inc)
    (hno_rst : tx.seg.header.flags.rst = false)
    (hseq : tx.seg.header.seq = UInt32.ofNat pl.seq.val)
    (hdlen : tx.seg.data.length = pl.text.val)
    (hsyn_no_text : tx.seg.header.flags.syn = true → pl.text = 0#u64)
    (htext_ge_ts : 0 < pl.text.val → textStart row ≤ pl.seq.val)
    (htext_le_max : 0 < pl.text.val → pl.seq.val ≤ row.send.max.val)
    (htext_in_buf : 0 < pl.text.val → pl.seq.val + pl.text.val ≤ textStart row + row.send_buffer.len.val)
    (htext_span : 0 < pl.text.val → pl.seq.val + pl.text.val ≤ row.send.una.val + 2147483648)
    (hmax_span0 : row.send.max.val - row.send.una.val < 2147483648) :
    newOctets inc.agreed inc.proto tx.seg =
      pl.seq.val + pl.text.val - max row.send.max.val pl.seq.val := by
  by_cases ht0 : pl.text.val = 0
  · have hd0 : tx.seg.data.length = 0 := hdlen.trans ht0
    unfold newOctets; rw [hd0]; split <;> simp <;> omega
  · have htpos : 0 < pl.text.val := Nat.pos_of_ne_zero ht0
    have hnsyn : tx.seg.header.flags.syn = false := by
      by_contra hs; have := hsyn_no_text (Bool.eq_true_of_not_eq_false hs)
      rw [this] at ht0; exact ht0 rfl
    have hka_f : keepAliveForm (sndState inc.agreed inc.proto) tx.seg = false :=
      keepAliveForm_false_of_pos_text hft hrm0 hseq (htext_ge_ts htpos) (htext_le_max htpos) hmax_span0
    have hstream : streamSend inc.agreed inc.proto tx.seg = true := by
      unfold streamSend; rw [hno_rst, hka_f]; rfl
    unfold newOctets
    simp only [hstream, ↓reduceIte, hdlen]
    have hfds : tx.seg.firstDataSeq = UInt32.ofNat pl.seq.val := by
      unfold Segment.firstDataSeq; rw [hseq, hnsyn]; simp
    have hfilt : (List.range pl.text.val).filter
        (fun i => !sentBefore inc.agreed inc.proto (tx.seg.firstDataSeq + UInt32.ofNat i)) =
        (List.range pl.text.val).filter (fun i => decide (row.send.max.val ≤ pl.seq.val + i)) := by
      apply List.filter_congr
      intro i hi
      have hi_lt : i < pl.text.val := List.mem_range.mp hi
      have hadd : tx.seg.firstDataSeq + UInt32.ofNat i = UInt32.ofNat (pl.seq.val + i) := by
        rw [hfds]; apply UInt32.toNat_inj.mp
        rw [UInt32.toNat_add, UInt32.toNat_ofNat', UInt32.toNat_ofNat', UInt32.toNat_ofNat']
        exact (Nat.add_mod _ _ _).symm
      rw [hadd, hrm0.sent_before hft (pl.seq.val + i)
        (by have := htext_ge_ts htpos; omega)
        (by have := htext_in_buf htpos; have := htext_span htpos; omega)]
      by_cases hlt : pl.seq.val + i < row.send.max.val
      · simp [hlt]
      · have hge : row.send.max.val ≤ pl.seq.val + i := by omega
        simp [hlt, hge]
    rw [hfilt]
    have hcnt : ∀ (n a m : Nat),
        ((List.range n).filter (fun i => decide (m ≤ a + i))).length = a + n - max m a := by
      intro n a m
      induction n with
      | zero => simp
      | succ n ih =>
        rw [List.range_succ, List.filter_append, List.length_append, ih, List.filter_cons, List.filter_nil]
        by_cases h : m ≤ a + n
        · simp [h]; omega
        · simp [h]; omega
    exact hcnt pl.text.val pl.seq.val row.send.max.val

/-- **`RowMatchesInc.written_eq` discharge** across `Layer.emit`. -/
theorem written_eq_after_emit {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row row' : conn.Conn Bf Rn}
    {inc : Inc Msg} {pl : output.Plan} {tx : Tx} {more : SendMore} {end1 : U64}
    (hft : HasFourTuple row.state)
    (hrm0 : RowMatchesInc lwB lwE l nm row inc)
    (hcore : SentCorePreserved row row')
    (hcur : SentCursor row pl row' end1)
    (hno_rst : tx.seg.header.flags.rst = false)
    (hseq : tx.seg.header.seq = UInt32.ofNat pl.seq.val)
    (hdlen : tx.seg.data.length = pl.text.val)
    (hsyn_no_text : tx.seg.header.flags.syn = true → pl.text = 0#u64)
    (hnsyn_bit : tx.seg.header.flags.syn = false →
      (((pl.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8) = false)
    (hsyn_seq : (((pl.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8) = true →
      pl.seq = row.send.iss)
    (hfin_end : (((pl.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = true →
      textStart row + row.send_buffer.len.val ≤ pl.seq.val + pl.text.val)
    (htext_ge_ts : 0 < pl.text.val → textStart row ≤ pl.seq.val)
    (htext_le_max : 0 < pl.text.val → pl.seq.val ≤ row.send.max.val)
    (htext_in_buf : 0 < pl.text.val → pl.seq.val + pl.text.val ≤ textStart row + row.send_buffer.len.val)
    (htext_span : 0 < pl.text.val → pl.seq.val + pl.text.val ≤ row.send.una.val + 2147483648)
    (hzero_seq_le_max : pl.text.val = 0 →
      (((pl.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8) = false →
      (((pl.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = false →
      pl.seq.val ≤ row.send.max.val)
    (hfin_all_sent : (((pl.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = true →
      pl.text.val = 0 → textStart row + row.send_buffer.len.val ≤ row.send.max.val)
    (hmax_span0 : row.send.max.val - row.send.una.val < 2147483648) :
    let inc2 := Inc.appendOwn inc [.entry (.sent tx more)]
    HasFourTuple row'.state →
      written (entries inc2.log) =
        sentNew inc2.agreed (entries inc2.log) +
          (textStart row' + row'.send_buffer.len.val - max row'.send.max.val (textStart row')) := by
  intro inc2 _
  have hent2 : entries inc2.log = entries inc.log ++ [.sent tx more] := by
    rw [appendOwn_entries]; rfl
  have hag2 : inc2.agreed = inc.agreed := rfl
  have hts_eq : textStart row' = textStart row := by
    unfold textStart
    show max row'.incarnation.send.una.val (row'.incarnation.send.iss.val + 1) = _
    rw [hcore.send_una_eq, hcore.send_iss_eq]
  have hwr_eq : written (entries inc.log ++ [.sent tx more]) = written (entries inc.log) := by
    unfold written sendStream; simp [List.filterMap_append]
  have hsn_eq : sentNew inc.agreed (entries inc.log ++ [.sent tx more]) =
      sentNew inc.agreed (entries inc.log) + newOctets inc.agreed inc.proto tx.seg := by
    unfold sentNew
    rw [TcpLayerUser.prefixes_snoc, List.map_append, List.sum_append]
    rfl
  rw [hent2, hag2, hwr_eq, hsn_eq, hts_eq, hcore.send_buffer_eq, hrm0.written_eq hft]
  rw [newOctets_of_sentBefore hft hrm0 hno_rst hseq hdlen hsyn_no_text htext_ge_ts htext_le_max htext_in_buf htext_span hmax_span0]
  show _ = _ + (textStart row + row.send_buffer.len.val - max row'.incarnation.send.max.val (textStart row))
  rw [hcur.max_val, hcur.end_val]
  dsimp only [conn.Conn.send] at hzero_seq_le_max hfin_all_sent ⊢
  by_cases ht0 : pl.text.val = 0
  · rw [ht0]
    by_cases hfin_b : (((pl.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = true
    · have hge := hfin_end hfin_b; rw [ht0] at hge
      have hall := hfin_all_sent hfin_b ht0
      rw [hfin_b]; simp only [↓reduceIte, Nat.add_zero]
      omega
    · have hf : (((pl.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = false :=
        Bool.eq_false_iff.mpr hfin_b
      by_cases hsyn_b : (((pl.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8) = true
      · have hs := congrArg UScalar.val (hsyn_seq hsyn_b)
        dsimp only [conn.Conn.send] at hs
        have hts_ge : row.incarnation.send.iss.val + 1 ≤ textStart row := by
          unfold textStart; dsimp only [conn.Conn.send]; omega
        rw [hf, hsyn_b]; simp only [↓reduceIte, Bool.false_eq_true, Nat.add_zero]; omega
      · have hs : (((pl.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8) = false :=
          Bool.eq_false_iff.mpr hsyn_b
        have hle_m := hzero_seq_le_max ht0 hs hf
        rw [hf, hs]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; omega
  · have htpos : 0 < pl.text.val := Nat.pos_of_ne_zero ht0
    have hnsyn : tx.seg.header.flags.syn = false := by
      by_contra hs; have := hsyn_no_text (Bool.eq_true_of_not_eq_false hs)
      rw [this] at ht0; exact ht0 rfl
    have hsb := hnsyn_bit hnsyn
    have hge_ts := htext_ge_ts htpos
    have hle_max := htext_le_max htpos
    dsimp only [conn.Conn.send] at hle_max
    have hin_buf := htext_in_buf htpos
    rw [hsb]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    by_cases hfin_b : (((pl.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = true
    · have hge := hfin_end hfin_b; rw [hfin_b]; simp only [↓reduceIte]; omega
    · have hf : (((pl.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = false :=
        Bool.eq_false_iff.mpr hfin_b
      rw [hf]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; omega

private theorem bytesSent_snoc_sent (p : List Event) (tx : Tx) (t : Nat) :
    bytesSent (p ++ [.sent tx]) t =
      bytesSent p t + if tx.t ≤ t then tx.seg.data.length else 0 := by
  unfold bytesSent
  rw [TcpLayerTopTimersSendRfc.txs_snoc_sent, List.filter_append, List.map_append, List.sum_append]
  by_cases h : tx.t ≤ t <;> simp [h]

/-- **Complete `RowMatchesInc.ts_sync` discharge** across `Layer.emit` (all 7 conjuncts),
pairing directly with `TcpLayerTopTimersEmitSent.sent_cold_spec` for `ts_bytes` / `ts_bytes_at`. -/
theorem ts_sync_after_emit {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row row' : conn.Conn Bf Rn}
    {inc : Inc Msg} {tx : Tx} {more : SendMore}
    (hft : HasFourTuple row.state)
    (hrm0 : RowMatchesInc lwB lwE l nm row inc)
    (hcore : SentCorePreserved row row')
    (hno_rst : tx.seg.header.flags.rst = false)
    (ht_now : tx.t = row.now.val)
    (hack_val : tx.seg.header.flags.ack = true →
      tx.seg.header.ack = UInt32.ofNat row.recv.next.val ∧
      row'.incarnation.last_ack_sent = row.incarnation.recv.next)
    (hno_ack_las : tx.seg.header.flags.ack = false →
      row'.incarnation.last_ack_sent = row.incarnation.last_ack_sent)
    (hedge_span : row'.recv.edge.val - row'.last_ack_sent.val ≤ 1073741824)
    (hts_bytes_ok : row.agreed.stamps = .On →
      row'.send_cold.ts_bytes.val < 2147483648 ∧
      (0 < tx.seg.data.length →
        (row.send_cold.ts_bytes_at.val < row.now.val →
          row'.send_cold.ts_bytes_at = row.now ∧
          tx.seg.data.length ≤ row'.send_cold.ts_bytes.val) ∧
        (row.now.val ≤ row.send_cold.ts_bytes_at.val →
          row'.send_cold.ts_bytes_at = row.send_cold.ts_bytes_at ∧
          row.send_cold.ts_bytes.val + tx.seg.data.length ≤ row'.send_cold.ts_bytes.val)) ∧
      (tx.seg.data.length = 0 →
        row'.send_cold.ts_bytes = row.send_cold.ts_bytes ∧
        row'.send_cold.ts_bytes_at = row.send_cold.ts_bytes_at)) :
    let inc2 := Inc.appendOwn inc [.entry (.sent tx more)]
    HasFourTuple row'.state → row'.agreed.stamps = conn.Stamps.On →
      (row'.state ≠ .SynSent → (tsState inc2.agreed inc2.proto).isSome = true) ∧
      row'.send_cold.ts_bytes.val < 2147483648 ∧
      row'.send_cold.ts_bytes_at.val ≤ row'.now.val ∧
      (∀ t, bytesSent inc2.proto t - (if t = 0 then 0 else bytesSent inc2.proto (t - 1)) < 2147483648) ∧
      (bytesSent inc2.proto row'.send_cold.ts_bytes_at.val -
        (if row'.send_cold.ts_bytes_at.val = 0 then 0 else bytesSent inc2.proto (row'.send_cold.ts_bytes_at.val - 1)) ≤
        row'.send_cold.ts_bytes.val) ∧
      (∀ t, row'.send_cold.ts_bytes_at.val < t →
        bytesSent inc2.proto t = (if t = 0 then 0 else bytesSent inc2.proto (t - 1))) ∧
      ∀ tc, tsState inc2.agreed inc2.proto = some tc →
        tc.st.tsRecent = UInt32.ofNat row'.ts_recent.val ∧
        tc.st.lastAckSent = UInt32.ofNat row'.last_ack_sent.val ∧
        tc.lastRecordMs = row'.recv_cold.ts_recent_at.val ∧
        (tc.st.tsRecentValid = false →
          tsIdleLimitMs < row'.now.val - row'.recv_cold.ts_recent_at.val) ∧
        row'.last_ack_sent.val ≤ row'.recv.next.val ∧
        row'.recv.edge.val - row'.last_ack_sent.val ≤ 1073741824 := by
  intro inc2 _ hst'
  have hst0 : row.agreed.stamps = .On := by
    change row'.incarnation.agreed.stamps = .On at hst'; rw [hcore.agreed_eq] at hst'; exact hst'
  have hproto2 : inc2.proto = inc.proto ++ [.sent tx] := by rw [appendOwn_proto]; rfl
  have hag2 : inc2.agreed = inc.agreed := rfl
  obtain ⟨hsome0, htb0, hat_le0, hstep0, hcur0, htail0, htc0⟩ := hrm0.ts_sync hft hst0
  obtain ⟨htb', hpos_tb, hzero_tb⟩ := hts_bytes_ok hst0
  rw [hproto2, hag2]
  have hnow' : row'.now = row.now := hcore.now_eq
  have hrc' : row'.recv_cold = row.recv_cold := hcore.recv_cold_eq
  have htsr' : row'.ts_recent = row.ts_recent := hcore.ts_recent_eq
  have hrn' : row'.recv.next = row.recv.next := hcore.recv_next_eq
  have hstep_snoc : ∀ t,
      bytesSent (inc.proto ++ [.sent tx]) t -
        (if t = 0 then 0 else bytesSent (inc.proto ++ [.sent tx]) (t - 1)) =
      (bytesSent inc.proto t - (if t = 0 then 0 else bytesSent inc.proto (t - 1))) +
        if t = row.now.val then tx.seg.data.length else 0 := by
    intro t
    have hmono : ∀ a b, a ≤ b → bytesSent inc.proto a ≤ bytesSent inc.proto b := by
      intro a b hab; unfold bytesSent
      have : ∀ (xs : List Tx), ((xs.filter (fun x => decide (x.t ≤ a))).map (·.seg.data.length)).sum ≤
          ((xs.filter (fun x => decide (x.t ≤ b))).map (·.seg.data.length)).sum := by
        intro xs; induction xs with
        | nil => simp
        | cons x xs ih =>
          simp only [List.filter_cons]
          by_cases ha : x.t ≤ a
          · have hb : x.t ≤ b := by omega
            simp [ha, hb]; omega
          · by_cases hb : x.t ≤ b <;> simp [ha, hb] <;> omega
      exact this (txs inc.proto)
    rw [bytesSent_snoc_sent, ht_now]
    cases t with
    | zero =>
      simp only [↓reduceIte, Nat.sub_zero, Nat.le_zero]
      by_cases h0 : row.now.val = 0 <;> simp [h0, eq_comm]
    | succ t =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.succ_eq_add_one, Nat.add_sub_cancel]
      rw [bytesSent_snoc_sent, ht_now]
      have hm := hmono t (t + 1) (by omega)
      by_cases h1 : row.now.val ≤ t
      · have h2 : row.now.val ≤ t + 1 := by omega
        have h3 : t + 1 ≠ row.now.val := by omega
        simp [h1, h2, h3]; omega
      · by_cases h2 : row.now.val ≤ t + 1
        · have h3 : t + 1 = row.now.val := by omega
          have hm' : bytesSent inc.proto t ≤ bytesSent inc.proto row.now.val := by rw [← h3]; exact hm
          simp [h1, h2, h3]; omega
        · have h3 : t + 1 ≠ row.now.val := by omega
          simp [h1, h2, h3]
  have hzero_at_gt : ∀ t, row.send_cold.ts_bytes_at.val < t →
      bytesSent inc.proto t - (if t = 0 then 0 else bytesSent inc.proto (t - 1)) = 0 := by
    intro t hgt; rw [htail0 t hgt]; exact Nat.sub_self _
  have hcur_and_tail : row'.send_cold.ts_bytes_at.val ≤ row'.now.val ∧
      (∀ t, bytesSent (inc.proto ++ [.sent tx]) t -
        (if t = 0 then 0 else bytesSent (inc.proto ++ [.sent tx]) (t - 1)) < 2147483648) ∧
      (bytesSent (inc.proto ++ [.sent tx]) row'.send_cold.ts_bytes_at.val -
        (if row'.send_cold.ts_bytes_at.val = 0 then 0
          else bytesSent (inc.proto ++ [.sent tx]) (row'.send_cold.ts_bytes_at.val - 1)) ≤
        row'.send_cold.ts_bytes.val) ∧
      (∀ t, row'.send_cold.ts_bytes_at.val < t →
        bytesSent (inc.proto ++ [.sent tx]) t =
          (if t = 0 then 0 else bytesSent (inc.proto ++ [.sent tx]) (t - 1))) := by
    by_cases hd0 : tx.seg.data.length = 0
    · obtain ⟨htb_eq, hat_eq⟩ := hzero_tb hd0
      refine ⟨by rw [hat_eq, hnow']; exact hat_le0, fun t => ?_, ?_, fun t ht => ?_⟩
      · rw [hstep_snoc, hd0]; simp [hstep0 t]
      · rw [hstep_snoc, hd0, hat_eq, htb_eq]; simp [hcur0]
      · rw [hat_eq] at ht
        rw [bytesSent_snoc_sent, hd0, ite_self, Nat.add_zero]
        cases t with
        | zero => simp at ht
        | succ t =>
          simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.succ_eq_add_one, Nat.add_sub_cancel]
          rw [bytesSent_snoc_sent, hd0, ite_self, Nat.add_zero]
          simpa using htail0 (t + 1) ht
    · have hdpos : 0 < tx.seg.data.length := Nat.pos_of_ne_zero hd0
      obtain ⟨hadv, hsame⟩ := hpos_tb hdpos
      by_cases hlt : row.send_cold.ts_bytes_at.val < row.now.val
      · obtain ⟨hat', hle'⟩ := hadv hlt
        refine ⟨by rw [hat', hnow'], fun t => ?_, ?_, fun t ht => ?_⟩
        · rw [hstep_snoc]
          by_cases htn : t = row.now.val
          · subst htn; rw [hzero_at_gt _ hlt]; simp only [↓reduceIte, Nat.zero_add]; omega
          · simp [htn, hstep0 t]
        · rw [hstep_snoc, hat', hzero_at_gt _ hlt]; simp only [↓reduceIte, Nat.zero_add]; exact hle'
        · rw [hat'] at ht
          have h1 : row.now.val < t := ht
          rw [bytesSent_snoc_sent, ht_now]
          cases t with
          | zero => omega
          | succ t =>
            simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.succ_eq_add_one, Nat.add_sub_cancel]
            rw [bytesSent_snoc_sent, ht_now]
            have hle1 : row.now.val ≤ t := by omega
            have hle2 : row.now.val ≤ t + 1 := by omega
            simp only [hle1, hle2, ↓reduceIte]
            have := htail0 (t + 1) (by omega)
            simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.succ_eq_add_one, Nat.add_sub_cancel] at this
            rw [this]
      · have hge : row.now.val ≤ row.send_cold.ts_bytes_at.val := by omega
        have heq_at : row.send_cold.ts_bytes_at.val = row.now.val := by omega
        obtain ⟨hat', hle'⟩ := hsame hge
        refine ⟨by rw [hat', hnow']; exact hat_le0, fun t => ?_, ?_, fun t ht => ?_⟩
        · rw [hstep_snoc]
          by_cases htn : t = row.now.val
          · subst htn; rw [← heq_at]; simp only [↓reduceIte]; omega
          · simp [htn, hstep0 t]
        · rw [hstep_snoc, hat', heq_at]; simp only [↓reduceIte]
          rw [← heq_at]; omega
        · rw [hat', heq_at] at ht
          rw [bytesSent_snoc_sent, ht_now]
          cases t with
          | zero => omega
          | succ t =>
            simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.succ_eq_add_one, Nat.add_sub_cancel]
            rw [bytesSent_snoc_sent, ht_now]
            have hle1 : row.now.val ≤ t := by omega
            have hle2 : row.now.val ≤ t + 1 := by omega
            simp only [hle1, hle2, ↓reduceIte]
            have := htail0 (t + 1) (by omega)
            simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.succ_eq_add_one, Nat.add_sub_cancel] at this
            rw [this]
  refine ⟨?_, htb', hcur_and_tail.1, hcur_and_tail.2.1, hcur_and_tail.2.2.1, hcur_and_tail.2.2.2, ?_⟩
  · intro hnss'
    have hnss0 : row.state ≠ .SynSent := by
      intro hss; apply hnss'
      have hss' : row.incarnation.state = .SynSent := hss
      rcases hcore.state_step with e | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩
      · exact e.trans hss'
      · rw [hss'] at e; cases e
      · rw [hss'] at e; cases e
      · rw [hss'] at e; cases e
    rw [TcpLayerTopTimersSendRfc.tsState_snoc_sent]
    cases hts : tsState inc.agreed inc.proto with
    | none => have := hsome0 hnss0; rw [hts] at this; cases this
    | some _ => rfl
  · intro tc htc'
    rw [TcpLayerTopTimersSendRfc.tsState_snoc_sent] at htc'
    cases hts0 : tsState inc.agreed inc.proto with
    | none => rw [hts0] at htc'; cases htc'
    | some tc0 =>
      rw [hts0] at htc'
      simp only [Option.map_some, Option.some.injEq] at htc'
      subst htc'
      obtain ⟨htsr0, hlas0, hlrm0, hval0, hlas_le0, _⟩ := htc0 tc0 hts0
      unfold tsAfterSend
      rw [hno_rst, Bool.not_false, Bool.and_true, htsr', hrc', hnow', hrn']
      cases ha : tx.seg.header.flags.ack with
      | true =>
        obtain ⟨hack_eq, hlas'⟩ := hack_val ha
        refine ⟨htsr0, by simp [hack_eq, show row'.last_ack_sent = row.recv.next from hlas'],
          hlrm0, hval0, by show row'.incarnation.last_ack_sent.val ≤ _; rw [hlas'], hedge_span⟩
      | false =>
        have hlas' := hno_ack_las ha
        refine ⟨htsr0, by simp [hlas0, show row'.last_ack_sent = row.last_ack_sent from hlas'],
          hlrm0, hval0, by show row'.incarnation.last_ack_sent.val ≤ _; rw [hlas']; exact hlas_le0,
          hedge_span⟩

/-- Corollary: `TsClockOk` after `Layer.emit` follows directly from `ts_sync_after_emit`. -/
theorem tsClockOk_after_emit (rb : Usize) (key : Std.Array U8 32#usize)
    (p : List Event) (tx : Tx)
    (hstep : ∀ t, bytesSent (p ++ [.sent tx]) t -
      (if t = 0 then 0 else bytesSent (p ++ [.sent tx]) (t - 1)) < 2147483648) :
    TsClockOk (tcpLocalConfigOf rb key).clock 0 (bytesSent (p ++ [.sent tx])) mslMs :=
  tsClockOk_of_ts_sync rb key (p ++ [.sent tx]) (fun t => by have := hstep t; omega)

end SeqStreamAndTsActiveFields

/-! ## Section 5: Keep-Alive, ZWP, Karn, Retransmission, & ECN Active Fields -/

section AliveKarnRetransEcnActiveFields

/-- `keepAlivesUnanswered` across `.sent tx`. -/
theorem keepAlivesUnanswered_snoc_sent (a : Agreed) (p : List Event) (tx : Tx) :
    keepAlivesUnanswered a (p ++ [.sent tx]) =
      if keepAliveForm (sndState a p) tx.seg then keepAlivesUnanswered a p + 1
      else keepAlivesUnanswered a p := by
  unfold keepAlivesUnanswered
  rw [TcpLayerTopHandshakeReclaim.withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- `lastKeepAliveTime` across `.sent tx`. -/
theorem lastKeepAliveTime_snoc_sent (a : Agreed) (p : List Event) (tx : Tx) :
    lastKeepAliveTime a (p ++ [.sent tx]) =
      if keepAliveForm (sndState a p) tx.seg then some tx.t
      else lastKeepAliveTime a p := by
  unfold lastKeepAliveTime
  rw [TcpLayerTopHandshakeReclaim.withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]

private theorem withPrefix_length (p : List Event) : (withPrefix p).length = p.length := by
  have haux : ∀ (pre xs : List Event), (withPrefixAux pre xs).length = xs.length := by
    intro pre xs; induction xs generalizing pre with
    | nil => rfl
    | cons e es ih => simp only [withPrefixAux, List.length_cons, ih]
  exact haux [] p

/-- `probesAnswered` across `.sent tx`:
- if `isEffProbe a p tx.seg = true`, `probesAnswered a (p ++ [.sent tx]) = false` (no ACK has
  arrived after this newest probe);
- otherwise, `probesAnswered a (p ++ [.sent tx]) = probesAnswered a p` (since `adoptedZero`
  depends only on `sndState.wnd`, which `.sent` preserves when `iss` is already set, or both
  are false when `iss = none`). -/
theorem probesAnswered_snoc_sent (a : Agreed) (p : List Event) (tx : Tx)
    (hw_eq : adoptedZero a (p ++ [.sent tx]) = adoptedZero a p) :
    probesAnswered a (p ++ [.sent tx]) =
      if isEffProbe a p tx.seg then false else probesAnswered a p := by
  unfold probesAnswered
  rw [hw_eq, TcpLayerTopHandshakeReclaim.withPrefix_snoc, List.filter_append, List.filter_cons,
    List.filter_nil]
  cases hp : isEffProbe a p tx.seg with
  | true =>
    simp only [hp, ↓reduceIte, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
      List.getLast?_singleton]
    have hdrop : (withPrefix p ++ [(p, Event.sent tx)]).drop (p.length + 1) = [] := by
      apply List.drop_eq_nil_of_le
      rw [List.length_append, List.length_singleton, withPrefix_length]
    rw [hdrop]; simp
  | false =>
    simp only [hp, Bool.false_eq_true, ↓reduceIte, List.append_nil]
    cases hl : ((withPrefix p).filter (fun pe => match pe.2 with
        | .sent x => isEffProbe a pe.1 x.seg | _ => false)).getLast? with
    | none => simp
    | some last =>
      have hmem : last ∈ withPrefix p :=
        (List.mem_filter.mp (List.mem_of_getLast? hl)).1
      have hlt : last.1.length < p.length := by
        have hle : ∀ (pre xs : List Event) (pe : List Event × Event),
            pe ∈ withPrefixAux pre xs → pe.1.length < pre.length + xs.length := by
          intro pre xs; induction xs generalizing pre with
          | nil => intro _ h; cases h
          | cons e es ih =>
            intro pe h
            rcases List.mem_cons.mp h with rfl | h'
            · simp
            · have := ih (pre ++ [e]) pe h'
              rw [List.length_append, List.length_singleton] at this
              simp only [List.length_cons]; omega
        simpa [withPrefix] using hle [] p last hmem
      have hle_len : last.1.length + 1 ≤ (withPrefix p).length := by
        rw [withPrefix_length]; omega
      simp only [List.drop_append_of_le_length hle_len, List.any_append]
      simp

/-- **Complete `RowMatchesInc.alive_sync` discharge** across `Layer.emit`
(pairing with `alive.Conn.idle_sent` and `output.Conn.sent_zwp`). -/
theorem alive_sync_after_emit {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row row' : conn.Conn Bf Rn}
    {inc : Inc Msg} {tx : Tx} {more : SendMore}
    (hft : HasFourTuple row.state)
    (hrm0 : RowMatchesInc lwB lwE l nm row inc)
    (hcore : SentCorePreserved row row')
    (ht_now : tx.t = row.now.val)
    (hka_step :
      (keepAliveForm (sndState inc.agreed inc.proto) tx.seg = true →
        row'.probes_unanswered.val ≤ row.probes_unanswered.val + 1 ∧
        (row.idle = .On → row.now.val ≤ row'.keep_alive_from.val)) ∧
      (keepAliveForm (sndState inc.agreed inc.proto) tx.seg = false →
        row'.probes_unanswered = row.probes_unanswered))
    (hlast_heard_eq : row'.last_heard = row.last_heard)
    (hka_from_mono : row.idle = .On → row.keep_alive_from.val ≤ row'.keep_alive_from.val)
    (hadopted_eq : adoptedZero inc.agreed (inc.proto ++ [.sent tx]) = adoptedZero inc.agreed inc.proto)
    (hzwp_step : row.state ≠ .TimeWait →
      (isEffProbe inc.agreed inc.proto tx.seg = true → row'.probe_answered = conn.Answered.No) ∧
      (isEffProbe inc.agreed inc.proto tx.seg = false → row'.probe_answered = row.probe_answered)) :
    let inc2 := Inc.appendOwn inc [.entry (.sent tx more)]
    HasFourTuple row'.state →
      row'.probes_unanswered.val ≤ keepAlivesUnanswered inc2.agreed inc2.proto ∧
      (row'.idle = conn.Idle.On →
        (∀ r ∈ (rxs inc2.proto).filter (fun r => r.d.action == .process), r.t ≤ row'.last_heard.val) ∧
        (∀ r ∈ (rxs inc2.proto).filter (fun r => r.d.action == .process), r.t ≤ row'.keep_alive_from.val) ∧
        (∀ t0, lastKeepAliveTime inc2.agreed inc2.proto = some t0 →
          t0 ≤ row'.keep_alive_from.val)) ∧
      (row'.state ≠ .TimeWait →
        ((row'.send.window = 0#u64 ∧ row'.probe_answered = conn.Answered.Yes) ↔
          probesAnswered inc2.agreed inc2.proto = true)) := by
  intro inc2 _
  have hproto2 : inc2.proto = inc.proto ++ [.sent tx] := by rw [appendOwn_proto]; rfl
  have hag2 : inc2.agreed = inc.agreed := rfl
  rw [hproto2, hag2]
  obtain ⟨hpu0, hidle0, hpa0⟩ := hrm0.alive_sync hft
  have hidle_eq : row'.idle = row.idle := hcore.idle_eq
  have htw_iff : row'.state = .TimeWait ↔ row.state = .TimeWait := by
    constructor
    · intro h; rcases hcore.state_step with e | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩
      · exact e.symm.trans h
      · change row'.incarnation.state = .TimeWait at h; rw [e] at h; cases h
      · change row'.incarnation.state = .TimeWait at h; rw [e] at h; cases h
      · change row'.incarnation.state = .TimeWait at h; rw [e] at h; cases h
    · intro h
      have h' : row.incarnation.state = .TimeWait := h
      rcases hcore.state_step with e | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩
      · exact e.trans h'
      · rw [h'] at e; cases e
      · rw [h'] at e; cases e
      · rw [h'] at e; cases e
  refine ⟨?_, ?_, ?_⟩
  · rw [keepAlivesUnanswered_snoc_sent]
    cases hka : keepAliveForm (sndState inc.agreed inc.proto) tx.seg with
    | true =>
      have := (hka_step.1 hka).1; simp only [↓reduceIte]; omega
    | false =>
      have := hka_step.2 hka; simp only [Bool.false_eq_true, ↓reduceIte]; rw [this]; exact hpu0
  · intro hid'
    have hid0 : row.idle = .On := hidle_eq.symm.trans hid'
    obtain ⟨hlh0, hkf0, hlt0⟩ := hidle0 hid0
    rw [TcpLayerTopTimersSendRfc.rxs_snoc_sent, hlast_heard_eq]
    refine ⟨hlh0, fun r hr => Nat.le_trans (hkf0 r hr) (hka_from_mono hid0), fun t0 ht0 => ?_⟩
    rw [lastKeepAliveTime_snoc_sent] at ht0
    cases hka : keepAliveForm (sndState inc.agreed inc.proto) tx.seg with
    | true =>
      simp only [hka, ↓reduceIte] at ht0
      obtain rfl := Option.some.inj ht0
      rw [ht_now]; exact (hka_step.1 hka).2 hid0
    | false =>
      simp only [hka, Bool.false_eq_true, ↓reduceIte] at ht0
      exact Nat.le_trans (hlt0 t0 ht0) (hka_from_mono hid0)
  · intro hntw'
    have hntw0 : row.state ≠ .TimeWait := fun h => hntw' (htw_iff.mpr h)
    rw [probesAnswered_snoc_sent _ _ _ hadopted_eq]
    have hwin_eq : row'.send.window = row.send.window := hcore.send_window_eq
    cases hp : isEffProbe inc.agreed inc.proto tx.seg with
    | true =>
      simp only [↓reduceIte, Bool.false_eq_true, iff_false, not_and]
      intro _; rw [(hzwp_step hntw0).1 hp]; intro hc; cases hc
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, hwin_eq, (hzwp_step hntw0).2 hp]
      exact hpa0 hntw0

/-- **Complete `RowMatchesInc.karn_sync` discharge** across `Layer.emit`
(covering both `karn.active = true` and `stamps = .Off → karn.active = false` across all
three arms of `output.Conn.sent_karn`). -/
theorem karn_sync_after_emit {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row row' : conn.Conn Bf Rn}
    {inc : Inc Msg} {pl : output.Plan} {tx : Tx} {more : SendMore} {end1 : U64}
    (hft : HasFourTuple row.state)
    (hrm0 : RowMatchesInc lwB lwE l nm row inc)
    (hcore : SentCorePreserved row row')
    (hcur : SentCursor row pl row' end1)
    (hno_rst : tx.seg.header.flags.rst = false)
    (ht_now : tx.t = row.now.val)
    (hseq : tx.seg.header.seq = UInt32.ofNat pl.seq.val)
    (hseglen : tx.seg.segLen = end1.val - pl.seq.val)
    (hkarn_step :
      if end1 ≠ pl.seq ∧ stampsIsOn row.agreed.stamps = false then
        if pl.seq.val < row.send.max.val then
          row'.karn.active = false
        else if row.karn.active = false then
          row'.karn = { seq := end1, sent_at := row.now, active := true }
        else row'.karn = row.karn
      else row'.karn = row.karn)
    (hiss_le_max : row.send.iss.val ≤ row.send.max.val)
    (hiss_lt_if_max : row.send.una.val < row.send.max.val → row.send.iss.val < row.send.max.val)
    (hmax_ge_una : row.send.una.val ≤ row.send.max.val)
    (hmax_span : row'.send.max.val - row.send.una.val < 2147483648)
    (hretrans_of_lt : end1 ≠ pl.seq → pl.seq.val < row.send.max.val →
      row.send.una.val ≤ pl.seq.val →
      retransmits inc.agreed inc.proto tx.seg (UInt32.ofNat pl.seq.val) = true)
    (hnew_disjoint : end1 ≠ pl.seq → row.send.max.val ≤ pl.seq.val →
      ∀ j z m, j < (entries inc.log).length → (entries inc.log)[j]? = some (.sent z m) →
        streamSend inc.agreed (proj ((entries inc.log).take j)) z.seg = true →
        ∀ y, occupies tx.seg y = true →
          (∀ k, j < k → k ≤ (entries inc.log).length →
            outstanding (sndState inc.agreed (proj ((entries inc.log).take k))) y = true) →
          occupies z.seg y = false)
    (huna_le_pl : end1 ≠ pl.seq → row.send.una.val ≤ pl.seq.val)
    (hzero_seq_le_max : end1 = pl.seq → pl.seq.val ≤ row.send.max.val)
    (hstamps_on_karn : row.agreed.stamps = .On → row.karn.active = false)
    (hretrans_not_sentOnce : end1 ≠ pl.seq → pl.seq.val < row.send.max.val →
      ¬ sentOnce inc.agreed (entries inc.log ++ [.sent tx more]) (entries inc.log).length tx)
    (hold_disjoint : end1 ≠ pl.seq → row.send.max.val ≤ pl.seq.val →
      ∀ s y, row.send.una.val ≤ y → y < row.send.max.val →
        occupies s (UInt32.ofNat y) = true →
        occupies tx.seg (UInt32.ofNat y) = false) :
    let inc2 := Inc.appendOwn inc [.entry (.sent tx more)]
    HasFourTuple row'.state →
      (row'.karn.active = true →
        let tr := entries inc2.log
        row'.send.una.val < row'.karn.seq.val ∧ row'.karn.seq.val ≤ row'.send.max.val ∧
        ∃ i s n, i < tr.length ∧ tr[i]? = some (.sent s n) ∧
          s.t = row'.karn.sent_at.val ∧
          streamSend inc2.agreed (proj (tr.take i)) s.seg = true ∧
          sentOnce inc2.agreed tr i s ∧
          occupies s.seg (UInt32.ofNat (row'.karn.seq.val - 1)) = true) ∧
      (row'.agreed.stamps = .Off → row'.karn.active = false →
        let tr := entries inc2.log
        ∀ i s n, i < tr.length → tr[i]? = some (.sent s n) →
          streamSend inc2.agreed (proj (tr.take i)) s.seg = true →
          sentOnce inc2.agreed tr i s →
          ∀ y : Nat, row'.send.una.val ≤ y → y < row'.send.max.val →
            occupies s.seg (UInt32.ofNat y) = true →
            (∃ k t r, i < k ∧ k < tr.length ∧ tr[k]? = some (.rtt t r)) ∨
            (∃ k e, i < k ∧ k < tr.length ∧ tr[k]? = some e ∧
              match e with
              | .lossDetected _ _ | .timerExpired _ => True
              | .sent z _ => ∃ y', retransmits inc2.agreed (proj (tr.take k)) z.seg y' = true
              | _ => False)) := by
  intro inc2 _
  have hent2 : entries inc2.log = entries inc.log ++ [.sent tx more] := by
    rw [appendOwn_entries]; rfl
  have hag2 : inc2.agreed = inc.agreed := rfl
  obtain ⟨hk_act0, hk_inact0⟩ := hrm0.karn_sync hft
  have huna' : row'.send.una = row.send.una := hcore.send_una_eq
  have hst' : row'.agreed.stamps = row.agreed.stamps := by
    show row'.incarnation.agreed.stamps = row.incarnation.agreed.stamps; rw [hcore.agreed_eq]
  have hmax_mono : row.send.max.val ≤ row'.send.max.val := by
    show row.incarnation.send.max.val ≤ row'.incarnation.send.max.val; rw [hcur.max_val]; omega
  -- Helper: `sentOnce` lifts across appending a segment that does not overlap any outstanding octet of `s`.
  have lift_sentOnce : ∀ (i : Nat) (s : Tx), i < (entries inc.log).length →
      sentOnce inc.agreed (entries inc.log) i s →
      (∀ y, occupies s.seg y = true →
        (∀ l0, i < l0 → l0 ≤ (entries inc.log).length →
          outstanding (sndState inc.agreed (proj ((entries inc.log).take l0))) y = true) →
        occupies tx.seg y = false) →
      sentOnce inc.agreed (entries inc.log ++ [.sent tx more]) i s := by
    intro i s hi hso hno_ov j hj hne z m hget hss y hy hout
    by_cases hjL : j < (entries inc.log).length
    · rw [List.getElem?_append_left hjL] at hget
      rw [List.take_append_of_le_length (Nat.le_of_lt hjL)] at hss
      apply hso j hjL hne z m hget hss y hy
      intro l0 hl1 hl2
      have := hout l0 hl1 hl2
      rwa [List.take_append_of_le_length (by omega)] at this
    · have hj_eq : j = (entries inc.log).length := by simp at hj; omega
      subst hj_eq
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero] at hget
      obtain ⟨rfl, rfl⟩ := Entry.sent.inj (Option.some.inj hget)
      apply hno_ov y hy
      intro l0 hl1 hl2
      have hmin : min i (entries inc.log).length = i := Nat.min_eq_left (Nat.le_of_lt hi)
      have hmax : max i (entries inc.log).length = (entries inc.log).length := Nat.max_eq_right (Nat.le_of_lt hi)
      have := hout l0 (by omega) (by omega)
      rwa [List.take_append_of_le_length hl2] at this
  have hstream_tx : end1 ≠ pl.seq → row.send.max.val ≤ pl.seq.val →
      streamSend inc.agreed inc.proto tx.seg = true := by
    intro hne hge_m
    unfold streamSend
    rw [hno_rst]
    simp only [Bool.not_false, Bool.true_and, Bool.not_eq_true']
    by_contra hka_ne
    have hka : keepAliveForm (sndState inc.agreed inc.proto) tx.seg = true :=
      Bool.eq_true_of_not_eq_false hka_ne
    unfold keepAliveForm at hka
    simp only [Bool.and_eq_true, beq_iff_eq] at hka
    have hsyn_acked : (sndState inc.agreed inc.proto).synAcked = true := hka.1.1.1.1.1.1.1.1
    have hlt_iss : row.send.iss.val < row.send.max.val := by
      by_contra hle_i
      have hmi : row.send.max.val = row.send.iss.val := by omega
      have hns := (hrm0.unsent_syn_no_syns hft hmi).1
      have hgen : ∀ (p : List Event), ourSyns p = [] →
          (sndState inc.agreed p).iss = none ∧ (sndState inc.agreed p).synAcked = false := by
        intro p hp; induction p using List.reverseRecOn with
        | nil => exact ⟨rfl, rfl⟩
        | append_singleton init e ih =>
          have hinit : ourSyns init = [] := by
            cases e with
            | sent t => rw [TcpLayerTopTimersSendRfc.ourSyns_snoc_sent] at hp; cases hs : t.seg.isSyn <;> simp [hs] at hp; exact hp
            | _ => simp only [ourSyns, txs, List.filterMap_append, List.filterMap_cons, List.filterMap_nil, Event.tx?, List.append_nil] at hp; exact hp
          obtain ⟨hi, hsa⟩ := ih hinit
          unfold sndState; rw [TcpLayerTopHandshakeReclaim.withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
          change (sndStep inc.agreed (sndState inc.agreed init) (init, e)).iss = none ∧
            (sndStep inc.agreed (sndState inc.agreed init) (init, e)).synAcked = false
          cases e with
          | sent t =>
            have hns_t : t.seg.isSyn = false := by
              rw [TcpLayerTopTimersSendRfc.ourSyns_snoc_sent] at hp; cases hs : t.seg.isSyn <;> simp [hs] at hp; rfl
            unfold sndStep; dsimp only; split
            · exact ⟨hi, hsa⟩
            · simp [hi, hns_t, hsa]
          | received _ => unfold sndStep; dsimp only; simp [hi, hsa]
          | _ => exact ⟨hi, hsa⟩
      rw [(hgen inc.proto hns).2] at hsyn_acked; cases hsyn_acked
    obtain ⟨_, huna0, hnxt0, _, _, _⟩ := hrm0.snd_sync hft hlt_iss
    have hu_eq : UInt32.ofNat row.send.una.val = UInt32.ofNat row.send.max.val := by
      rw [← huna0, ← hnxt0]; exact hka.1.1.1.1.1.1.1.2
    have huna_max : row.send.una.val = row.send.max.val := by
      have ht := congrArg UInt32.toNat hu_eq
      rw [UInt32.toNat_ofNat', UInt32.toNat_ofNat'] at ht
      have hmax_le' : row.send.max.val ≤ row'.send.max.val := hmax_mono
      omega
    have hseq_eq : tx.seg.header.seq = UInt32.ofNat row.send.max.val - 1 := by
      rw [← hnxt0]; exact hka.1.2
    rw [hseq] at hseq_eq
    have ht := congrArg UInt32.toNat hseq_eq
    rw [UInt32.toNat_sub, UInt32.toNat_ofNat', UInt32.toNat_ofNat'] at ht
    have h1n : (1 : UInt32).toNat = 1 := rfl
    rw [h1n] at ht
    have hpl_le : pl.seq.val ≤ row'.send.max.val := by
      show pl.seq.val ≤ row'.incarnation.send.max.val; rw [hcur.max_val, hcur.end_val]; omega
    omega
  rw [hent2, hag2]
  constructor
  · intro hact'
    dsimp only
    by_cases hcond : end1 ≠ pl.seq ∧ stampsIsOn row.agreed.stamps = false
    · rw [ite_eq_left hcond] at hkarn_step
      by_cases hlt_max : pl.seq.val < row.send.max.val
      · rw [ite_eq_left hlt_max] at hkarn_step
        rw [hkarn_step] at hact'; cases hact'
      · rw [ite_eq_right hlt_max] at hkarn_step
        have hge_max : row.send.max.val ≤ pl.seq.val := by omega
        by_cases hact0 : row.karn.active = false
        · rw [ite_eq_left hact0] at hkarn_step
          have hlt_end : pl.seq.val < end1.val := by
            have h1 : pl.seq.val ≤ end1.val := by rw [hcur.end_val]; omega
            have h2 : end1.val ≠ pl.seq.val := fun e => hcond.1 (UScalar.eq_of_val_eq e)
            omega
          have huna_lt : row'.send.una.val < row'.karn.seq.val := by
            rw [huna', hkarn_step]; dsimp only; have := huna_le_pl hcond.1; omega
          have hle_max' : row'.karn.seq.val ≤ row'.send.max.val := by
            show row'.karn.seq.val ≤ row'.incarnation.send.max.val
            rw [hkarn_step, hcur.max_val]; dsimp only; omega
          refine ⟨huna_lt, hle_max', (entries inc.log).length, tx, more, by simp, by simp,
            by rw [hkarn_step, ht_now], ?_, ?_, ?_⟩
          · rw [List.take_left' rfl]; exact hstream_tx hcond.1 hge_max
          · intro j hj hne z m hget hss y hy hout
            have hjL : j < (entries inc.log).length := by simp at hj; omega
            rw [List.getElem?_append_left hjL] at hget
            rw [List.take_append_of_le_length (Nat.le_of_lt hjL)] at hss
            apply hnew_disjoint hcond.1 hge_max j z m hjL hget hss y hy
            intro k hk1 hk2
            have hmin : min (entries inc.log).length j = j := Nat.min_eq_right (Nat.le_of_lt hjL)
            have hmax : max (entries inc.log).length j = (entries inc.log).length :=
              Nat.max_eq_left (Nat.le_of_lt hjL)
            have := hout k (by omega) (by omega)
            rwa [List.take_append_of_le_length hk2] at this
          · unfold occupies
            rw [hkarn_step, hseq, hseglen]
            dsimp only
            have hlen_pos : 0 < end1.val - pl.seq.val := by omega
            have hsub : (UInt32.ofNat (end1.val - 1) - UInt32.ofNat pl.seq.val).toNat =
                end1.val - 1 - pl.seq.val := by
              rw [UInt32.toNat_sub, UInt32.toNat_ofNat', UInt32.toNat_ofNat']
              have hle_m : end1.val ≤ row'.send.max.val := by
                show end1.val ≤ row'.incarnation.send.max.val; rw [hcur.max_val]; omega
              have huna_p := huna_le_pl hcond.1
              have hdiff : end1.val - 1 - pl.seq.val < 4294967296 := by omega
              have h1 : (end1.val - 1) % 4294967296 =
                  (pl.seq.val % 4294967296 + (end1.val - 1 - pl.seq.val)) % 4294967296 := by
                rw [Nat.mod_add_mod]; congr 1; omega
              rw [h1]; omega
            have hir : inRange32 (UInt32.ofNat pl.seq.val) (end1.val - pl.seq.val) (UInt32.ofNat (end1.val - 1)) =
                decide ((UInt32.ofNat (end1.val - 1) - UInt32.ofNat pl.seq.val).toNat < end1.val - pl.seq.val) := by
              rw [TcpLayerAcceptable.inRange32_eq, UInt32.toNat_sub]
              have hlt32 : (UInt32.ofNat pl.seq.val).toNat < 4294967296 := (UInt32.ofNat pl.seq.val).toBitVec.isLt
              congr 1; congr 1; congr 1; omega
            rw [hir, hsub, decide_eq_true_eq]
            omega
        · rw [ite_eq_right hact0] at hkarn_step
          have hact0_t : row.karn.active = true := Bool.eq_true_of_not_eq_false hact0
          obtain ⟨hu0, hm0, i, s, n, hi, hget, hst, hss, hso, hocc⟩ := hk_act0 hact0_t
          rw [hkarn_step, huna']
          refine ⟨hu0, Nat.le_trans hm0 hmax_mono, i, s, n, by simp; omega,
            by rw [List.getElem?_append_left hi]; exact hget, hst,
            by rw [List.take_append_of_le_length (Nat.le_of_lt hi)]; exact hss,
            lift_sentOnce i s hi hso (fun y hy hout => ?_), hocc⟩
          have hout_end := hout (entries inc.log).length hi (Nat.le_refl _)
          rw [List.take_length, show proj (entries inc.log) = inc.proto from rfl] at hout_end
          have hlt0 : row.send.una.val < row.send.max.val := by omega
          have hsnd0 := hrm0.snd_sync hft (hiss_lt_if_max hlt0)
          unfold outstanding at hout_end
          rw [hsnd0.2.1, hsnd0.2.2.1] at hout_end
          have ⟨_, hin⟩ := Bool.and_eq_true _ _ |>.mp hout_end
          have hir : inRange32 (UInt32.ofNat row.send.una.val)
                (UInt32.ofNat row.send.max.val - UInt32.ofNat row.send.una.val).toNat y =
              decide ((y - UInt32.ofNat row.send.una.val).toNat <
                (UInt32.ofNat row.send.max.val - UInt32.ofNat row.send.una.val).toNat) := by
            rw [TcpLayerAcceptable.inRange32_eq, UInt32.toNat_sub]
            have hlt32 : (UInt32.ofNat row.send.una.val).toNat < 4294967296 :=
              (UInt32.ofNat row.send.una.val).toBitVec.isLt
            congr 1; congr 1; congr 1
            change y.toNat + 4294967296 - (UInt32.ofNat row.send.una.val).toNat =
              2 ^ 32 - (UInt32.ofNat row.send.una.val).toNat + y.toNat
            omega
          rw [hir, decide_eq_true_eq] at hin
          have hdiff_m : row.send.max.val - row.send.una.val < 2147483648 := by omega
          have hsub_mu : (UInt32.ofNat row.send.max.val - UInt32.ofNat row.send.una.val).toNat =
              row.send.max.val - row.send.una.val := by
            rw [UInt32.toNat_sub, UInt32.toNat_ofNat', UInt32.toNat_ofNat']
            omega
          have hsub_y : (y - UInt32.ofNat row.send.una.val).toNat < row.send.max.val - row.send.una.val := by
            rwa [hsub_mu] at hin
          have hy_eq : y = UInt32.ofNat (row.send.una.val + (y - UInt32.ofNat row.send.una.val).toNat) := by
            apply UInt32.toNat_inj.mp
            rw [UInt32.toNat_ofNat', UInt32.toNat_sub, UInt32.toNat_ofNat']
            have hy_b : y.toNat < 2 ^ 32 := y.toBitVec.isLt
            omega
          rw [hy_eq] at hy ⊢
          exact hold_disjoint hcond.1 hge_max s.seg _ (Nat.le_add_right _ _) (by omega) hy
    · rw [ite_eq_right hcond] at hkarn_step
      have hact0_t : row.karn.active = true := by rw [← hkarn_step]; exact hact'
      obtain ⟨hu0, hm0, i, s, n, hi, hget, hst, hss, hso, hocc⟩ := hk_act0 hact0_t
      rw [hkarn_step, huna']
      refine ⟨hu0, Nat.le_trans hm0 hmax_mono, i, s, n, by simp; omega,
        by rw [List.getElem?_append_left hi]; exact hget, hst,
        by rw [List.take_append_of_le_length (Nat.le_of_lt hi)]; exact hss,
        lift_sentOnce i s hi hso (fun y hy _ => ?_), hocc⟩
      by_cases he : end1 = pl.seq
      · unfold occupies; rw [hseglen, he, Nat.sub_self]; unfold inRange32; simp
      · exfalso
        have hst_on : row.agreed.stamps = .On := by
          cases h : row.agreed.stamps with
          | On => rfl
          | Off => exact absurd ⟨he, by rw [h]⟩ hcond
        have := hstamps_on_karn hst_on
        rw [this] at hact0_t; cases hact0_t
  · -- Second conjunct: `row'.agreed.stamps = .Off → row'.karn.active = false → ...`
    intro hst_off' hinact'
    dsimp only
    intro i s n hi hget hss hso y hy1 hy2 hocc
    have hst_off : row.agreed.stamps = .Off := hst'.symm.trans hst_off'
    by_cases hne_end : end1 = pl.seq
    · -- `segLen = 0`: `row'.send.max = row.send.max`, `row'.karn = row.karn`, `tx` cannot be `s` (since `occupies tx.seg y = false`).
      have hnot_cond : ¬ (end1 ≠ pl.seq ∧ stampsIsOn row.agreed.stamps = false) := fun h => h.1 hne_end
      rw [ite_eq_right hnot_cond] at hkarn_step
      have hinact0 : row.karn.active = false := by rw [← hkarn_step]; exact hinact'
      have hiL : i < (entries inc.log).length := by
        by_contra hge
        have hi_eq : i = (entries inc.log).length := by simp at hi; omega
        subst hi_eq
        simp at hget
        obtain ⟨rfl, rfl⟩ := hget
        unfold occupies at hocc; rw [hseglen, hne_end, Nat.sub_self] at hocc
        unfold inRange32 at hocc; simp at hocc
      rw [List.getElem?_append_left hiL] at hget
      rw [List.take_append_of_le_length (Nat.le_of_lt hiL)] at hss
      have hso0 : sentOnce inc.agreed (entries inc.log) i s := by
        intro j hj hne z m hgj hssj y0 hy0 hout
        apply hso j (by simp; omega) hne z m (by rw [List.getElem?_append_left hj]; exact hgj)
          (by rw [List.take_append_of_le_length (Nat.le_of_lt hj)]; exact hssj) y0 hy0
        intro l0 hl1 hl2
        rw [List.take_append_of_le_length (by omega)]
        exact hout l0 hl1 hl2
      have hmax_eq : row'.send.max.val = row.send.max.val := by
        show row'.incarnation.send.max.val = row.incarnation.send.max.val
        have hlen0 : end1.val = pl.seq.val := congrArg UScalar.val hne_end
        have h1 : pl.seq.val ≤ row.incarnation.send.max.val := hzero_seq_le_max hne_end
        rw [hcur.max_val, hlen0]; omega
      rw [huna'] at hy1
      rw [hmax_eq] at hy2
      rcases hk_inact0 hst_off hinact0 i s n hiL hget hss hso0 y hy1 hy2 hocc with
        ⟨k, t, r, hk1, hk2, hgk⟩ | ⟨k, e, hk1, hk2, hgk, hmatch⟩
      · exact Or.inl ⟨k, t, r, hk1, by simp; omega, by rw [List.getElem?_append_left hk2]; exact hgk⟩
      · refine Or.inr ⟨k, e, hk1, by simp; omega, by rw [List.getElem?_append_left hk2]; exact hgk, ?_⟩
        cases e with
        | sent z m =>
          obtain ⟨y', hy'⟩ := hmatch
          exact ⟨y', by rw [List.take_append_of_le_length (Nat.le_of_lt hk2)]; exact hy'⟩
        | _ => exact hmatch
    · -- `end1 ≠ pl.seq` and `stamps = .Off`: since `row'.karn.active = false`, we MUST be in the retransmit arm (`pl.seq.val < row.send.max.val`)!
      have hcond : end1 ≠ pl.seq ∧ stampsIsOn row.agreed.stamps = false := ⟨hne_end, by rw [hst_off]⟩
      rw [ite_eq_left hcond] at hkarn_step
      by_cases hlt_max : pl.seq.val < row.send.max.val
      · -- Retransmission at index `(entries inc.log).length`!
        by_cases hiL : i < (entries inc.log).length
        · -- Every prior `i < length` is followed by the retransmission `tx` at `k = length`!
          refine Or.inr ⟨(entries inc.log).length, .sent tx more, hiL, by simp, by simp,
            UInt32.ofNat pl.seq.val, ?_⟩
          rw [List.take_left' rfl]
          exact hretrans_of_lt hne_end hlt_max (huna_le_pl hne_end)
        · exfalso
          have hi_eq : i = (entries inc.log).length := by simp at hi; omega
          subst hi_eq
          simp at hget
          obtain ⟨rfl, rfl⟩ := hget
          exact hretrans_not_sentOnce hne_end hlt_max hso
      · rw [ite_eq_right hlt_max] at hkarn_step
        by_cases hact0 : row.karn.active = false
        · rw [ite_eq_left hact0] at hkarn_step
          rw [hkarn_step] at hinact'; cases hinact'
        · rw [ite_eq_right hact0] at hkarn_step
          rw [hkarn_step] at hinact'; exact absurd hinact' hact0

/-- `stalledSince` across `.sent tx`. -/
theorem stalledSince_snoc_sent (a : Agreed) (tr : List (Entry Msg)) (tx : Tx) (m : SendMore) (y : UInt32) :
    stalledSince a (tr ++ [.sent tx m]) y =
      if streamSend a (proj tr) tx.seg && occupies tx.seg y then
        (stalledSince a tr y).or (some tx.t)
      else stalledSince a tr y := by
  unfold stalledSince
  rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- `probeTransmissions` across `.sent tx`. -/
theorem probeTransmissions_snoc_sent (a : Agreed) (tr : List (Entry Msg)) (tx : Tx) (m : SendMore) (y : UInt32) :
    probeTransmissions a (tr ++ [.sent tx m]) y =
      let acc := probeTransmissions a tr y
      if zeroWindowRegime a (proj tr) && !tx.seg.header.flags.syn &&
          streamSend a (proj tr) tx.seg && occupies tx.seg y then
        (acc.1 + 1, acc.2.or (some tx.t))
      else acc := by
  unfold probeTransmissions
  rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- `lastSend` across `.sent tx`. -/
theorem lastSend_snoc_sent (p : RtoProfile) (a : Agreed) (tr : List (Entry Msg)) (tx : Tx) (m : SendMore) (y : UInt32) :
    lastSend p a (tr ++ [.sent tx m]) y =
      if streamSend a (proj tr) tx.seg && occupies tx.seg y then
        some (tx.t, (rtoAfter p a tr).rto)
      else lastSend p a tr y := by
  unfold lastSend
  rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- **`RowMatchesInc.retrans_sync` discharge** across `Layer.emit` (all 4 conjuncts:
`stalledSince`, `outstanding_since = una_since` when idle-on, `rtoProbeSince`, and `r1_advised`).
A first send of a segment the layer below deferred keeps its probe clock. -/
theorem retrans_sync_after_emit {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row row' : conn.Conn Bf Rn}
    {inc : Inc Msg} {tx : Tx} {more : SendMore}
    (hft : HasFourTuple row.state)
    (hrm0 : RowMatchesInc lwB lwE l nm row inc)
    (hcore : SentCorePreserved row row')
    (ht_now : tx.t = row.now.val)
    (huna_lt_step : row.send.una.val < row.send.max.val →
      row'.retrans.una_since = row.retrans.una_since ∧
      (row.idle = .On → row'.outstanding_since = row.outstanding_since))
    (hfresh_stall : row.send.max.val = row.send.una.val → row.send.una.val < row'.send.max.val →
      stalledSince inc.agreed (entries inc.log) (UInt32.ofNat row.send.una.val) = none ∧
      streamSend inc.agreed inc.proto tx.seg = true ∧
      occupies tx.seg (UInt32.ofNat row.send.una.val) = true ∧
      row'.retrans.una_since = row.now ∧
      (row.idle = .On → row'.outstanding_since = row.now))
    (hprobe_step : row'.send.una.val < row'.send.max.val → row.send.window = 0#u64 →
      ((zeroWindowRegime inc.agreed inc.proto && !tx.seg.header.flags.syn &&
        streamSend inc.agreed inc.proto tx.seg && occupies tx.seg (UInt32.ofNat row.send.una.val)) = true →
        (row.retrans.probe_since = seq.FAR → row'.retrans.probe_since = row.now ∧ row.now ≠ seq.FAR) ∧
        (row.retrans.probe_since ≠ seq.FAR → row'.retrans.probe_since = row.retrans.probe_since)) ∧
      ((zeroWindowRegime inc.agreed inc.proto && !tx.seg.header.flags.syn &&
        streamSend inc.agreed inc.proto tx.seg && occupies tx.seg (UInt32.ofNat row.send.una.val)) = false →
        row'.retrans.probe_since = row.retrans.probe_since) ∧
      (row.send.max.val = row.send.una.val →
        rtoProbeSince inc.agreed (entries inc.log) (UInt32.ofNat row.send.una.val) =
          (if row.retrans.probe_since = seq.FAR then none else some row.retrans.probe_since.val)))
    (hr1_eq : row'.retrans.r1_advised = row.retrans.r1_advised)
    (hr1_fresh_false : row.send.max.val = row.send.una.val → row.retrans.r1_advised = false)
    (huna_le_max : row.send.una.val ≤ row.send.max.val)
    (hiss_lt_if_max : row.send.una.val < row.send.max.val → row.send.iss.val < row.send.max.val)
    (hout_snoc : row.send.una.val < row.send.max.val →
      outstanding (sndState inc.agreed (inc.proto ++ [.sent tx])) (UInt32.ofNat row.send.una.val) = true) :
    let inc2 := Inc.appendOwn inc [.entry (.sent tx more)]
    HasFourTuple row'.state → row'.send.una.val < row'.send.max.val →
      stalledSince inc2.agreed (entries inc2.log) (UInt32.ofNat row'.send.una.val) =
        some row'.retrans.una_since.val ∧
      (row'.idle = conn.Idle.On → row'.outstanding_since = row'.retrans.una_since) ∧
      (row'.send.window = 0#u64 →
        rtoProbeSince inc2.agreed (entries inc2.log) (UInt32.ofNat row'.send.una.val) =
          (if row'.retrans.probe_since = seq.FAR then none else some row'.retrans.probe_since.val)) ∧
      (row'.retrans.r1_advised = true →
        reportsOn tcpEndpointConfig (entries inc2.log) = true →
        ∃ k t, sameStall inc2.agreed (entries inc2.log) (UInt32.ofNat row'.send.una.val) k
          (entries inc2.log).length ∧
          reached inc2.agreed ((entries inc2.log).take k) (UInt32.ofNat row'.send.una.val) t
            (thresholds tcpEndpointConfig inc2.agreed ((entries inc2.log).take k)
              (UInt32.ofNat row'.send.una.val)).1 = true ∧
          (entries inc2.log)[k]? = some (.report t .excessiveRetransmission)) := by
  intro inc2 _ hlt'
  have hent2 : entries inc2.log = entries inc.log ++ [.sent tx more] := by
    rw [appendOwn_entries]; rfl
  have hag2 : inc2.agreed = inc.agreed := rfl
  have huna' : row'.send.una = row.send.una := hcore.send_una_eq
  have hidle' : row'.idle = row.idle := hcore.idle_eq
  have hwin' : row'.send.window = row.send.window := hcore.send_window_eq
  rw [hent2, hag2, huna', hidle', hwin']
  have probeAfter : row.send.window = 0#u64 →
      rtoProbeSince inc.agreed (entries inc.log) (UInt32.ofNat row.send.una.val) =
        (if row.retrans.probe_since = seq.FAR then none else some row.retrans.probe_since.val) →
      rtoProbeSince inc.agreed (entries inc.log ++ [.sent tx more]) (UInt32.ofNat row.send.una.val) =
        (if row'.retrans.probe_since = seq.FAR then none else some row'.retrans.probe_since.val) := by
    intro hw0 hpr0'
    obtain ⟨hpt, hpf, _⟩ := hprobe_step hlt' hw0
    simp only [rtoProbeSince] at hpr0' ⊢
    rw [deferredRtoOrigin_snoc_sent]
    generalize (((deferredRtoOrigin inc.agreed (entries inc.log)).filter
      (fun o => o.seq == UInt32.ofNat row.send.una.val)).bind (·.probe)) = D at hpr0' ⊢
    cases D with
    | some p =>
      simp only [Option.some_or] at hpr0' ⊢
      have hfar : row.retrans.probe_since ≠ seq.FAR := by
        intro h; rw [h] at hpr0'; simp at hpr0'
      have hsame : row'.retrans.probe_since = row.retrans.probe_since := by
        cases hc : (zeroWindowRegime inc.agreed inc.proto && !tx.seg.header.flags.syn &&
            streamSend inc.agreed inc.proto tx.seg && occupies tx.seg (UInt32.ofNat row.send.una.val)) with
        | true => exact (hpt hc).2 hfar
        | false => exact hpf hc
      rw [hsame]; exact hpr0'
    | none =>
      simp only [Option.none_or] at hpr0' ⊢
      rw [probeTransmissions_snoc_sent, show proj (entries inc.log) = inc.proto from rfl]
      cases hc : (zeroWindowRegime inc.agreed inc.proto && !tx.seg.header.flags.syn &&
          streamSend inc.agreed inc.proto tx.seg && occupies tx.seg (UInt32.ofNat row.send.una.val)) with
      | true =>
        simp only [↓reduceIte, hpr0']
        by_cases hfar : row.retrans.probe_since = seq.FAR
        · obtain ⟨hnow_ps, hne_far⟩ := (hpt hc).1 hfar
          simp [hfar, hnow_ps, hne_far, ht_now]
        · have hsame_ps := (hpt hc).2 hfar
          simp [hfar, hsame_ps]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, hpr0', hpf hc]
  by_cases hlt0 : row.send.una.val < row.send.max.val
  · obtain ⟨hs0, hos0, hpr0, hr10⟩ := hrm0.retrans_sync hft hlt0
    obtain ⟨hus_eq, hos_eq⟩ := huna_lt_step hlt0
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [stalledSince_snoc_sent, show proj (entries inc.log) = inc.proto from rfl, hs0, hus_eq]
      split <;> rfl
    · intro hid; rw [hos_eq hid, hus_eq, hos0 hid]
    · intro hw0
      exact probeAfter hw0 (hpr0 hw0)
    · intro hr1 hrep
      rw [hr1_eq] at hr1
      have hrep0 : reportsOn tcpEndpointConfig (entries inc.log) = true := by
        unfold reportsOn settingsNow at hrep ⊢
        rw [Settings.read_append, Settings.read_of_noSettings _ _ (by simp [Entry.setting])] at hrep
        exact hrep
      obtain ⟨k, t, hss, hreach, hget⟩ := hr10 hr1 hrep0
      have hkL : k < (entries inc.log).length := (List.getElem?_eq_some_iff.mp hget).1
      refine ⟨k, t, ?_, ?_, by rw [List.getElem?_append_left hkL]; exact hget⟩
      · unfold sameStall at hss ⊢
        have huna_end_eq : (sndState inc.agreed (proj (entries inc.log ++ [Entry.sent tx more]))).una =
            (sndState inc.agreed (proj (entries inc.log))).una := by
          have hproto_eq : proj (entries inc.log ++ [Entry.sent tx more]) = inc.proto ++ [.sent tx] := by
            simp [proj, List.filterMap_append, Entry.event?]; rfl
          rw [hproto_eq, show proj (entries inc.log) = inc.proto from rfl]
          have hsnd0 := hrm0.snd_sync hft (hiss_lt_if_max hlt0)
          exact sndState_una_snoc_sent_of_not_first_syn _ _ _ (Or.inl (by rw [hsnd0.1]; rfl))
        have htake_end : (entries inc.log ++ [Entry.sent tx more]).take (entries inc.log ++ [Entry.sent tx more]).length =
            entries inc.log ++ [Entry.sent tx more] := List.take_length
        refine ⟨by simp; omega, fun j hj1 hj2 => ?_, fun j r m hj1 hj2 hgj ha hp => ?_⟩
        · rw [htake_end, huna_end_eq]
          by_cases hjL : j ≤ (entries inc.log).length
          · rw [List.take_append_of_le_length hjL]
            have h1 := hss.2.1 j hj1 hjL
            rw [List.take_length] at h1
            exact h1
          · have hj_eq : j = (entries inc.log).length + 1 := by simp at hj2; omega
            subst hj_eq
            have hlen_eq : (entries inc.log ++ [Entry.sent tx more]).length = (entries inc.log).length + 1 := by simp
            rw [← hlen_eq, List.take_length]
            have hproto_eq : proj (entries inc.log ++ [Entry.sent tx more]) = inc.proto ++ [.sent tx] := by
              simp [proj, List.filterMap_append, Entry.event?]; rfl
            exact ⟨by rw [hproto_eq]; exact hout_snoc hlt0, huna_end_eq⟩
        · by_cases hjL : j < (entries inc.log).length
          · rw [List.getElem?_append_left hjL] at hgj
            rw [List.take_append_of_le_length (Nat.le_of_lt hjL), List.take_append_of_le_length (by omega)]
            exact hss.2.2 j r m hj1 hjL hgj ha hp
          · exfalso
            have hj_eq : j = (entries inc.log).length := by simp at hj2; omega
            subst hj_eq
            simp at hgj
      · rw [List.take_append_of_le_length (Nat.le_of_lt hkL)]; exact hreach
  · -- Fresh stall: `row.send.max.val = row.send.una.val` and `row.send.una.val < row'.send.max.val`.
    have hmu : row.send.max.val = row.send.una.val := by omega
    have hlt'_row : row.send.una.val < row'.send.max.val := by rw [← huna']; exact hlt'
    obtain ⟨hnone, hss_tx, hocc_tx, hus', hos'⟩ := hfresh_stall hmu hlt'_row
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [stalledSince_snoc_sent, show proj (entries inc.log) = inc.proto from rfl]
      simp only [hss_tx, hocc_tx, Bool.and_true, ↓reduceIte, hnone, Option.none_or, hus', ht_now]
    · intro hid; rw [hos' hid, hus']
    · intro hw0
      exact probeAfter hw0 ((hprobe_step hlt' hw0).2.2 hmu)
    · intro hr1; rw [hr1_eq, hr1_fresh_false hmu] at hr1; cases hr1

/-- **`RowMatchesInc.retrans_timer_ge_lastSend` discharge** across `Layer.emit`:
- when `tx` does NOT occupy `SND.UNA` (or is not a stream send), `lastSend` is unchanged and the
  retransmit timer is non-decreasing;
- when `tx` DOES occupy `SND.UNA` and arms/rearms `timers.retransmit := sat_add now rto_ms`,
  `t0 + r0 = now + rtoAfter.rto ≤ now + row.rtt.rto ≤ row'.timers.retransmit` (outside saturation). -/
theorem retrans_timer_ge_lastSend_after_emit {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row row' : conn.Conn Bf Rn}
    {inc : Inc Msg} {tx : Tx} {more : SendMore}
    (hft : HasFourTuple row.state)
    (hrm0 : RowMatchesInc lwB lwE l nm row inc)
    (hcore : SentCorePreserved row row')
    (ht_now : tx.t = row.now.val)
    (htimer_occ : streamSend inc.agreed inc.proto tx.seg = true →
      occupies tx.seg (UInt32.ofNat row.send.una.val) = true →
      row'.timers.retransmit ≠ seq.FAR →
      (row.now.val : Rat) + (rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log)).rto ≤
        (row'.timers.retransmit.val : Rat))
    (htimer_keep : (streamSend inc.agreed inc.proto tx.seg &&
        occupies tx.seg (UInt32.ofNat row.send.una.val)) = false →
      row.send.una.val < row.send.max.val →
      row'.timers.retransmit ≠ seq.FAR →
      row.timers.retransmit ≠ seq.FAR ∧ row.timers.retransmit.val ≤ row'.timers.retransmit.val)
    (hfresh_occ : row.send.una.val = row.send.max.val → row.send.una.val < row'.send.max.val →
      streamSend inc.agreed inc.proto tx.seg = true ∧
      occupies tx.seg (UInt32.ofNat row.send.una.val) = true)
    (huna_le_max : row.send.una.val ≤ row.send.max.val) :
    let inc2 := Inc.appendOwn inc [.entry (.sent tx more)]
    HasFourTuple row'.state →
      row'.timers.retransmit ≠ seq.FAR →
      row'.send.una.val < row'.send.max.val →
      ∀ t0 r0,
        lastSend tcpEndpointConfig.rto inc2.agreed (entries inc2.log)
          (UInt32.ofNat row'.send.una.val) = some (t0, r0) →
        (t0 : Rat) + r0 ≤ (row'.timers.retransmit.val : Rat) := by
  intro inc2 _ hne_far hlt' t0 r0 hls
  have hent2 : entries inc2.log = entries inc.log ++ [.sent tx more] := by
    rw [appendOwn_entries]; rfl
  have hag2 : inc2.agreed = inc.agreed := rfl
  have huna' : row'.send.una = row.send.una := hcore.send_una_eq
  rw [hent2, hag2, huna', lastSend_snoc_sent, show proj (entries inc.log) = inc.proto from rfl] at hls
  cases hc : (streamSend inc.agreed inc.proto tx.seg && occupies tx.seg (UInt32.ofNat row.send.una.val)) with
  | true =>
    simp only [hc, ↓reduceIte] at hls
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hls)
    obtain ⟨hss, hocc⟩ := Bool.and_eq_true _ _ |>.mp hc
    rw [ht_now]
    exact htimer_occ hss hocc hne_far
  | false =>
    simp only [hc, Bool.false_eq_true, ↓reduceIte] at hls
    have hlt0 : row.send.una.val < row.send.max.val := by
      by_contra hge
      have heq : row.send.una.val = row.send.max.val := by omega
      obtain ⟨hss, hocc⟩ := hfresh_occ heq (by rw [← huna']; exact hlt')
      rw [hss, hocc] at hc; cases hc
    obtain ⟨hne0, hle⟩ := htimer_keep hc hlt0 hne_far
    have hprev := hrm0.retrans_timer_ge_lastSend hft hne0 hlt0 t0 r0 hls
    have hle_rat : (row.timers.retransmit.val : Rat) ≤ (row'.timers.retransmit.val : Rat) := by
      exact_mod_cast hle
    exact le_trans hprev hle_rat

/-- Exact ECT codepoint characterization for `conn.Conn.tx_tos` (RFC 3168 §§5, 6.1.1, 6.1.5, 6.1.6):
`tos % 4 = 2` (ECT(0)) iff ECN is agreed, neither SYN nor RST is set, text is positive,
`seq ≥ send.max` (new data, never a retransmission), and `send.window > 0` (never a ZWP). -/
theorem tx_tos_ect_iff {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (seqNo text : U64) (flags tos : U8)
    (h : conn.Conn.tx_tos iR iM eR eM row seqNo text flags = ok tos) :
    (tos.val % 4 = 2) ↔
      (row.incarnation.agreed.ecn = .On ∧
        (flags &&& (arrive.SYN ||| arrive.RST)) = 0#u8 ∧
        0 < text.val ∧
        row.incarnation.send.max.val ≤ seqNo.val ∧
        0 < row.incarnation.send.window.val) := by
  have hmod_from_bits : ∀ n : Nat, n.testBit 0 = false →
      (n.testBit 1 = false → n % 4 = 0) ∧ (n.testBit 1 = true → n % 4 = 2) := by
    intro n h0
    have h0' : n % 2 = 0 := by
      have : n.testBit 0 = (n % 2 == 1) := by
        simp [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]
      rw [this, beq_eq_false_iff_ne] at h0
      omega
    have h1_eq : n.testBit 1 = ((n / 2) % 2 == 1) := by
      simp [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]
    constructor
    · intro h1; rw [h1_eq, beq_eq_false_iff_ne] at h1; omega
    · intro h1; rw [h1_eq, beq_iff_eq] at h1; omega
  have hmod0 : ∀ x : U8, (x &&& 252#u8).val % 4 = 0 := by
    intro x; rw [UScalar.val_and]
    have h252 : (252#u8 : U8).val = 252 := rfl
    rw [h252]
    have h0 : (x.val &&& 252).testBit 0 = false := by
      rw [Nat.testBit_and]; have : (252 : Nat).testBit 0 = false := rfl; rw [this, Bool.and_false]
    have h1 : (x.val &&& 252).testBit 1 = false := by
      rw [Nat.testBit_and]; have : (252 : Nat).testBit 1 = false := rfl; rw [this, Bool.and_false]
    exact (hmod_from_bits (x.val &&& 252) h0).1 h1
  have hmod2 : ∀ x : U8, ((x &&& 252#u8) ||| 2#u8).val % 4 = 2 := by
    intro x; rw [UScalar.val_or, UScalar.val_and]
    have h252 : (252#u8 : U8).val = 252 := rfl
    have h2v : (2#u8 : U8).val = 2 := rfl
    rw [h252, h2v]
    have h0 : ((x.val &&& 252) ||| 2).testBit 0 = false := by
      rw [Nat.testBit_or, Nat.testBit_and]
      have h252_0 : (252 : Nat).testBit 0 = false := rfl
      have h2_0 : (2 : Nat).testBit 0 = false := rfl
      rw [h252_0, h2_0, Bool.and_false, Bool.false_or]
    have h1 : ((x.val &&& 252) ||| 2).testBit 1 = true := by
      rw [Nat.testBit_or]; have : (2 : Nat).testBit 1 = true := rfl; rw [this, Bool.or_true]
    exact (hmod_from_bits ((x.val &&& 252) ||| 2) h0).2 h1
  unfold conn.Conn.tx_tos at h
  obtain ⟨b, hb, h⟩ := bind_ok_inv h
  cases hecn : row.incarnation.agreed.ecn with
  | Off =>
    rw [hecn] at hb; obtain rfl := ok_inj hb
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain rfl := ok_inj h
    have h0 := hmod0 row.settings.tos
    constructor
    · intro h2; omega
    · rintro ⟨hc, _⟩; cases hc
  | On =>
    rw [hecn] at hb; obtain rfl := ok_inj hb
    simp only [↓reduceIte, lift, bind_ok] at h
    by_cases hcond : (flags &&& (arrive.SYN ||| arrive.RST)) = 0#u8 ∧
        0 < text.val ∧ row.incarnation.send.max.val ≤ seqNo.val ∧ 0 < row.incarnation.send.window.val
    · have hb_t : (((decide (text > 0#u64) && decide (¬ ((flags &&& (arrive.SYN ||| arrive.RST)) != 0#u8) = true)) &&
          decide (seqNo >= row.incarnation.send.max)) && decide (row.incarnation.send.window > 0#u64)) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq, TcpLayerTopTimersTickRow.uscalar_gt_iff,
          TcpLayerTopTimersTickRow.uscalar_ge_iff, bne_iff_ne, not_not]
        exact ⟨⟨⟨hcond.2.1, hcond.1⟩, hcond.2.2.1⟩, hcond.2.2.2⟩
      rw [ite_eq_left hb_t] at h
      obtain rfl := ok_inj h
      exact ⟨fun _ => ⟨rfl, hcond⟩, fun _ => hmod2 row.settings.tos⟩
    · have hb_f : ¬ (((decide (text > 0#u64) && decide (¬ ((flags &&& (arrive.SYN ||| arrive.RST)) != 0#u8) = true)) &&
          decide (seqNo >= row.incarnation.send.max)) && decide (row.incarnation.send.window > 0#u64)) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq, TcpLayerTopTimersTickRow.uscalar_gt_iff,
          TcpLayerTopTimersTickRow.uscalar_ge_iff, bne_iff_ne, not_not]
        intro h'; exact hcond ⟨h'.1.1.2, h'.1.1.1, h'.1.2, h'.2⟩
      rw [ite_eq_right hb_f] at h
      obtain rfl := ok_inj h
      have h0 := hmod0 row.settings.tos
      exact ⟨fun h2 => by omega, fun ⟨_, hc⟩ => absurd hc hcond⟩

/-- No segment is a window probe (`isProbe`, RFC 3168 §6.1.6) while the
native send window is open: `isProbe` reads the effective window, which
`snd_sync` ties to `send.window` once a window is adopted, and before that
nothing is a probe. -/
theorem isProbe_false_of_window_pos {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (hft : HasFourTuple row.state)
    (hrm0 : RowMatchesInc lwB lwE l nm row inc)
    (hiss_max : row.send.iss.val < row.send.max.val)
    (hntw : row.state ≠ .TimeWait)
    (hwin : 0 < row.send.window.val) (s : Segment) :
    isProbe inc.agreed inc.proto s = false := by
  obtain ⟨_, _, _, _, _, hwnd, -⟩ := hrm0.snd_sync hft hiss_max
  unfold isProbe effectiveWindow
  dsimp only
  cases hwd : (sndState inc.agreed inc.proto).wnd with
  | none => simp
  | some w =>
    obtain ⟨_, _, heff⟩ := hwnd hntw w.1 w.2.1 w.2.2 hwd
    have hne : row.send.window.val ≠ 0 := by omega
    simp [heff, hne]

/-- The segment carries new data exactly when at least one octet extends the stream. -/
theorem newData_iff_newOctets_pos (a : Agreed) (p : List Event) (s : Segment) :
    newData a p s = true ↔ 0 < newOctets a p s := by
  cases rst : s.header.flags.rst <;> cases ka : keepAliveForm (sndState a p) s <;>
    simp [newData, newOctets, streamSend, rst, ka, List.any_eq_true,
      List.length_pos_iff_exists_mem, List.mem_filter]

/-- The native sender marks eligible text with ECT(0), independently of the
Diffserv bits. It never emits ECT(1). -/
theorem tx_tos_ect_zero_of_ect {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (seqNo text : U64) (flags tos : U8)
    (run : conn.Conn.tx_tos iR iM eR eM row seqNo text flags = ok tos)
    (ect : (tos.val % 4 == 2 || tos.val % 4 == 1) = true) :
    tos.val % 4 = 2 := by
  have low : (tos &&& 3#u8).val = tos.val % 4 := by
    rw [UScalar.val_and, show (3#u8 : U8).val = 2 ^ 2 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  have exactCode := TcpLayerSackEcn.tx_tos_ecn_rfc iR iM eR eM row seqNo text flags tos run
  simp only [Bool.or_eq_true, beq_iff_eq] at ect
  cases setting : row.incarnation.agreed.ecn with
  | Off =>
    have tosOff := exactCode.1 setting
    have zero : (tos &&& 3#u8).val = 0 := by
      rw [tosOff]
      simp only [UScalar.val_and, Nat.and_assoc]
      rw [show (252#u8 : U8).val &&& (3#u8 : U8).val = 0 by decide, Nat.and_zero]
    omega
  | On =>
    obtain ⟨_, marked, unmarked⟩ := exactCode.2 setting
    by_cases eligible : 0 < text.val ∧ (flags &&& (arrive.SYN ||| arrive.RST)) = 0#u8 ∧
        row.incarnation.send.max.val ≤ seqNo.val ∧ 0 < row.incarnation.send.window.val
    · have value := congrArg UScalar.val (marked.mpr eligible)
      rw [low] at value
      exact value
    · have zero := congrArg UScalar.val (unmarked eligible)
      rw [low] at zero
      change tos.val % 4 = 0 at zero
      omega

/-- Once the SYN is acknowledged, the adopted effective window determines data probes. -/
theorem isProbe_iff_zero_window_of_synAcked {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (hft : HasFourTuple row.state) (hrm0 : RowMatchesInc lwB lwE l nm row inc)
    (hissMax : row.send.iss.val < row.send.max.val)
    (hissUna : row.send.iss.val < row.send.una.val) (hntw : row.state ≠ .TimeWait)
    (s : Segment) (text : s.data ≠ []) :
    isProbe inc.agreed inc.proto s = true ↔ row.send.window.val = 0 := by
  obtain ⟨_, _, _, acked, _, window, -⟩ := hrm0.snd_sync hft hissMax
  have synAcked : (sndState inc.agreed inc.proto).synAcked = true :=
    acked.trans (decide_eq_true hissUna)
  have someWindow := TcpLayerTopTimersRtoRfc.sndState_wnd_isSome_of_synAcked
    inc.agreed inc.proto synAcked
  cases hw : (sndState inc.agreed inc.proto).wnd with
  | none => simp [hw] at someWindow
  | some w =>
    obtain ⟨_, _, eff⟩ := window hntw w.1 w.2.1 w.2.2 hw
    cases data : s.data with
    | nil => exact (text data).elim
    | cons byte bytes => simp [isProbe, effectiveWindow, hw, eff, data]

/-- An emitted ECT codepoint identifies a new non-probe data send. -/
theorem ect_clears_cwr {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    {row : conn.Conn B E} {plan : output.Plan} {tos : U8}
    {a : Agreed} {p : List Event} {tx : Tx}
    (run : conn.Conn.tx_tos bR bM eR eM row plan.seq plan.text plan.flags = ok tos)
    (wireEct : tx.ect = (tos.val % 4 == 2 || tos.val % 4 == 1))
    (synBit : tx.seg.header.flags.syn = plan.flags.val.testBit 1)
    (newCount : newOctets a p tx.seg =
      plan.seq.val + plan.text.val - max row.send.max.val plan.seq.val)
    (probeZero : 0 < plan.text.val → row.send.max.val < plan.seq.val + plan.text.val →
      (isProbe a p tx.seg = true ↔ row.send.window.val = 0)) :
    tx.ect = true →
      (!tx.seg.header.flags.syn && newData a p tx.seg && !isProbe a p tx.seg) = true := by
  intro ect
  rw [wireEct] at ect
  have code := tx_tos_ect_zero_of_ect bR bM eR eM row plan.seq plan.text plan.flags tos run ect
  obtain ⟨_, flags, text, start, window⟩ :=
    (tx_tos_ect_iff bR bM eR eM row plan.seq plan.text plan.flags tos run).mp code
  have noSyn : tx.seg.header.flags.syn = false := by
    rw [synBit]
    have bits := congrArg (fun value : U8 => value.val.testBit 1) flags
    rw [UScalar.val_and, Nat.testBit_and] at bits
    have mask : ((arrive.SYN ||| arrive.RST).val).testBit 1 = true := by
      unfold arrive.SYN arrive.RST
      decide
    rw [mask, Bool.and_true] at bits
    exact bits
  have newData : newData a p tx.seg = true := by
    rw [newData_iff_newOctets_pos, newCount, Nat.max_eq_right start]
    omega
  have noProbe : isProbe a p tx.seg = false := by
    apply Bool.eq_false_iff.mpr
    intro probes
    have extendsStream : row.send.max.val < plan.seq.val + plan.text.val := by
      change row.incarnation.send.max.val < _
      omega
    have zero := (probeZero text extendsStream).mp probes
    change row.incarnation.send.window.val = 0 at zero
    omega
  simp [noSyn, newData, noProbe]

/-- `RowMatchesInc.ecn_sync` across `Layer.emit`. -/
theorem ecn_sync_after_emit {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row row' : conn.Conn Bf Rn}
    {inc : Inc Msg} {pl : output.Plan} {tx : Tx} {more : SendMore} {end1 : U64}
    (hft : HasFourTuple row.state)
    (hrm0 : RowMatchesInc lwB lwE l nm row inc)
    (hcore : SentCorePreserved row row')
    (hcur : SentCursor row pl row' end1)
    (hect_ecn : tx.ect = true → row.agreed.ecn = .On)
    (hect_clear_cwr : tx.ect = true →
      (!tx.seg.header.flags.syn && newData inc.agreed inc.proto tx.seg &&
        !isProbe inc.agreed inc.proto tx.seg) = true)
    (hacked_flight_le_sentNew : row.send.una.val < row.ecn.reduced_until.val →
      0 < newOctets inc.agreed inc.proto tx.seg →
      ackedStreamOffset inc.agreed inc.proto + (row.ecn.reduced_until.val - row.send.una.val) ≤
        sentNew inc.agreed (entries inc.log))
    (hecn_setup_ecn : tx.seg.isEcnSetup = true →
      ((peerSyns inc.proto).any (·.isEcnSetup) = true ∨
        (!(peerSyns inc.proto).any (·.isNonEcnSetup) = true ∧ (peerSyn inc.proto).isSome = true)) →
      row.agreed.ecn = .On)
    (hcwr_step :
      let clearCwr : Bool :=
        !tx.seg.header.flags.syn && newData inc.agreed inc.proto tx.seg &&
        !isProbe inc.agreed inc.proto tx.seg
      (row.agreed.ecn = .On →
        row'.ecn.cwr_owed = if clearCwr then false else row.ecn.cwr_owed) ∧
      (row.agreed.ecn = .Off → row'.ecn.cwr_owed = row.ecn.cwr_owed))
    (hece_eq : row'.ecn.ece_owed = row.ecn.ece_owed)
    (hhold_eq : row'.ecn.timer_hold = row.ecn.timer_hold)
    (hru_eq : row'.ecn.reduced_until = row.ecn.reduced_until)
    (htimer_ge : row.state ≠ .TimeWait → row.ecn.timer_hold = true →
      row.timers.retransmit.val ≤ row'.timers.retransmit.val)
    (hnew_octets : newOctets inc.agreed inc.proto tx.seg =
      pl.seq.val + pl.text.val - max row.send.max.val pl.seq.val)
    (newTextSynSent : 0 < newOctets inc.agreed inc.proto tx.seg →
      row.send.iss.val < row.send.max.val)
    (hde_mono : (TcpLayerTier1.eceDataEnd row.send).val ≤
      (TcpLayerTier1.eceDataEnd row'.send).val)
    (hdata_end : newOctets inc.agreed inc.proto tx.seg = 0 ∨
      pl.seq.val + pl.text.val ≤ (TcpLayerTier1.eceDataEnd row'.send).val)
    (hde_le : max (TcpLayerTier1.eceDataEnd row'.send).val (row'.send.iss.val + 1) ≤
      max (TcpLayerTier1.eceDataEnd row.send).val (row.send.iss.val + 1) +
        newOctets inc.agreed inc.proto tx.seg) :
    let inc2 := Inc.appendOwn inc [.entry (.sent tx more)]
    HasFourTuple row'.state →
      (ectEver inc2.proto = true → row'.agreed.ecn = .On) ∧
      (ecnMayMark inc2.proto = true → row'.agreed.ecn = .On) ∧
      (ecnRequired inc2.proto = true → (peerSyn inc2.proto).isSome = true → row'.agreed.ecn = .On) ∧
      (eceOn inc2.proto = true ↔ row'.ecn.ece_owed = true) ∧
      (cwrPending inc2.agreed inc2.proto = true → row'.ecn.cwr_owed = true) ∧
      (row'.ecn.cwr_owed = true → ectEver inc2.proto = true →
        cwrPending inc2.agreed inc2.proto = true) ∧
      ((row'.send.una.val < row'.ecn.reduced_until.val ∨
          (TcpLayerTier1.eceDataEnd row'.send).val ≤ row'.ecn.reduced_until.val) →
        reducedThisWindow inc2.agreed (entries inc2.log) = true) ∧
      (row'.state ≠ .TimeWait →
        let tr := entries inc2.log
        ∀ i x m, tr[i]? = some (.received x m) → x.d.action = .process →
          x.seg.header.flags.ece = true → ecnMayMark (proj (tr.take i)) = true →
          reducedThisWindow inc2.agreed (tr.take i) = false →
          ∀ c, congestionNow (tr.take i) = some c → c.cwnd ≤ c.smss →
          (∀ j, i < j → j < tr.length → ∀ e', tr[j]? = some e' →
            e'.ecnHoldExpiry? = none) →
          row'.ecn.timer_hold = true ∧
          min ((x.t : Rat) + rtoAtReaction tcpEndpointConfig.rto inc2.agreed tr i)
            (seq.FAR.val : Rat) ≤ (row'.timers.retransmit.val : Rat)) ∧
      ((row'.send.una.val < row'.ecn.reduced_until.val ∨
          (TcpLayerTier1.eceDataEnd row'.send).val ≤ row'.ecn.reduced_until.val) →
        ∃ off, lastReductionOffset inc2.agreed (entries inc2.log) = some off ∧
          (row'.send.una.val < row'.ecn.reduced_until.val →
            sentNew inc2.agreed (entries inc2.log) ≤ off ∨
            ackedStreamOffset inc2.agreed inc2.proto +
              (row'.ecn.reduced_until.val - row'.send.una.val) ≤ off) ∧
          ((TcpLayerTier1.eceDataEnd row'.send).val ≤ row'.ecn.reduced_until.val →
            sentNew inc2.agreed (entries inc2.log) ≤ off)) ∧
      row'.ecn.reduced_until.val ≤ TcpLayerTier1.ecnReductionCeiling row'.send ∧
      MarkerCovers (row'.agreed.ecn = .On ∨ row'.state = .SynSent) inc2.agreed (entries inc2.log)
        (TcpLayerTier1.eceDataEnd row'.send).val row'.send.iss.val row'.ecn.reduced_until.val := by
  intro inc2 _
  have hent2 : entries inc2.log = entries inc.log ++ [.sent tx more] := by
    rw [appendOwn_entries]; rfl
  have hproto2 : inc2.proto = inc.proto ++ [.sent tx] := by rw [appendOwn_proto]; rfl
  have hag2 : inc2.agreed = inc.agreed := rfl
  obtain ⟨hect0, hmm0, hreq0, hece0, hcwr1, hcwr2, hrtw0, hrec0, hoff0, hru_le0, hcov0⟩ :=
    hrm0.ecn_sync hft
  have hecn_eq : row'.agreed.ecn = row.agreed.ecn := by
    show row'.incarnation.agreed.ecn = row.incarnation.agreed.ecn; rw [hcore.agreed_eq]
  have huna' : row'.send.una = row.send.una := hcore.send_una_eq
  have hmax_mono : row.send.max.val ≤ row'.send.max.val := by
    show row.incarnation.send.max.val ≤ row'.incarnation.send.max.val; rw [hcur.max_val]; omega
  have htw_iff : row'.state = .TimeWait ↔ row.state = .TimeWait := by
    constructor
    · intro h; rcases hcore.state_step with e | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩
      · exact e.symm.trans h
      · change row'.incarnation.state = .TimeWait at h; rw [e] at h; cases h
      · change row'.incarnation.state = .TimeWait at h; rw [e] at h; cases h
      · change row'.incarnation.state = .TimeWait at h; rw [e] at h; cases h
    · intro h
      have h' : row.incarnation.state = .TimeWait := h
      rcases hcore.state_step with e | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩
      · exact e.trans h'
      · rw [h'] at e; cases e
      · rw [h'] at e; cases e
      · rw [h'] at e; cases e
  have hlro_eq : lastReductionOffset inc.agreed (entries inc.log ++ [.sent tx more]) =
      lastReductionOffset inc.agreed (entries inc.log) := by
    unfold lastReductionOffset
    rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  have hack_off_eq : ackedStreamOffset inc.agreed (inc.proto ++ [.sent tx]) =
      ackedStreamOffset inc.agreed inc.proto := by
    unfold ackedStreamOffset
    rw [TcpLayerTopHandshakeReclaim.withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    dsimp only
    cases hi : (sndState inc.agreed inc.proto).iss with
    | none => simp
    | some _ =>
      have huna : (sndStep inc.agreed (sndState inc.agreed inc.proto) (inc.proto, .sent tx)).una =
          (sndState inc.agreed inc.proto).una := by
        rw [← TcpLayerTopTimersSendRfc.sndState_snoc_sent]
        exact sndState_una_snoc_sent_of_not_first_syn _ _ _ (Or.inl (by simp [hi]))
      have hlt_f : lt32 (sndState inc.agreed inc.proto).una (sndState inc.agreed inc.proto).una = false := by
        rw [← TcpProtoSpec.SerialEquivalence.lt32_eq]
        unfold TcpProtoSpec.Before.lt32
        simp
      simp [huna, hlt_f]
  have hsn_eq : sentNew inc.agreed (entries inc.log ++ [.sent tx more]) =
      sentNew inc.agreed (entries inc.log) + newOctets inc.agreed inc.proto tx.seg := by
    unfold sentNew
    rw [TcpLayerUser.prefixes_snoc, List.map_append, List.sum_append]
    rfl
  rw [hent2, hproto2, hag2, hecn_eq, hece_eq, hhold_eq, hru_eq, huna']
  have h1 : ectEver (inc.proto ++ [.sent tx]) = true → row.agreed.ecn = .On := by
    rw [TcpLayerTopTimersSendRfc.ectEver_snoc_sent, Bool.or_eq_true]
    rintro (h | h); exact hect0 h; exact hect_ecn h
  have h2 : ecnMayMark (inc.proto ++ [.sent tx]) = true → row.agreed.ecn = .On := by
    unfold ecnMayMark
    rw [TcpLayerTopTimersSendRfc.txs_snoc_sent, TcpLayerTopTimersSendRfc.peerSyns_snoc_sent,
      List.any_append, List.any_append]
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff,
      List.any_cons, List.any_nil, Bool.or_false]
    rintro ⟨⟨⟨hsetup | htx_setup, hpeer⟩, hno_non, _⟩, hpeer_no_non⟩
    · exact hmm0 (by unfold ecnMayMark; simp [hsetup, hpeer, hno_non, hpeer_no_non])
    · exact hecn_setup_ecn htx_setup (Or.inl hpeer)
  have h3 : ecnRequired (inc.proto ++ [.sent tx]) = true →
      (peerSyn (inc.proto ++ [.sent tx])).isSome = true → row.agreed.ecn = .On := by
    rw [TcpLayerTopTimersSendRfc.peerSyn_snoc_sent]
    unfold ecnRequired
    rw [TcpLayerTopTimersSendRfc.txs_snoc_sent, TcpLayerTopTimersSendRfc.peerSyns_snoc_sent, List.any_append]
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.any_cons, List.any_nil,
      Bool.or_false]
    rintro ⟨hsetup | htx_setup, hpeer⟩ hpeer_seen
    · exact hreq0 (by unfold ecnRequired; simp [hsetup, hpeer]) hpeer_seen
    · exact hecn_setup_ecn htx_setup (Or.inr ⟨by simp [hpeer], hpeer_seen⟩)
  have h4 : eceOn (inc.proto ++ [.sent tx]) = true ↔ row.ecn.ece_owed = true := by
    rw [TcpLayerTopTimersSendRfc.eceOn_snoc_sent]; exact hece0
  have h5 : cwrPending inc.agreed (inc.proto ++ [.sent tx]) = true → row'.ecn.cwr_owed = true := by
    rw [TcpLayerTopTimersSendRfc.cwrPending_snoc_sent]
    cases hcl : (!tx.seg.header.flags.syn && newData inc.agreed inc.proto tx.seg &&
        !isProbe inc.agreed inc.proto tx.seg) with
    | true => simp
    | false =>
      intro hcp
      cases hecn : row.agreed.ecn with
      | On => rw [hcwr_step.1 hecn]; simp only [hcl, Bool.false_eq_true, ↓reduceIte]; exact hcwr1 hcp
      | Off => rw [hcwr_step.2 hecn]; exact hcwr1 hcp
  have h6 : row'.ecn.cwr_owed = true → ectEver (inc.proto ++ [.sent tx]) = true →
      cwrPending inc.agreed (inc.proto ++ [.sent tx]) = true := by
    intro hcwr' hect'
    have hon : row.agreed.ecn = .On := h1 hect'
    rw [hcwr_step.1 hon] at hcwr'
    rw [TcpLayerTopTimersSendRfc.cwrPending_snoc_sent]
    cases hcl : (!tx.seg.header.flags.syn && newData inc.agreed inc.proto tx.seg &&
        !isProbe inc.agreed inc.proto tx.seg) with
    | true => simp only [hcl, ↓reduceIte] at hcwr'; cases hcwr'
    | false =>
      simp only [hcl, Bool.false_eq_true, ↓reduceIte] at hcwr' ⊢
      rw [TcpLayerTopTimersSendRfc.ectEver_snoc_sent, Bool.or_eq_true] at hect'
      rcases hect' with hold_ect | htx_ect
      · exact hcwr2 hcwr' hold_ect
      · have := hect_clear_cwr htx_ect
        rw [this] at hcl; cases hcl
  have h10 : (row.send.una.val < row.ecn.reduced_until.val ∨
        (TcpLayerTier1.eceDataEnd row'.send).val ≤ row.ecn.reduced_until.val) →
      ∃ off, lastReductionOffset inc.agreed (entries inc.log ++ [.sent tx more]) = some off ∧
        (row.send.una.val < row.ecn.reduced_until.val →
          sentNew inc.agreed (entries inc.log ++ [.sent tx more]) ≤ off ∨
          ackedStreamOffset inc.agreed (inc.proto ++ [.sent tx]) +
            (row.ecn.reduced_until.val - row.send.una.val) ≤ off) ∧
        ((TcpLayerTier1.eceDataEnd row'.send).val ≤ row.ecn.reduced_until.val →
          sentNew inc.agreed (entries inc.log ++ [.sent tx more]) ≤ off) := by
    intro hdisj
    have hdisj0 : row.send.una.val < row.ecn.reduced_until.val ∨
        (TcpLayerTier1.eceDataEnd row.send).val ≤ row.ecn.reduced_until.val :=
      hdisj.imp id (fun h => Nat.le_trans hde_mono h)
    obtain ⟨off, hoff, h_u, h_m⟩ := hoff0 hdisj0
    refine ⟨off, by rw [hlro_eq]; exact hoff, fun hlt_u => ?_, fun hle_m => ?_⟩
    · rw [hack_off_eq, hsn_eq]
      rcases h_u hlt_u with hsn | ha
      · rcases Nat.eq_zero_or_pos (newOctets inc.agreed inc.proto tx.seg) with empty | positive
        · exact Or.inl (by omega)
        · have := hacked_flight_le_sentNew hlt_u positive
          exact Or.inr (by omega)
      · exact Or.inr ha
    · rw [hsn_eq]
      have hno_new : newOctets inc.agreed inc.proto tx.seg = 0 := by
        rcases hdata_end with h0 | hle
        · exact h0
        · by_contra nonzero
          have sent := newTextSynSent (Nat.pos_of_ne_zero nonzero)
          have marker : row.ecn.reduced_until.val ≤ row.send.max.val := by
            simpa only [TcpLayerTier1.ecnReductionCeiling_eq_max sent] using hru_le0
          have hmax_le : row.send.max.val ≤ max row.send.max.val pl.seq.val := Nat.le_max_left _ _
          apply nonzero
          rw [hnew_octets]
          exact Nat.sub_eq_zero_of_le (hle.trans (hle_m.trans (marker.trans hmax_le)))
      have := h_m (Nat.le_trans hde_mono hle_m)
      omega
  have h7 : (row.send.una.val < row.ecn.reduced_until.val ∨
        (TcpLayerTier1.eceDataEnd row'.send).val ≤ row.ecn.reduced_until.val) →
      reducedThisWindow inc.agreed (entries inc.log ++ [.sent tx more]) = true := by
    intro hdisj
    obtain ⟨off, hoff, h_u, h_m⟩ := h10 hdisj
    unfold reducedThisWindow
    rw [hoff]
    simp only [decide_eq_true_eq]
    have hproj_eq : proj (entries inc.log ++ [Entry.sent tx more]) = inc.proto ++ [.sent tx] := by
      simp [proj, List.filterMap_append, Entry.event?]; rfl
    rw [hproj_eq]
    rcases hdisj with hlt_u | hle_m
    · rcases h_u hlt_u with hsn | ha
      · exact Or.inr hsn
      · left
        have hpos : 0 < row.ecn.reduced_until.val - row.send.una.val := by omega
        omega
    · exact Or.inr (h_m hle_m)
  -- The send keeps the last reduction and `reduced_until`; the data end, from
  -- ISS + 1, moves by at most the new data sent.
  have h11 : MarkerCovers (row.agreed.ecn = .On ∨ row'.state = .SynSent) inc.agreed
      (entries inc.log ++ [.sent tx more]) (TcpLayerTier1.eceDataEnd row'.send).val
      row'.send.iss.val row.ecn.reduced_until.val := by
    intro g off hoff
    rw [hlro_eq] at hoff
    have hG : row.agreed.ecn = .On ∨ row.state = .SynSent := by
      refine g.imp id (fun h => ?_)
      rcases hcore.state_step with e | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩
      · exact e.symm.trans h
      · change row'.incarnation.state = .SynSent at h; rw [e] at h; cases h
      · change row'.incarnation.state = .SynSent at h; rw [e] at h; cases h
      · change row'.incarnation.state = .SynSent at h; rw [e] at h; cases h
    have hc := hcov0 hG off hoff
    have hd := hde_le
    rw [hsn_eq]
    generalize max (TcpLayerTier1.eceDataEnd row.send).val (row.send.iss.val + 1) = X at hc hd
    generalize max (TcpLayerTier1.eceDataEnd row'.send).val (row'.send.iss.val + 1) = X' at hd ⊢
    omega
  refine ⟨h1, h2, h3, h4, h5, h6, h7, ?_, h10,
    hru_le0.trans (TcpLayerTier1.ecnReductionCeiling_mono hcore.send_iss_eq.symm hmax_mono), h11⟩
  · intro hntw'
    dsimp only
    intro i x m hget hact hece hmm hrtw c hcong hcwnd hno_exp
    have hntw0 : row.state ≠ .TimeWait := fun h => hntw' (htw_iff.mpr h)
    have hiL : i < (entries inc.log).length := by
      have hi_lt : i < (entries inc.log ++ [Entry.sent tx more]).length := by
        by_contra hge
        rw [List.getElem?_eq_none (by omega)] at hget
        cases hget
      by_contra hge
      have hi_eq : i = (entries inc.log).length := by simp at hi_lt; omega
      subst hi_eq
      simp at hget
    rw [List.getElem?_append_left hiL] at hget
    rw [List.take_append_of_le_length (Nat.le_of_lt hiL)] at hmm hrtw hcong
    obtain ⟨hh0, hrto0⟩ := hrec0 hntw0 i x m hget hact hece hmm hrtw c hcong hcwnd
      (fun j hj1 hj2 e' hge => hno_exp j hj1 (by simp; omega) e' (by rw [List.getElem?_append_left hj2]; exact hge))
    have htw_le : ∀ (xs : List (Entry Msg)), (xs.takeWhile Entry.isReaction).length ≤ xs.length := by
      intro xs; induction xs with
      | nil => exact Nat.le_refl 0
      | cons e es ih =>
        unfold List.takeWhile; cases Entry.isReaction e <;> simp; omega
    have hre_lt : reactionEnd (entries inc.log) i ≤ (entries inc.log).length := by
      unfold reactionEnd; dsimp only
      have h1 := htw_le ((entries inc.log).drop (i + 1))
      rw [List.length_drop] at h1; omega
    have hre_eq : reactionEnd (entries inc.log ++ [Entry.sent tx more]) i = reactionEnd (entries inc.log) i := by
      unfold reactionEnd; dsimp only
      rw [List.drop_append_of_le_length (by omega), List.takeWhile_append]
      split
      · rename_i htw_eq; simp [Entry.isReaction]; rw [List.length_drop] at htw_eq; exact htw_eq.symm
      · rfl
    have hrto_eq : rtoAtReaction tcpEndpointConfig.rto inc.agreed (entries inc.log ++ [Entry.sent tx more]) i =
        rtoAtReaction tcpEndpointConfig.rto inc.agreed (entries inc.log) i := by
      unfold rtoAtReaction; rw [hre_eq, List.take_append_of_le_length hre_lt]
    have hle_rat : (row.timers.retransmit.val : Rat) ≤ (row'.timers.retransmit.val : Rat) := by
      exact_mod_cast htimer_ge hntw0 hh0
    exact ⟨hh0, by rw [hrto_eq]; exact le_trans hrto0 hle_rat⟩

end AliveKarnRetransEcnActiveFields

/-! ## Section 6: `owed_sync` (+ Witness), `cong_sync`, Wire `SendRules`, & `RowReads` -/

section OwedCongSendRulesAndRowReads

private theorem owedStep_sent_no_rst (a : Agreed) (o : List Reply) (p : List Event) (tx : Tx)
    (hno_rst : tx.seg.header.flags.rst = false) :
    TcpProtoSpec.owedStep a o (p, .sent tx) =
      match o with
      | [] => []
      | r :: rest => rest.filter (fun q => !r.coalesces tx.seg q) := by
  unfold TcpProtoSpec.owedStep; dsimp only; rw [hno_rst]; rfl

/-- A valid non-RST send answers the queue head. A SYN-ACK covers each
ordinary ACK behind it because its wire acknowledgment is RCV.NXT. -/
theorem owed_sync_after_emit {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row row' : conn.Conn Bf Rn}
    {inc : Inc Msg} {tx : Tx} {more : SendMore} {net : Network} {cfg : LocalConfig}
    (hft : HasFourTuple row.state)
    (hrm0 : RowMatchesInc lwB lwE l nm row inc)
    (hno_rst : tx.seg.header.flags.rst = false)
    (valid : ∀ pe ∈ withPrefix (inc.proto ++ [.sent tx]), EventOk net cfg inc.agreed pe)
    (wireAck : tx.seg.header.flags.ack = true →
      tx.seg.header.ack = UInt32.ofNat row.recv.next.val) :
    let inc2 := Inc.appendOwn inc [.entry (.sent tx more)]
    HasFourTuple row'.state →
      ∀ r ∈ owedReplies inc2.agreed inc2.proto,
        (∃ n, r = .ack n ∧ row'.ack_owed = true ∧ le32 n (UInt32.ofNat row'.recv.next.val) = true ∧
          (UInt32.ofNat row'.recv.next.val - n).toNat + (row'.recv.edge.val - row'.recv.next.val) <
            2147483648) ∨
        (r = .ackData ∧ row'.ack_owed = true) ∨
        (r = .synAck ∧ row'.send.next = row'.send.iss) := by
  intro inc2 _ r hr
  have hproto2 : inc2.proto = inc.proto ++ [.sent tx] := by rw [appendOwn_proto]; rfl
  have hag2 : inc2.agreed = inc.agreed := rfl
  rw [hproto2, hag2, TcpLayerTopTimersSendRfc.owedReplies_snoc_sent,
    owedStep_sent_no_rst _ _ _ _ hno_rst] at hr
  have validPre : ∀ pe ∈ withPrefix inc.proto, EventOk net cfg inc.agreed pe := fun pe mem =>
    valid pe (by rw [TcpProtoSpec.HostCalls.Uniq.withPrefix_snoc]; exact List.mem_append_left _ mem)
  have sentOk : SendOk net cfg inc.agreed inc.proto tx :=
    (valid (inc.proto, .sent tx) (by rw [TcpProtoSpec.HostCalls.Uniq.withPrefix_snoc]; simp)).2.2.2.2.2.2
  have ordered := TcpProtoSpec.Replies.owedSynAck_ordered inc.proto validPre
  have disjoint := (TcpProtoSpec.Replies.owedHandshakeReplies_disjoint inc.proto validPre).2
  cases ho : owedReplies inc.agreed inc.proto with
  | nil => rw [ho] at hr; cases hr
  | cons head rest =>
    rw [ho] at hr ordered
    dsimp only at hr
    have notReset : ∀ o, Reply.rst o ∉ head :: rest := by
      rw [← ho]
      exact hrm0.no_owed_rst
    have noSynAck : Reply.synAck ∉ rest := by
      intro mem
      obtain ⟨seg, eq⟩ := (List.pairwise_cons.mp ordered).1 .synAck mem rfl
      exact notReset seg (eq ▸ List.mem_cons_self)
    obtain ⟨mem, kept⟩ := List.mem_filter.mp hr
    have old := hrm0.owed_sync hft r (ho ▸ List.mem_cons_of_mem _ mem)
    cases head with
    | rst seg => exact False.elim (notReset seg List.mem_cons_self)
    | ack n0 | ackData =>
      rcases old with ⟨n, rfl, _, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact Bool.noConfusion kept
      · exact Bool.noConfusion kept
      · exact False.elim (noSynAck mem)
    | synAck =>
      rcases old with ⟨n, rfl, _, covers⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
      · have reply := sentOk.2.1.2.2.1
        rw [ho] at reply
        rcases reply with ⟨syn, ack, _, fin⟩ | ⟨rst, _⟩ | ⟨rst, _⟩
        · simp [Reply.coalesces, syn, ack, hno_rst, fin, wireAck ack, covers] at kept
        · rw [hno_rst] at rst
          cases rst
        · rw [hno_rst] at rst
          cases rst
      · exact False.elim (disjoint (ho ▸ List.mem_cons_self) (ho ▸ List.mem_cons_of_mem _ mem))
      · exact False.elim (noSynAck mem)

/-- **`RowMatchesInc.cong_sync` preservation** across `Layer.emit`
(covers all 11 conjuncts of `cong_sync`, including `congestionNow`, `mss` bounds, `dupAcks`,
`recovery`/`inRecovery`, `lossEpisode` + `RoundLast`/`RoundSync`, `rtoRecoveryPoint`,
`rx_ack_window`, `rowPreviousLoss`, `rowAvoidanceHistory`, and `rowRepairHistory`). -/
theorem cong_sync_preserved_after_emit {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row row' : conn.Conn Bf Rn}
    {inc : Inc Msg} {pl : output.Plan} {tx : Tx} {more : SendMore} {end1 : U64}
    (hft : HasFourTuple row.state)
    (hrm0 : RowMatchesInc lwB lwE l nm row inc)
    (hcore : SentCorePreserved row row')
    (hcur : SentCursor row pl row' end1)
    (hcong_eq : row'.congestion = row.congestion)
    (hprev_loss_step : rowPreviousLoss row' (Inc.appendOwn inc [.entry (.sent tx more)]))
    (hprior_occ_lt_max : ∀ i s n, i < (entries inc.log).length →
      (entries inc.log)[i]? = some (.sent s n) →
      streamSend inc.agreed (proj ((entries inc.log).take i)) s.seg = true →
      ∀ y, row.send.una.val ≤ y → y < row'.send.max.val →
        occupies s.seg (UInt32.ofNat y) = true → y < row.send.max.val)
    (hround_step : established inc.agreed inc.proto = true →
      ∀ ep, (lossEpisode inc.agreed (entries inc.log)).1 = some ep →
        row'.send_cold.loss_flight = row.send_cold.loss_flight ∧
        row'.send_cold.ep_seg_budget = row.send_cold.ep_seg_budget ∧
        (row'.send_cold.ep_seg_sent.val > 0 →
          row'.send_cold.ep_last_seq.val < row'.send.max.val ∧
          RoundLast inc.agreed (entries inc.log ++ [.sent tx more])
            row'.send_cold.ep_last_seq.val row'.send_cold.ep_last_at.val) ∧
        RoundSync inc.agreed (entries inc.log ++ [.sent tx more]) ep
          row'.send.una.val row'.send.max.val
          row'.send_cold.ep_seg_sent.val row'.send_cold.ep_seg_budget.val) :
    let inc2 := Inc.appendOwn inc [.entry (.sent tx more)]
    HasFourTuple row'.state → established inc2.agreed inc2.proto = true →
      (∃ c, congestionNow (entries inc2.log) = some c ∧
        c.cwnd = row'.congestion.cwnd.val ∧
        c.ssthresh = row'.congestion.ssthresh.val ∧
        c.smss = row'.congestion.mss.val) ∧
      row'.agreed.send_mss.val ≤ row'.congestion.mss.val ∧
      row'.congestion.mss.val ≤
        min inc2.agreed.sendMss (match row'.ends.network with | .V4 _ _ => 1460 | .V6 _ _ => 1220) -
          (match row'.agreed.stamps with | .On => 12 | .Off => 0) ∧
      (row'.congestion.duplicate_acks.val ≥ 3 ↔ dupAcks inc2.agreed (entries inc2.log) ≥ 3) ∧
      (row'.congestion.duplicate_acks.val < 3 →
        row'.congestion.duplicate_acks.val = dupAcks inc2.agreed (entries inc2.log)) ∧
      (row'.congestion.recovery = .Fast ↔
        (inRecovery inc2.agreed (entries inc2.log) = true ∨
         (lossEpisode inc2.agreed (entries inc2.log)).1.isSome = true)) ∧
      (inRecovery inc2.agreed (entries inc2.log) = true →
        (lossEpisode inc2.agreed (entries inc2.log)).1.isSome = true) ∧
      (∀ ep, (lossEpisode inc2.agreed (entries inc2.log)).1 = some ep →
        ep.recover = UInt32.ofNat (row'.congestion.recover.val + 1) ∧
        ep.flight = row'.send_cold.loss_flight.val ∧
        row'.send.una.val ≤ row'.congestion.recover.val + 1 ∧
        row'.congestion.recover.val + 1 ≤ row'.send.max.val ∧
        row'.send_cold.ep_seg_budget.val ≤ max (ep.segments / 2) 1 ∧
        (row'.send_cold.ep_seg_sent.val > 0 → row'.send_cold.ep_last_seq.val < row'.send.max.val ∧
          RoundLast inc2.agreed (entries inc2.log) row'.send_cold.ep_last_seq.val row'.send_cold.ep_last_at.val) ∧
        RoundSync inc2.agreed (entries inc2.log) ep row'.send.una.val row'.send.max.val
          row'.send_cold.ep_seg_sent.val row'.send_cold.ep_seg_budget.val) ∧
      ((rtoRecoveryPoint inc2.agreed (entries inc2.log) ≠ none →
          row'.send.una.val ≤ row'.congestion.recover.val + 1) ∧
        (∀ rp, rtoRecoveryPoint inc2.agreed (entries inc2.log) = some rp →
          rp = UInt32.ofNat (row'.congestion.recover.val + 1) ∧
          row'.congestion.recover.val + 1 ≤ row'.send.max.val)) ∧
      (row'.has_rx_ack_window = true ↔
        ((rxs inc2.proto).filter (fun r => r.d.action == .process && r.seg.header.flags.ack)).isEmpty = false) ∧
      (∀ r, ((rxs inc2.proto).filter (fun r => r.d.action == .process && r.seg.header.flags.ack)).getLast? = some r →
        row'.last_rx_ack_window.val = r.seg.header.window.toNat) ∧
      rowCongestionHistory row' inc2 := by
  intro inc2 _ hest'
  have hent2 : entries inc2.log = entries inc.log ++ [.sent tx more] := by
    rw [appendOwn_entries]; rfl
  have hproto2 : inc2.proto = inc.proto ++ [.sent tx] := by rw [appendOwn_proto]; rfl
  have hag2 : inc2.agreed = inc.agreed := rfl
  have hest0 : established inc.agreed inc.proto = true := by
    rw [hproto2, hag2, TcpLayerTopTimersSendRfc.established_snoc_sent] at hest'; exact hest'
  obtain ⟨hc0, hm1, hm2, hd1, hd2, hrec1, hrec2, hep0, hrto0, hrx1, hrx2, hhist0⟩ :=
    hrm0.cong_sync hft hest0
  have hcn_eq : congestionNow (entries inc.log ++ [.sent tx more]) = congestionNow (entries inc.log) := by
    unfold congestionNow; simp [List.filterMap_append]
  have hdup_eq : dupAcks inc.agreed (entries inc.log ++ [.sent tx more]) = dupAcks inc.agreed (entries inc.log) := by
    unfold dupAcks
    rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  have hir_eq : inRecovery inc.agreed (entries inc.log ++ [.sent tx more]) = inRecovery inc.agreed (entries inc.log) := by
    unfold inRecovery
    rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  have hle1_eq : (lossEpisode inc.agreed (entries inc.log ++ [.sent tx more])).1 =
      (lossEpisode inc.agreed (entries inc.log)).1 := by
    unfold lossEpisode
    rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    generalize List.foldl _ (none, none) (prefixes (entries inc.log)) = acc
    obtain ⟨a1, a2⟩ := acc
    cases a1 with
    | some ep => rfl
    | none =>
      cases a2 with
      | none => rfl
      | some w => dsimp only; split <;> [split <;> rfl; rfl]
  have hrto_eq : rtoRecoveryPoint inc.agreed (entries inc.log ++ [.sent tx more]) =
      rtoRecoveryPoint inc.agreed (entries inc.log) := by
    unfold rtoRecoveryPoint
    rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  have huna' : row'.send.una = row.send.una := hcore.send_una_eq
  have hmax_mono : row.send.max.val ≤ row'.send.max.val := by
    show row.incarnation.send.max.val ≤ row'.incarnation.send.max.val; rw [hcur.max_val]; omega
  have hag_eq : row'.agreed = row.agreed := hcore.agreed_eq
  have hends_eq : row'.ends = row.ends := hcore.ends_eq
  have hhas_rx : row'.has_rx_ack_window = row.has_rx_ack_window := hcore.has_rx_ack_window_eq
  have hlast_rx : row'.last_rx_ack_window = row.last_rx_ack_window := hcore.last_rx_ack_window_eq
  -- `rowAvoidanceHistory` and `rowRepairHistory`: appending `.sent tx more` adds 0 to `caSum`/`gSum`!
  have havoid' : rowAvoidanceHistory row' inc2 := by
    unfold rowAvoidanceHistory
    rw [hent2, hag2, hcong_eq, huna']
    dsimp only
    intro i s n hi hget hss y hy1 hy2 hocc
    have hlenA : (entries inc.log ++ [Entry.sent tx more]).length = (entries inc.log).length + 1 := by simp
    have hz : ∀ k, (entries inc.log).length ≤ k → k < (entries inc.log).length + 1 →
        (match (entries inc.log ++ [Entry.sent tx more])[k]?,
            congestionNow ((entries inc.log ++ [Entry.sent tx more]).take k) with
          | some (.congestion _ c), some pc =>
            if cubicOn ((entries inc.log ++ [Entry.sent tx more]).take k) = false ∧
                pc.ssthresh ≤ pc.cwnd ∧ caGrowth inc.agreed ((entries inc.log ++ [Entry.sent tx more]).take k) = true
            then c.cwnd - pc.cwnd else 0
          | _, _ => 0) = 0 := by
      intro k hk1 hk2
      have hk_eq : k = (entries inc.log).length := by omega
      subst hk_eq; simp
    by_cases hiL : i < (entries inc.log).length
    · rw [List.getElem?_append_left hiL] at hget
      rw [List.take_append_of_le_length (Nat.le_of_lt hiL)] at hss
      by_cases hy_old : y < row.send.max.val
      · obtain ⟨o1, o2⟩ := hhist0.2.1 i s n hiL hget hss y hy1 hy_old hocc
        let F : Nat → Nat := fun k =>
          match (entries inc.log ++ [Entry.sent tx more])[k]?,
              congestionNow ((entries inc.log ++ [Entry.sent tx more]).take k) with
          | some (Entry.congestion _ c), some pc =>
            if cubicOn ((entries inc.log ++ [Entry.sent tx more]).take k) = false ∧
                pc.ssthresh ≤ pc.cwnd ∧ caGrowth inc.agreed ((entries inc.log ++ [Entry.sent tx more]).take k) = true
            then c.cwnd - pc.cwnd else 0
          | _, _ => 0
        let G : Nat → Nat := fun k =>
          match (entries inc.log)[k]?, congestionNow ((entries inc.log).take k) with
          | some (Entry.congestion _ c), some pc =>
            if cubicOn ((entries inc.log).take k) = false ∧
                pc.ssthresh ≤ pc.cwnd ∧ caGrowth inc.agreed ((entries inc.log).take k) = true
            then c.cwnd - pc.cwnd else 0
          | _, _ => 0
        have heq := repairHist_sum_append (entries inc.log).length 1 i F G
          (fun k hk => by
            dsimp only [F, G]
            rw [List.getElem?_append_left hk, List.take_append_of_le_length (Nat.le_of_lt hk)]
            cases (entries inc.log)[k]? with
            | none => rfl
            | some e => cases e <;> cases congestionNow ((entries inc.log).take k) <;> rfl)
          hz
        have hM := repairHist_maxSmss_append (entries inc.log) [Entry.sent tx more] i
        rw [hlenA] at hM ⊢
        change (row.congestion.round_end.val ≤ y →
            (((List.range ((entries inc.log).length + 1)).filter (fun k => decide (i < k ∧ k ≤ (entries inc.log).length + 1 - 1))).map F).sum = 0) ∧
          (y < row.congestion.round_end.val →
            (((List.range ((entries inc.log).length + 1)).filter (fun k => decide (i < k ∧ k ≤ (entries inc.log).length + 1 - 1))).map F).sum ≤
              maxSmssInRange (entries inc.log ++ [Entry.sent tx more]) i ((entries inc.log).length + 1 - 1))
        rw [heq]
        exact ⟨o1, fun h => Nat.le_trans (o2 h) hM⟩
      · exact absurd (hprior_occ_lt_max i s n hiL hget hss y hy1 hy2 hocc) hy_old
    · have hi_eq : i = (entries inc.log).length := by simp at hi; omega
      subst hi_eq
      let F : Nat → Nat := fun k =>
        match (entries inc.log ++ [Entry.sent tx more])[k]?,
            congestionNow ((entries inc.log ++ [Entry.sent tx more]).take k) with
        | some (Entry.congestion _ c), some pc =>
          if cubicOn ((entries inc.log ++ [Entry.sent tx more]).take k) = false ∧
              pc.ssthresh ≤ pc.cwnd ∧ caGrowth inc.agreed ((entries inc.log ++ [Entry.sent tx more]).take k) = true
          then c.cwnd - pc.cwnd else 0
        | _, _ => 0
      rw [hlenA]
      change (row.congestion.round_end.val ≤ y →
          (((List.range ((entries inc.log).length + 1)).filter
            (fun k => decide ((entries inc.log).length < k ∧ k ≤ (entries inc.log).length + 1 - 1))).map F).sum = 0) ∧
        (y < row.congestion.round_end.val →
          (((List.range ((entries inc.log).length + 1)).filter
            (fun k => decide ((entries inc.log).length < k ∧ k ≤ (entries inc.log).length + 1 - 1))).map F).sum ≤
            maxSmssInRange (entries inc.log ++ [Entry.sent tx more]) (entries inc.log).length ((entries inc.log).length + 1 - 1))
      rw [repairHist_sum_append (entries inc.log).length 1 (entries inc.log).length F F (fun _ _ => rfl) hz]
      have hnil : (List.range (entries inc.log).length).filter
          (fun k => decide ((entries inc.log).length < k ∧ k ≤ (entries inc.log).length - 1)) = [] :=
        List.filter_eq_nil_iff.mpr (fun k hk => by rw [List.mem_range] at hk; simp; omega)
      rw [hnil]
      exact ⟨fun _ => rfl, fun _ => Nat.zero_le _⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨hprev_loss_step, havoid', ?_⟩⟩
  · rw [hent2, hcn_eq, hcong_eq]; exact hc0
  · rw [hag_eq, hcong_eq]; exact hm1
  · rw [hag_eq, hcong_eq, hends_eq, hag2]; exact hm2
  · rw [hent2, hag2, hdup_eq, hcong_eq]; exact hd1
  · rw [hent2, hag2, hdup_eq, hcong_eq]; exact hd2
  · rw [hent2, hag2, hir_eq, hle1_eq, hcong_eq]; exact hrec1
  · rw [hent2, hag2, hir_eq, hle1_eq]; exact hrec2
  · intro ep hep
    rw [hent2, hag2, hle1_eq] at hep
    obtain ⟨h1, h2, h3, h4, h5, _, _⟩ := hep0 ep hep
    obtain ⟨hlf, hbud, hrl, hrs⟩ := hround_step hest0 ep hep
    rw [huna', hbud] at hrs
    rw [hent2, hag2, hcong_eq, hlf, hbud, huna']
    exact ⟨h1, h2, h3, Nat.le_trans h4 hmax_mono, h5, hrl, hrs⟩
  · rw [hent2, hag2, hrto_eq, hcong_eq, huna']
    exact ⟨hrto0.1, fun rp hrp => ⟨(hrto0.2 rp hrp).1, Nat.le_trans (hrto0.2 rp hrp).2 hmax_mono⟩⟩
  · rw [hproto2, TcpLayerTopTimersSendRfc.rxs_snoc_sent, hhas_rx]; exact hrx1
  · rw [hproto2, TcpLayerTopTimersSendRfc.rxs_snoc_sent, hlast_rx]; exact hrx2
  · unfold rowRepairHistory
    rw [hent2, hag2, hcong_eq, huna']
    dsimp only
    intro i x0 m0 hi hget hrep hprem
    have hiL : i < (entries inc.log).length := by
      by_contra hge
      have hi_eq : i = (entries inc.log).length := by simp at hi; omega
      subst hi_eq
      simp at hget
    rw [List.getElem?_append_left hiL] at hget
    rw [List.take_append_of_le_length (Nat.le_of_lt hiL)] at hrep
    have hprem0 : ∀ k, i < k → k < (entries inc.log).length → ∀ e', (entries inc.log)[k]? = some e' →
        (match e' with
         | .lossDetected _ _ | .timerExpired _ | .idleRestart _ _ => False
         | .congestion _ c' =>
             reactionEnd (entries inc.log) i ≤ k →
             ∀ pc', congestionNow ((entries inc.log).take k) = some pc' → pc'.cwnd ≤ c'.cwnd
         | _ => True) := by
      intro k hk1 hk2 e' hge
      have h := hprem k hk1 (by simp; omega) e' (by rw [List.getElem?_append_left hk2]; exact hge)
      cases e' <;> try exact h
      intro hre' pc' hpc'
      have hre_eq : reactionEnd (entries inc.log ++ [Entry.sent tx more]) i = reactionEnd (entries inc.log) i := by
        unfold reactionEnd; dsimp only
        have hlt_len : i + 1 ≤ (entries inc.log).length := by omega
        rw [List.drop_append_of_le_length hlt_len, List.takeWhile_append]
        split
        · rename_i htw_eq; simp [Entry.isReaction]; rw [List.length_drop] at htw_eq; exact htw_eq.symm
        · rfl
      exact h (by rw [hre_eq]; exact hre') pc'
        (by rw [List.take_append_of_le_length (Nat.le_of_lt hk2)]; exact hpc')
    obtain ⟨hss0, hsum0⟩ := hhist0.2.2 i x0 m0 hiL hget hrep hprem0
    have htw_iff : row'.state = .TimeWait ↔ row.state = .TimeWait := by
      constructor
      · intro h; rcases hcore.state_step with e | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩
        · exact e.symm.trans h
        · change row'.incarnation.state = .TimeWait at h; rw [e] at h; cases h
        · change row'.incarnation.state = .TimeWait at h; rw [e] at h; cases h
        · change row'.incarnation.state = .TimeWait at h; rw [e] at h; cases h
      · intro h
        have h' : row.incarnation.state = .TimeWait := h
        rcases hcore.state_step with e | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩
        · exact e.trans h'
        · rw [h'] at e; cases e
        · rw [h'] at e; cases e
        · rw [h'] at e; cases e
    refine ⟨fun hntw => hss0 (fun h => hntw (htw_iff.mpr h)), ?_⟩
    intro i' s n hii' hi' hget2 hss2 y hy1 hy2 hocc
    have hlenA : (entries inc.log ++ [Entry.sent tx more]).length = (entries inc.log).length + 1 := by simp
    have hz : ∀ k, (entries inc.log).length ≤ k → k < (entries inc.log).length + 1 →
        (match (entries inc.log ++ [Entry.sent tx more])[k]?,
            congestionNow ((entries inc.log ++ [Entry.sent tx more]).take k) with
          | some (.congestion _ c), some pc =>
            if cubicOn ((entries inc.log ++ [Entry.sent tx more]).take k) = false then c.cwnd - pc.cwnd else 0
          | _, _ => 0) = 0 := by
      intro k hk1 hk2
      have hk_eq : k = (entries inc.log).length := by omega
      subst hk_eq; simp
    by_cases hi'L : i' < (entries inc.log).length
    · rw [List.getElem?_append_left hi'L] at hget2
      rw [List.take_append_of_le_length (Nat.le_of_lt hi'L)] at hss2
      have hy_old := hprior_occ_lt_max i' s n hi'L hget2 hss2 y hy1 hy2 hocc
      obtain ⟨o1, o2⟩ := hsum0 i' s n hii' hi'L hget2 hss2 y hy1 hy_old hocc
      let F : Nat → Nat := fun k =>
        match (entries inc.log ++ [Entry.sent tx more])[k]?,
            congestionNow ((entries inc.log ++ [Entry.sent tx more]).take k) with
        | some (Entry.congestion _ c), some pc =>
          if cubicOn ((entries inc.log ++ [Entry.sent tx more]).take k) = false then c.cwnd - pc.cwnd else 0
        | _, _ => 0
      let G : Nat → Nat := fun k =>
        match (entries inc.log)[k]?, congestionNow ((entries inc.log).take k) with
        | some (Entry.congestion _ c), some pc =>
          if cubicOn ((entries inc.log).take k) = false then c.cwnd - pc.cwnd else 0
        | _, _ => 0
      have heq := repairHist_sum_append (entries inc.log).length 1 i' F G
        (fun k hk => by
          dsimp only [F, G]
          rw [List.getElem?_append_left hk, List.take_append_of_le_length (Nat.le_of_lt hk)]
          cases (entries inc.log)[k]? with
          | none => rfl
          | some e => cases e <;> cases congestionNow ((entries inc.log).take k) <;> rfl)
        hz
      have hM := repairHist_maxSmss_append (entries inc.log) [Entry.sent tx more] i'
      rw [hlenA] at hM ⊢
      change (row.congestion.round_end.val ≤ y →
          (((List.range ((entries inc.log).length + 1)).filter (fun k => decide (i' < k ∧ k ≤ (entries inc.log).length + 1 - 1))).map F).sum = 0) ∧
        (y < row.congestion.round_end.val →
          (((List.range ((entries inc.log).length + 1)).filter (fun k => decide (i' < k ∧ k ≤ (entries inc.log).length + 1 - 1))).map F).sum ≤
            maxSmssInRange (entries inc.log ++ [Entry.sent tx more]) i' ((entries inc.log).length + 1 - 1))
      rw [heq]
      exact ⟨o1, fun h => Nat.le_trans (o2 h) hM⟩
    · have hi'_eq : i' = (entries inc.log).length := by simp at hi'; omega
      subst hi'_eq
      let F : Nat → Nat := fun k =>
        match (entries inc.log ++ [Entry.sent tx more])[k]?,
            congestionNow ((entries inc.log ++ [Entry.sent tx more]).take k) with
        | some (Entry.congestion _ c), some pc =>
          if cubicOn ((entries inc.log ++ [Entry.sent tx more]).take k) = false then c.cwnd - pc.cwnd else 0
        | _, _ => 0
      rw [hlenA]
      change (row.congestion.round_end.val ≤ y →
          (((List.range ((entries inc.log).length + 1)).filter
            (fun k => decide ((entries inc.log).length < k ∧ k ≤ (entries inc.log).length + 1 - 1))).map F).sum = 0) ∧
        (y < row.congestion.round_end.val →
          (((List.range ((entries inc.log).length + 1)).filter
            (fun k => decide ((entries inc.log).length < k ∧ k ≤ (entries inc.log).length + 1 - 1))).map F).sum ≤
            maxSmssInRange (entries inc.log ++ [Entry.sent tx more]) (entries inc.log).length ((entries inc.log).length + 1 - 1))
      rw [repairHist_sum_append (entries inc.log).length 1 (entries inc.log).length F F (fun _ _ => rfl) hz]
      have hnil : (List.range (entries inc.log).length).filter
          (fun k => decide ((entries inc.log).length < k ∧ k ≤ (entries inc.log).length - 1)) = [] :=
        List.filter_eq_nil_iff.mpr (fun k hk => by rw [List.mem_range] at hk; simp; omega)
      rw [hnil]
      exact ⟨fun _ => rfl, fun _ => Nat.zero_le _⟩

/-- **Wire-level `SendRules` option & ECN core discharges** from `write_wire_facts`, `tx_tos_ect_iff`,
`RowMatchesInc`, and `RowReads`:
discharges `mssValues`, `wsValues`, `hasSackPermitted`, `isEcnSetupSynAck`, `x.ect`, `f.cwr`,
and `f.ece` clauses of `TcpProtoSpec.SendRules` directly from native `write` + `tx_tos`! -/
theorem sendRules_wire_options_and_ecn {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn}
    {inc : Inc Msg} {b : output.Built} {len : Usize} {out out' : Slice U8}
    {tx : Tx} {tos : U8} {rb : Usize} {key : Std.Array U8 32#usize}
    (hft : HasFourTuple row.state)
    (hrm0 : RowMatchesInc lwB lwE l nm row inc)
    (hrr0 : RowReads row inc)
    (ready : PreparedRowReady bR bM eR eM row b len)
    (hplan_origin : 0 < b.plan.text.val → ∃ source : conn.Conn Bf Rn,
      source.incarnation.state = row.incarnation.state ∧
      output.Conn.plan bR bM eR eM source = ok (.Segment b.plan))
    (hspan : TcpLayerSegmentFin.PlanTextSpan row b.plan)
    (hsyn_bit : tx.seg.header.flags.syn = b.plan.flags.val.testBit 1)
    (hack_bit : tx.seg.header.flags.ack = b.plan.flags.val.testBit 4)
    (hdlen : tx.seg.data.length = b.plan.text.val)
    (hsyn_no_text : b.plan.flags.val.testBit 1 = true → b.plan.text = 0#u64)
    (hno_urg : b.plan.flags.val.testBit 5 = false)
    (hno_ece : b.plan.flags.val.testBit 6 = false)
    (hno_cwr : b.plan.flags.val.testBit 7 = false)
    (hwr : output.Conn.write bR bM eR eM row b out = ok (true, out'))
    (hencs : Encodes (rowNet row.ends.network) tx.seg (tcpOcts out'.val))
    (htos : conn.Conn.tx_tos bR bM eR eM row b.plan.seq b.plan.text b.plan.flags = ok tos)
    (hect_def : tx.ect = decide (tos.val % 4 = 2))
    (hshift_cfg : row.agreed.receive_shift.val = (tcpLocalConfigOf rb key).rcvShiftWanted ∧
      (tcpLocalConfigOf rb key).rcvShiftWanted ≤ maxShift)
    (hmss_le_u16 : row.agreed.receive_mss.val < 65536)
    (hsynAck_una_iss : tx.seg.isSynAck = true → row.send.una = row.send.iss)
    (hws_synAck_peer : tx.seg.isSynAck = true → row.agreed.scaling = .On →
      peerInitialSynHas inc.proto (fun o => !o.wsValues.isEmpty) = true)
    (hecn_non_synSent : row.agreed.ecn = .On → row.state ≠ .SynSent)
    (hprobe_iff : 0 < b.plan.text.val →
      (isProbe inc.agreed inc.proto tx.seg = true ↔ row.send.window = 0#u64))
    (hnew_iff : tx.seg.header.flags.syn = false → 0 < b.plan.text.val →
      (newData inc.agreed inc.proto tx.seg = true ↔
        row.send.max.val < min (b.plan.seq.val + b.plan.text.val) seq.FAR.val))
    (hsent_before_new : tx.seg.header.flags.syn = false → 0 < b.plan.text.val →
      row.send.max.val ≤ b.plan.seq.val →
      ∀ i < tx.seg.data.length, sentBefore inc.agreed inc.proto (tx.seg.firstDataSeq + UInt32.ofNat i) = false)
    (hka_false_of_new : 0 < b.plan.text.val → row.send.max.val ≤ b.plan.seq.val →
      keepAliveForm (sndState inc.agreed inc.proto) tx.seg = false) :
    let s := tx.seg
    let f := s.header.flags
    let cfg := tcpLocalConfigOf rb key
    let st := sndState inc.agreed inc.proto
    let probe := isProbe inc.agreed inc.proto s
    (∀ v ∈ s.mssValues, f.syn = true ∧ v + 20 ≤ cfg.mmsR) ∧
    (∀ c ∈ s.wsValues,
        f.syn = true ∧ (f.ack = true → peerInitialSynHas inc.proto (fun o => !o.wsValues.isEmpty) = true) ∧
        c = cfg.rcvShiftWanted ∧ cfg.rcvShiftWanted ≤ maxShift) ∧
    (s.hasSackPermitted = true → f.syn = true) ∧
    (s.isEcnSetupSynAck = true → (peerSyns inc.proto).any (·.isEcnSetupSyn) = true) ∧
    (tx.ect = true →
        keepAliveForm st s = false ∧ f.syn = false ∧ s.data ≠ [] ∧
        (∀ i < s.data.length, sentBefore inc.agreed inc.proto (s.firstDataSeq + UInt32.ofNat i) = false) ∧
        probe = false ∧ ecnMayMark inc.proto = true) ∧
    (f.cwr = true → probe = false) ∧
    (ectEver inc.proto = true → cwrPending inc.agreed inc.proto = true → f.syn = false →
        newData inc.agreed inc.proto s = true → probe = false → f.cwr = true) ∧
    (ectEver inc.proto = true → f.syn = false → cwrPending inc.agreed inc.proto = false → f.cwr = false) ∧
    (f.syn = false → f.ack = true → f.rst = false →
        (f.ece = true → eceOn inc.proto = true) ∧
        (ecnRequired inc.proto = true → eceOn inc.proto = true → f.ece = true)) := by
  have hwf := write_wire_facts bR bM eR eM row b len out out' tx.seg ready hspan
    hno_urg hno_ece hno_cwr hwr hencs
  obtain ⟨hmss, hws, hsp, _, _, hece, hcwr, _⟩ := hwf
  have hect_iff := tx_tos_ect_iff bR bM eR eM row b.plan.seq b.plan.text b.plan.flags tos htos
  obtain ⟨hect0, _, _, hece0, hcwr1, hcwr2, _⟩ := hrm0.ecn_sync hft
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- mssValues
    intro v hv
    rw [hmss] at hv
    cases hs : b.plan.flags.val.testBit 1 with
    | false => rw [hs] at hv; simp at hv
    | true =>
      rw [hs] at hv; simp only [↓reduceIte, List.mem_singleton] at hv; subst hv
      refine ⟨hsyn_bit.trans hs, ?_⟩
      have hcast : (UScalar.cast UScalarTy.U16 row.incarnation.agreed.receive_mss).val =
          row.agreed.receive_mss.val := by
        rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simpa [UScalarTy.numBits] using hmss_le_u16)
      rw [hcast]
      exact hrm0.receive_mss_ok hft
  · -- wsValues
    intro c hc
    rw [hws] at hc
    cases hcond : (b.plan.flags.val.testBit 1 && (!b.plan.flags.val.testBit 4 || scalingIsOn row.incarnation.agreed.scaling)) with
    | false => rw [hcond] at hc; simp at hc
    | true =>
      rw [hcond] at hc; simp only [↓reduceIte, List.mem_singleton] at hc; subst hc
      obtain ⟨hs, hrest⟩ := Bool.and_eq_true _ _ |>.mp hcond
      refine ⟨hsyn_bit.trans hs, fun ha => ?_, hshift_cfg.1, hshift_cfg.2⟩
      have ha_bit : b.plan.flags.val.testBit 4 = true := hack_bit.symm.trans ha
      rw [ha_bit] at hrest; simp only [Bool.not_true, Bool.false_or] at hrest
      have hsc_on : row.agreed.scaling = .On := by
        change row.incarnation.agreed.scaling = .On
        cases hs_c : row.incarnation.agreed.scaling with
        | On => rfl
        | Off => rw [hs_c] at hrest; simp at hrest
      have hsa : tx.seg.isSynAck = true := by
        unfold Segment.isSynAck; simp [hsyn_bit, hs, ha]
      exact hws_synAck_peer hsa hsc_on
  · -- hasSackPermitted
    intro h
    rw [hsp] at h
    have hs := (Bool.and_eq_true _ _ |>.mp h).1
    exact hsyn_bit.trans hs
  · -- isEcnSetupSynAck
    intro hesa
    unfold Segment.isEcnSetupSynAck at hesa
    simp only [Bool.and_eq_true] at hesa
    obtain ⟨⟨hsa, hece_t⟩, _⟩ := hesa
    have hs_t : b.plan.flags.val.testBit 1 = true := by
      unfold Segment.isSynAck at hsa
      have := (Bool.and_eq_true _ _ |>.mp hsa).1
      rwa [hsyn_bit] at this
    have ha_t : b.plan.flags.val.testBit 4 = true := by
      unfold Segment.isSynAck at hsa
      have := (Bool.and_eq_true _ _ |>.mp hsa).2
      rwa [hack_bit] at this
    rw [hece, hs_t, ha_t] at hece_t
    simp only [↓reduceIte, Bool.not_true, Bool.false_and, Bool.true_and] at hece_t
    have hecn_on : row.agreed.ecn = .On := by
      change row.incarnation.agreed.ecn = .On
      cases he : row.incarnation.agreed.ecn with
      | On => rfl
      | Off => rw [he] at hece_t; simp at hece_t
    exact hrm0.ecn_setup_syn_ack hft hecn_on (hsynAck_una_iss hsa)
  · -- tx.ect = true
    intro hect
    rw [hect_def, decide_eq_true_eq] at hect
    obtain ⟨hecn_on, hno_sr, ht_pos, hseq_ge, hwin_pos⟩ := hect_iff.mp hect
    have hsyn_f : b.plan.flags.val.testBit 1 = false := by
      have hv := congrArg UScalar.val hno_sr
      rw [UScalar.val_and, UScalar.val_or] at hv
      have hsr : (arrive.SYN : U8).val ||| (arrive.RST : U8).val = 6 := by simp [arrive.SYN, arrive.RST]
      have h0v : (0#u8 : U8).val = 0 := rfl
      rw [hsr, h0v] at hv
      have htb := congrArg (fun n => Nat.testBit n 1) hv
      simp only [Nat.testBit_and] at htb
      have h6 : (6 : Nat).testBit 1 = true := by decide
      have h0 : (0 : Nat).testBit 1 = false := by decide
      rw [h6, Bool.and_true, h0] at htb
      exact htb
    have htx_syn_f : tx.seg.header.flags.syn = false := hsyn_bit.trans hsyn_f
    have hd_ne : tx.seg.data ≠ [] := by
      intro he; have := congrArg List.length he; rw [hdlen, List.length_nil] at this; omega
    have hka_f : keepAliveForm (sndState inc.agreed inc.proto) tx.seg = false :=
      hka_false_of_new ht_pos hseq_ge
    have hpr_f : isProbe inc.agreed inc.proto tx.seg = false := by
      apply Bool.eq_false_iff.mpr; intro hp
      have h0w := (hprobe_iff ht_pos).mp hp
      change row.incarnation.send.window = 0#u64 at h0w
      rw [h0w] at hwin_pos
      have h0v : (0#u64 : U64).val = 0 := rfl
      rw [h0v] at hwin_pos; omega
    have hnot_synRecv : row.state ≠ .SynReceived := by
      intro hsr
      obtain ⟨source, hstate, hplan⟩ := hplan_origin ht_pos
      have hsource : source.incarnation.state = .SynReceived := hstate.trans hsr
      have htext := (TcpLayerTopRowReadsSynRecvMax.plan_synRecv_shape bR bM eR eM hsource hplan).1
      rw [htext] at ht_pos
      exact Nat.lt_irrefl 0 ht_pos
    exact ⟨hka_f, htx_syn_f, hd_ne,
      hsent_before_new htx_syn_f ht_pos hseq_ge, hpr_f,
      hrr0.ecn_may_mark hft (hecn_non_synSent hecn_on)
        (ecnMayMarkReady_of_not_synRecv hnot_synRecv) hecn_on⟩
  · -- f.cwr = true → probe = false
    intro hcwr_t
    rw [hcwr] at hcwr_t
    cases hs : b.plan.flags.val.testBit 1 with
    | true =>
      have ht0 : b.plan.text.val = 0 := by rw [hsyn_no_text hs]; rfl
      unfold isProbe
      have hnil : tx.seg.data = [] := List.eq_nil_of_length_eq_zero (hdlen.trans ht0)
      simp [hnil]
    | false =>
      rw [hs] at hcwr_t
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hcwr_t
      have ht_pos := hcwr_t.1.1.2
      have hwin_pos := hcwr_t.2
      apply Bool.eq_false_iff.mpr; intro hp
      have h0w := (hprobe_iff ht_pos).mp hp
      change row.incarnation.send.window = 0#u64 at h0w
      rw [h0w] at hwin_pos
      have h0v : (0#u64 : U64).val = 0 := rfl
      rw [h0v] at hwin_pos; omega
  · -- ectEver → cwrPending → !syn → newData → !probe → f.cwr = true
    intro hect_ev hcwr_p hnsyn hnew hnp
    have hon : row.agreed.ecn = .On := hect0 hect_ev
    have hcwr_ow : row.ecn.cwr_owed = true := hcwr1 hcwr_p
    have ht_pos : 0 < b.plan.text.val := by
      by_contra h0
      have hd0 : tx.seg.data.length = 0 := by rw [hdlen]; omega
      unfold newData at hnew; rw [hd0] at hnew; simp at hnew
    have hwin_pos : 0 < row.send.window.val := by
      by_contra h0
      have hw0 : row.send.window = 0#u64 := UScalar.eq_of_val_eq (by
        change row.send.window.val = 0; omega)
      have hp := (hprobe_iff ht_pos).mpr hw0
      rw [hp] at hnp; cases hnp
    have hgt_max := (hnew_iff hnsyn ht_pos).mp hnew
    have hsyn_f : b.plan.flags.val.testBit 1 = false := hsyn_bit.symm.trans hnsyn
    rw [hcwr, hsyn_f]
    simp [hon, hcwr_ow, ht_pos, hgt_max, hwin_pos]
  · -- ectEver → !syn → !cwrPending → f.cwr = false
    intro hect_ev hnsyn hncwr
    have hcwr_f : row.ecn.cwr_owed = false := by
      by_contra h
      have ht := Bool.eq_true_of_not_eq_false h
      rw [hcwr2 ht hect_ev] at hncwr; cases hncwr
    have hsyn_f : b.plan.flags.val.testBit 1 = false := hsyn_bit.symm.trans hnsyn
    rw [hcwr, hsyn_f, hcwr_f]; simp
  · -- !syn → ack → !rst → ece rules
    intro hnsyn hack _
    have hsyn_f : b.plan.flags.val.testBit 1 = false := hsyn_bit.symm.trans hnsyn
    have hack_t : b.plan.flags.val.testBit 4 = true := hack_bit.symm.trans hack
    rw [hece, hsyn_f, hack_t]
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_true]
    refine ⟨fun h => hece0.mpr (Bool.and_eq_true _ _ |>.mp h).2, fun _ hece_on => ?_⟩
    have owed := hece0.mp hece_on
    have enabled : row.agreed.ecn = .On := by
      cases agreed : row.agreed.ecn with
      | Off => rw [hrr0.ecn_off_quiet hft agreed] at owed; cases owed
      | On => rfl
    simp [enabled, owed]

/-- **Drop-in `RowReads` producer** across `Layer.emit` (`Inc.appendOwn inc [.entry (.sent tx more)]`),
wiring landed `TcpLayerTopRowsInvPlusSynEmit.synSentFresh_after_sent` and
`TcpLayerTopRowReadsSynRecvMax.synRecvMaxLe_after_sent`. -/
theorem rowReads_after_emit_of_core {Bf Rn : Type}
    {row row' : conn.Conn Bf Rn} {inc : Inc Msg} {pl : output.Plan} {tx : Tx}
    {more : SendMore} {end1 : U64}
    (hrr0 : RowReads row inc)
    (hcore : SentCorePreserved row row')
    (hcur : SentCursor row pl row' end1)
    (hiss_le_max : row.send.iss.val ≤ row.send.max.val)
    (hno_init_syn_in_synRecv : row.state = .SynReceived → tx.seg.isInitialSyn = false)
    (htx_no_ect_synRecv : row.state = .SynReceived → tx.ect = false)
    (hka_off : HasFourTuple row'.state → row'.keep_alive_ms = seq.FAR → row'.probes_unanswered = 0#u8)
    (htw_pr : row'.state = .TimeWait → row'.probes_unanswered = 0#u8)
    (hece_eq : row'.ecn.ece_owed = row.ecn.ece_owed)
    (hecn_mark : HasFourTuple row'.state → row'.state ≠ .SynSent → EcnMayMarkReady row' →
      row'.agreed.ecn = .On → ecnMayMark (inc.proto ++ [.sent tx]) = true)
    (htw_ho : row'.state = .TimeWait → row'.retrans.first_handoff = conn.FirstHandoff.None)
    (hchal : HasFourTuple row'.state → row'.challenge.window_ms.val ≤ row'.now.val ∧
      ∀ (rb : Usize) (key : Std.Array U8 32#usize), row'.challenge.count.val ≤
        TcpLayerTopDataRfcRx.challengeCountSince (tcpLocalConfigOf rb key) inc.agreed
          (entries inc.log ++ [.sent tx more]) row'.challenge.window_ms.val)
    (hsyn_sent : row'.state = .SynSent →
      TcpLayerTopRowReads.SynSentFresh row' (Inc.appendOwn inc [.entry (.sent tx more)]))
    (hprobe_sync : HasFourTuple row'.state →
      (row'.retrans.probe_seen = true ↔
        ((withPrefix (inc.proto ++ [.sent tx])).any fun pe => match pe.2 with
          | .sent x => isEffProbe inc.agreed pe.1 x.seg | _ => false) = true) ∧
      (row'.probe_answered = conn.Answered.Yes → row'.retrans.probe_seen = true))
    (hcrossing_eq : row'.incarnation.send_cold.crossing = row.incarnation.send_cold.crossing)
    (hunsent_wnd : row'.state = .SynReceived → row'.send.max = row'.send.iss →
      row'.recv.edge.val - row'.recv.next.val ≤ 65535)
    (hawaited_our : row'.state = .SynReceived → passiveOpen (inc.proto ++ [.sent tx]) = false →
      row'.incarnation.send_cold.crossing = .Awaited →
      TcpLayerTopRowReads.OurSynIss row inc.proto →
      TcpLayerTopRowReads.OurSynIss row' (inc.proto ++ [.sent tx]))
    (hreopen_from_tw_sr : row'.state = .SynReceived → row'.reopen.from_tw = row.reopen.from_tw)
    (hfin_ack : TcpLayerTopRowReads.FinAckOwed row')
    (hawaited_fresh : TcpLayerTopRowReads.AwaitedFresh row' (Inc.appendOwn inc [.entry (.sent tx more)]))
    (hsynrecv_max : TcpLayerTopRowReads.SynRecvMaxLe row')
    (hsyn_unseen : row'.state ≠ .TimeWait → TcpLayerTopRowSynUnacked.SynUnackedUnseen row')
    (hfour_back : HasFourTuple row'.state → HasFourTuple row.state)
    (htw_back : row'.state ≠ .TimeWait → row.state ≠ .TimeWait)
    (hshift_off : TcpLayerTopRowReads.ShiftOff row')
    (hclosing_no_text : TcpLayerTopRowReads.ClosingNoText row')
    (hrecv_fin_state : TcpLayerTopRowReads.RecvFinState row')
    (hfin_past_iss : TcpLayerTopRowReads.FinPastIss row')
    (hfast_una_le : TcpLayerTopRowReads.FastUnaLe row')
    (hcwnd_le : TcpLayerTopRowReads.CwndLeLargest row')
    (hfast_recover_lt_ru : TcpLayerTopRowReads.FastRecoverLtRu row')
    (hiss_guard : TcpLayerTopRowReads.IssGuard row')
    (hsst : TcpLayerTopRowReads.SynSentTimeoutCwnd row')
    (hmss_pos : TcpLayerTopRowReads.MssPos row')
    (hrst : tx.seg.header.flags.rst = false)
    (hseat : TcpLayerTopRowReads.SeatReads row' (Inc.appendOwn inc [.entry (.sent tx more)]))
    (hcong_keep : row'.state = .SynReceived →
      row'.congestion.mss = row.congestion.mss ∧
        row'.send_cold.prev_loss_end = row.send_cold.prev_loss_end ∧
        row'.congestion.cwnd = row.congestion.cwnd ∧
        row'.congestion.recover = row.congestion.recover)
    -- a FIN-WAIT-1 or CLOSING row whose SYN is unacknowledged was FIN-WAIT-1, CLOSING or
    -- SYN-RECEIVED (CLOSE after the SYN,ACK: the FIN goes at SND.UNA = ISS), sends with its
    -- congestion state kept, a SYN,ACK only at SND.NXT = ISS, and leaves SND.NXT at ISS only by
    -- sending no SYN
    (hfw1_keep : (row'.state = .FinWait1 ∨ row'.state = .Closing) → row'.send.una = row'.send.iss →
      (row.state = .FinWait1 ∨ row.state = .Closing ∨ row.state = .SynReceived) ∧
        row.send.una = row.send.iss ∧
        row'.congestion = row.congestion ∧
        row'.send_cold.prev_loss_end = row.send_cold.prev_loss_end ∧
        tx.seg.isInitialSyn = false ∧
        (tx.seg.isSyn = true → row.send.next = row.send.iss) ∧
        (row'.send.next = row'.send.iss → row.send.next = row.send.iss ∧ tx.seg.isSyn = false))
    (hrto : TcpLayerTopRowReads.RtoArmed row')
    (htimer_cursor : TcpLayerTopRowReads.TimeoutResendCursor row')
    -- the segment's SYN bit is the plan's (`outgoing_wire_facts`)
    (hsyn_bit : tx.seg.header.flags.syn = pl.flags.val.testBit 1)
    -- `plan_syn_received` (`TcpLayerTopRowReadsSynRecvMax.plan_synRecv_shape`): no text, and
    -- the SYN,ACK goes at ISS, only at SND.NXT = ISS, without FIN
    (hplan_sr : row.state = .SynReceived → pl.text = 0#u64 ∧
      ((((pl.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8) = true →
        pl.seq = row.incarnation.send.iss ∧ row.incarnation.send.next = row.incarnation.send.iss ∧
        (((pl.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = false))
    -- SEG.SEQ <= SND.MAX (`PlanFacts.seq_le_max`)
    (hseq_le : pl.seq.val ≤ row.incarnation.send.max.val)
    -- a FIN sent from SYN-RECEIVED moves the row to FIN-WAIT-1
    -- (`TcpLayerTopTimersBurstSent.sent_fin_leaves_synReceived`)
    (hleaves : (((pl.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = true →
      row'.state ≠ .SynReceived)
    (hsyn_timers : TcpLayerTopRowReads.SynTimersQuiet row') :
    RowReads row' (Inc.appendOwn inc [.entry (.sent tx more)]) := by
  have hproto2 : (Inc.appendOwn inc [.entry (.sent tx more)]).proto = inc.proto ++ [.sent tx] := by
    rw [appendOwn_proto]; rfl
  have hent2 : entries (Inc.appendOwn inc [.entry (.sent tx more)]).log = entries inc.log ++ [.sent tx more] := by
    rw [appendOwn_entries]; rfl
  have hag2 : (Inc.appendOwn inc [.entry (.sent tx more)]).agreed = inc.agreed := rfl
  have hst_synRecv : row'.state = .SynReceived → row.state = .SynReceived := by
    intro h; change row'.incarnation.state = .SynReceived at h
    rcases hcore.state_step with e | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩
    · exact e.symm.trans h
    · rw [e] at h; cases h
    · rw [e] at h; cases h
    · rw [e] at h; cases h
  -- `plan_syn_received` on the cursor: a SYN,ACK goes only at SND.NXT = ISS and moves
  -- SND.NXT and SND.MAX past the ISS; any other segment of a SYN-RECEIVED row keeps both
  have hsynm : tx.seg.isSyn =
      (((pl.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8) :=
    hsyn_bit.trans (synMask_testBit pl.flags).symm
  have hz : (0#u64 : U64).val = 0 := rfl
  have hsyn_next : row.state = .SynReceived → tx.seg.isSyn = true →
      row.send.next = row.send.iss := fun hsr hs =>
    ((hplan_sr hsr).2 (hsynm.symm.trans hs)).2.1
  have hsyn_after : row'.state = .SynReceived → tx.seg.isSyn = true →
      row'.send.iss.val < row'.send.max.val ∧ row'.send.next ≠ row'.send.iss := by
    intro hsr' hs
    have hm := hsynm.symm.trans hs
    obtain ⟨htext, hshape⟩ := hplan_sr (hst_synRecv hsr')
    obtain ⟨hseq, -, hfin0⟩ := hshape hm
    have hend := hcur.end_val
    simp only [hfin0, Bool.false_eq_true, ↓reduceIte, htext] at hend
    rw [ite_eq_left hm] at hend
    have hseqv := congrArg UScalar.val hseq
    have hne : end1 ≠ pl.seq := by
      intro e
      have := congrArg UScalar.val e
      omega
    constructor
    · show row'.incarnation.send.iss.val < row'.incarnation.send.max.val
      rw [hcur.max_val, hcore.send_iss_eq]
      omega
    · intro heq
      have hv : row'.incarnation.send.next.val = row'.incarnation.send.iss.val :=
        congrArg UScalar.val heq
      have hn := hcur.next_val
      simp only [hne, ↓reduceIte] at hn
      rw [hcore.send_iss_eq] at hv
      omega
  have hnosyn_keep : row'.state = .SynReceived → tx.seg.isSyn = false →
      row'.send.next = row.send.next ∧ row'.send.max = row.send.max := by
    intro hsr' hs
    have hm := hsynm.symm.trans hs
    have htext := (hplan_sr (hst_synRecv hsr')).1
    have hfin0 : (((pl.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = false := by
      cases hf : (((pl.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8)
      · rfl
      · exact absurd hsr' (hleaves hf)
    have hend := hcur.end_val
    simp only [hfin0, hm, Bool.false_eq_true, ↓reduceIte, htext] at hend
    have heq : end1 = pl.seq := UScalar.eq_of_val_eq (by omega)
    constructor
    · apply UScalar.eq_of_val_eq
      show row'.incarnation.send.next.val = row.incarnation.send.next.val
      rw [hcur.next_val]
      simp only [heq, ↓reduceIte]
    · apply UScalar.eq_of_val_eq
      show row'.incarnation.send.max.val = row.incarnation.send.max.val
      rw [hcur.max_val]
      omega
  have hpo_eq_sr : passiveOpen (inc.proto ++ [.sent tx]) = passiveOpen inc.proto := by
    unfold passiveOpen
    rw [TcpLayerTopTimersSendRfc.peerSyn_snoc_sent]
  have initial_eq_sr : row.state = .SynReceived →
      (ourSyns (inc.proto ++ [.sent tx])).any (·.isInitialSyn) =
        (ourSyns inc.proto).any (·.isInitialSyn) := by
    intro hsr
    have hnis := hno_init_syn_in_synRecv hsr
    rw [TcpLayerTopTimersSendRfc.ourSyns_snoc_sent, List.any_append]
    cases hsyn : tx.seg.isSyn <;> simp [hsyn, hnis]
  have hca_eq_sr : row.state = .SynReceived →
      crossingAckSeen (inc.proto ++ [.sent tx]) = crossingAckSeen inc.proto := fun hsr =>
    TcpProtoSpec.Progress.crossingAckSeen_snoc_sent _ tx (hno_init_syn_in_synRecv hsr)
  refine
    { ka_off_probes := hka_off
      tw_probes_zero := htw_pr
      timer_resend_cursor := htimer_cursor
      ecn_off_quiet := fun hft' hoff' => by
        have hft0 : HasFourTuple row.state := by
          change HasFourTuple row'.incarnation.state at hft'
          change HasFourTuple row.incarnation.state
          rcases hcore.state_step with e | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩
          · rw [← e]; exact hft'
          · rw [e]; trivial
          · rw [e]; trivial
          · rw [e]; trivial
        have hoff0 : row.agreed.ecn = .Off := by
          change row'.incarnation.agreed.ecn = .Off at hoff'; rw [hcore.agreed_eq] at hoff'; exact hoff'
        rw [hece_eq]; exact hrr0.ecn_off_quiet hft0 hoff0
      ecn_may_mark := fun hft' hnss' ready hon' => by
        rw [hproto2]
        exact hecn_mark hft' hnss' ready hon'
      tw_no_handoff := htw_ho
      challenge_sync := fun hft' => by rw [hent2, hag2]; exact hchal hft'
      syn_sent := hsyn_sent
      probe_sync := fun hft' => by rw [hproto2, hag2]; exact hprobe_sync hft'
      crossing_taken := fun hsr' hpo' hne' => by
        have hsr0 := hst_synRecv hsr'
        rw [hproto2, TcpLayerTopTimersSendRfc.peerSyns_snoc_sent]
        rw [hproto2, initial_eq_sr hsr0] at hpo'
        exact hrr0.crossing_taken hsr0 hpo' (by rw [← hcrossing_eq]; exact hne')
      crossing_awaited := fun hsr' hpo' haw' => by
        have hsr0 := hst_synRecv hsr'
        rw [hproto2, TcpLayerTopTimersSendRfc.peerSyns_snoc_sent, hca_eq_sr hsr0]
        rw [hproto2, hpo_eq_sr] at hpo'
        exact hrr0.crossing_awaited hsr0 hpo' (by rw [← hcrossing_eq]; exact haw')
      unsent_wnd := hunsent_wnd
      unsent_crossing := fun hsr' hmi' => by
        have hmi0 : row.send.max = row.send.iss := by
          apply UScalar.eq_of_val_eq
          have h1 : row'.send.max.val = row'.send.iss.val := congrArg UScalar.val hmi'
          have h2 : row.send.max.val ≤ row'.send.max.val := by
            show row.incarnation.send.max.val ≤ row'.incarnation.send.max.val; rw [hcur.max_val]; omega
          have h4 := congrArg UScalar.val hcore.send_iss_eq
          dsimp only [conn.Conn.send] at h1 h2 hiss_le_max ⊢
          omega
        rw [hcrossing_eq]; exact hrr0.unsent_crossing (hst_synRecv hsr') hmi0
      awaited_syns := fun hsr' hpo' haw' => by
        have hsr0 := hst_synRecv hsr'
        rw [hproto2] at hpo' ⊢
        have hpo0 : passiveOpen inc.proto = false := hpo_eq_sr ▸ hpo'
        obtain ⟨hpirs0, houri0⟩ := hrr0.awaited_syns hsr0 hpo0 (hcrossing_eq ▸ haw')
        refine ⟨fun theirs hth => ?_, hawaited_our hsr' hpo' haw' houri0⟩
        rw [TcpLayerTopTimersSendRfc.rxs_snoc_sent] at hth
        have h1 := hpirs0 theirs hth
        show theirs.seg.header.seq = UInt32.ofNat row'.incarnation.recv.irs.val
        rw [hcore.recv_irs_eq]; exact h1
      reopened_settled := fun hsr' hftw' => by
        rw [hcrossing_eq]
        have hftw0 : row.reopen.from_tw = true := (hreopen_from_tw_sr hsr').symm.trans hftw'
        exact hrr0.reopened_settled (hst_synRecv hsr') hftw0
      fin_ack_owed := hfin_ack
      awaited_fresh := hawaited_fresh
      synrecv_max := hsynrecv_max
      awaited_open := by
        intro hsr' haw'
        obtain ⟨hlog, hshift⟩ := hrr0.awaited_open (hst_synRecv hsr') (hcrossing_eq ▸ haw')
        refine ⟨?_, ?_⟩
        · rw [hproto2]
          exact TcpLayerTopRowReads.awaitedLogOk_append [.sent tx] (by simp [rxs, Event.rx?]) hlog
        · change row'.incarnation.agreed.scaling = .Off →
            row'.incarnation.agreed.send_shift.val = 0
          rw [hcore.agreed_eq]
          exact hshift
      awaited_quiet := by
        intro hsr' hpo' haw'
        have hsr0 := hst_synRecv hsr'
        rw [hproto2, hpo_eq_sr] at hpo'
        obtain ⟨hece, hect⟩ := hrr0.awaited_quiet hsr0 hpo' (hcrossing_eq ▸ haw')
        refine ⟨hece_eq.trans hece, ?_⟩
        unfold ectEver
        rw [hproto2, TcpLayerTopTimersSendRfc.txs_snoc_sent, List.any_append]
        simp [htx_no_ect_synRecv hsr0, ectEver] at hect ⊢
        exact hect
      syn_unseen := hsyn_unseen
      synack_head := fun four ntw => by
        unfold TcpLayerTopRowSynUnacked.SynAckOwedHead
        rw [hag2, hproto2]
        exact TcpLayerTopRowSynUnacked.head_snoc_sent
          (hrr0.synack_head (hfour_back four) (htw_back ntw))
      shift_off := hshift_off
      closing_no_text := hclosing_no_text
      recv_fin_state := hrecv_fin_state
      fin_past_iss := hfin_past_iss
      fast_una_le := hfast_una_le
      cwnd_le_largest := hcwnd_le
      fast_recover_lt_ru := hfast_recover_lt_ru
      iss_guard := hiss_guard
      syn_sent_timeout := hsst
      mss_pos := hmss_pos
      isn_due_passive := fun hsr' hmax' hdue' => by
        -- Sending keeps ISS, the ISS choice and how the row was opened; SND.MAX only grows,
        -- so a SYN-RECEIVED row at SND.MAX = ISS after the send was there before it.
        have hsr0 := hst_synRecv hsr'
        have hm' := hcur.max_val
        have hi' := congrArg UScalar.val hcore.send_iss_eq
        have h0 : row.incarnation.send.iss.val ≤ row.incarnation.send.max.val := hiss_le_max
        have h1 := congrArg UScalar.val hmax'
        change row'.incarnation.send.max.val = row'.incarnation.send.iss.val at h1
        have hmi : row.send.max = row.send.iss := by
          apply UScalar.eq_of_val_eq
          change row.incarnation.send.max.val = row.incarnation.send.iss.val
          omega
        have hdue0 : row.isn = .Due := by
          change row'.incarnation.isn = .Due at hdue'
          change row.incarnation.isn = .Due
          rw [← hcore.isn_eq]; exact hdue'
        have hop : row'.opened = row.opened := hcore.opened_eq
        rw [hop, hreopen_from_tw_sr hsr']
        exact hrr0.isn_due_passive hsr0 hmi hdue0
      syn_timers_quiet := hsyn_timers
      syn_recv_unheld := fun hsr' => by
        -- Sending keeps the ECN hold.
        change row'.incarnation.ecn.timer_hold = false
        rw [hcore.ecn_hold_eq]
        exact hrr0.syn_recv_unheld (hst_synRecv hsr')
      synack_ack := fun st _ hm => by
        have four' : HasFourTuple row'.state := by rcases st with e | e | e <;> rw [e] <;> trivial
        have ntw' : row'.state ≠ .TimeWait := by
          rcases st with e | e | e <;> rw [e] <;> exact conn.State.noConfusion
        rw [hag2, hproto2] at hm
        exact absurd hm (TcpLayerTopRowSynUnacked.notMem_snoc_sent hrst
          (hrr0.synack_head (hfour_back four') (htw_back ntw')))
      seat_reads := hseat
      syn_recv_fresh := fun hsr' => by
        have hsr0 := hst_synRecv hsr'
        obtain ⟨hmss, hprev, hcw, hrec⟩ := hcong_keep hsr'
        have h0 := hrr0.syn_recv_fresh hsr0
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · change row'.incarnation.congestion.mss = row'.incarnation.agreed.send_mss
          rw [hcore.agreed_eq]
          exact hmss.trans h0.mss_eq
        · change row'.incarnation.congestion.recovery ≠ .Fast
          rw [hcur.recovery]
          exact h0.not_fast
        · rw [hprev]; exact h0.prev_loss_zero
        · rw [hcw, hmss]; exact h0.iw_cap
        · rw [show row'.recv_cold = row.recv_cold from hcore.recv_cold_eq]; exact h0.early_far
        · intro hm hd
          have hmv := congrArg UScalar.val hm
          have hmx := hcur.max_val
          have hiv : row'.incarnation.send.iss.val = row.incarnation.send.iss.val :=
            congrArg UScalar.val hcore.send_iss_eq
          have hmax0 : row.send.max = row.send.iss := by
            apply UScalar.eq_of_val_eq
            change row.incarnation.send.max.val = row.incarnation.send.iss.val
            change row'.incarnation.send.max.val = row'.incarnation.send.iss.val at hmv
            have hil : row.incarnation.send.iss.val ≤ row.incarnation.send.max.val := hiss_le_max
            omega
          have hd0 : row.isn ≠ conn.Isn.Due := by
            intro e; apply hd; change row'.incarnation.isn = _; rw [hcore.isn_eq]; exact e
          change row'.incarnation.congestion.recover = row'.incarnation.send.iss
          rw [hrec, hcore.send_iss_eq]
          exact h0.recover_unsent hmax0 hd0
      rto_armed := hrto
      syn_recv_lost := fun hsr' => by
        -- RFC 5681 section 3.1: a second SYN,ACK goes only after the RTO pulled SND.NXT
        -- back to ISS, which the old row's `syn_recv_lost` reads as one SMSS
        have hsr0 := hst_synRecv hsr'
        obtain ⟨hmss, -, hcw, -⟩ := hcong_keep hsr'
        have old := hrr0.syn_recv_lost hsr0
        have hnis := hno_init_syn_in_synRecv hsr0
        rw [hproto2]
        cases hs : tx.seg.isSyn with
        | true =>
          have hsa : tx.seg.isSynAck = true := by
            unfold Segment.isSyn at hs
            unfold Segment.isInitialSyn at hnis
            unfold Segment.isSynAck
            rw [hs] at hnis ⊢
            simpa using hnis
          obtain ⟨hmax', hnext'⟩ := hsyn_after hsr' hs
          refine ⟨fun _ => hmax', fun hl => ?_⟩
          rw [hcw, hmss]
          rcases hl with hl | ⟨hn, _⟩
          · rcases TcpLayerTopRowReads.synLost_snoc_sent_cases _ _ hnis hl with h | h
            · exact old.2 (Or.inl h)
            · exact old.2 (Or.inr ⟨hsyn_next hsr0 hs, h⟩)
          · exact absurd hn hnext'
        | false =>
          have hours : ourSyns (inc.proto ++ [.sent tx]) = ourSyns inc.proto := by
            rw [TcpLayerTopTimersSendRfc.ourSyns_snoc_sent]
            simp [hs]
          obtain ⟨hnext, hmax⟩ := hnosyn_keep hsr' hs
          have hiss : row'.send.iss = row.send.iss := hcore.send_iss_eq
          refine ⟨fun ha => ?_, fun hl => ?_⟩
          · rw [hours] at ha
            rw [hiss, hmax]
            exact old.1 ha
          · rw [hcw, hmss]
            rw [TcpLayerTopRowReads.synLost_snoc_sent _ _ hs, hours, hnext, hiss] at hl
            exact old.2 hl
      fw1_syn_cong := fun hfw hu => by
        -- RFC 5681 section 3.1: as `syn_recv_lost`, a second SYN,ACK goes only at SND.NXT = ISS
        obtain ⟨hfw0, hu0, hcg, hpl, hnis, hsyn, hnext⟩ := hfw1_keep hfw hu
        have hold : TcpLayerTopRowReads.SynUnackedCong row ∧
            ((synLost inc.proto = true ∨
              (row.send.next = row.send.iss ∧ (ourSyns inc.proto).any (·.isSynAck) = true)) →
              row.congestion.cwnd.val ≤ row.congestion.mss.val) := by
          rcases hfw0 with e | e | e
          · exact hrr0.fw1_syn_cong (Or.inl e) hu0
          · exact hrr0.fw1_syn_cong (Or.inr e) hu0
          · have f := hrr0.syn_recv_fresh e
            exact ⟨⟨f.mss_eq, f.not_fast, f.prev_loss_zero, f.iw_cap⟩, (hrr0.syn_recv_lost e).2⟩
        obtain ⟨h0, hl0⟩ := hold
        refine ⟨⟨?_, ?_, ?_, ?_⟩, fun hl => ?_⟩
        · rw [hcg]
          change row.incarnation.congestion.mss = row'.incarnation.agreed.send_mss
          rw [hcore.agreed_eq]
          exact h0.mss_eq
        · rw [hcg]; exact h0.not_fast
        · rw [hpl]; exact h0.prev_loss_zero
        · rw [hcg]; exact h0.iw_cap
        · rw [hcg]
          rw [hproto2] at hl
          rcases hl with hl | ⟨hn, hsa⟩
          · rcases TcpLayerTopRowReads.synLost_snoc_sent_cases _ _ hnis hl with h | h
            · exact hl0 (Or.inl h)
            · cases hs : tx.seg.isSyn with
              | true => exact hl0 (Or.inr ⟨hsyn hs, h⟩)
              | false =>
                rw [TcpLayerTopRowReads.synLost_snoc_sent _ _ hs] at hl
                exact hl0 (Or.inl hl)
          · obtain ⟨hn0, hs⟩ := hnext hn
            have hours : ourSyns (inc.proto ++ [.sent tx]) = ourSyns inc.proto := by
              rw [TcpLayerTopTimersSendRfc.ourSyns_snoc_sent]
              simp [hs]
            rw [hours] at hsa
            exact hl0 (Or.inr ⟨hn0, hsa⟩) }

end OwedCongSendRulesAndRowReads

#print axioms isnKeyedOk_tcp
#print axioms not_timeWait_expired_after_emit
#print axioms reopenIsnOk_of_reopen_seat
#print axioms tsClockOk_of_ts_sync
#print axioms agreedOk_after_emit_nonSyn
#print axioms agreedOk_after_emit_synSent
#print axioms agreedOk_after_emit_synAck_nonCrossing
#print axioms activeClose_snoc_sent
#print axioms ourFinAcked_snoc_sent
#print axioms state_sync_after_emit
#print axioms phase_eq_after_emit
#print axioms snd_sync_after_emit
#print axioms crossing_offers_after_emit
#print axioms ack_allowance_sync_after_emit
#print axioms fill_sack_preserves_header_opts
#print axioms options_wire_facts
#print axioms outgoing_wire_facts
#print axioms write_wire_facts
#print axioms syn_sent_syns_after_emit
#print axioms our_syns_ws_after_emit
#print axioms sentBefore_snoc_sent_iff
#print axioms sent_before_after_emit
#print axioms newOctets_of_sentBefore
#print axioms written_eq_after_emit
#print axioms ts_sync_after_emit
#print axioms tsClockOk_after_emit
#print axioms keepAlivesUnanswered_snoc_sent
#print axioms lastKeepAliveTime_snoc_sent
#print axioms probesAnswered_snoc_sent
#print axioms alive_sync_after_emit
#print axioms karn_sync_after_emit
#print axioms stalledSince_snoc_sent
#print axioms probeTransmissions_snoc_sent
#print axioms lastSend_snoc_sent
#print axioms retrans_sync_after_emit
#print axioms retrans_timer_ge_lastSend_after_emit
#print axioms tx_tos_ect_iff
#print axioms isProbe_false_of_window_pos
#print axioms ecn_sync_after_emit
#print axioms owed_sync_after_emit
#print axioms cong_sync_preserved_after_emit
#print axioms sendRules_wire_options_and_ecn
#print axioms rowReads_after_emit_of_core

end TcpLayerTopTimersRowEmitActive
