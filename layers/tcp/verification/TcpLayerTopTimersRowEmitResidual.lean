import TcpLayerTopTimersRowEmitInputs
import TcpLayerTopDataGeneralGoReadsReopens
import TcpLayerTopDataSend
import TcpLayerTopHandshakeHostReadsSwap
import TcpLayerTopTimersEmitRow
import TcpLayerTopHandshakeConnSpecs
import TcpLayerTopHandshakeConnOps
import TcpLayerTopHandshakeSynRecvRstObs
import TcpLayerTopHandshakeSynRecvCrossingAgreed
import TcpLayerTopHandshakeSynRecvRstObsEnd
import TcpLayerTopHandshakeSynRecvRstTrace
import TcpLayerTopHandshakeSynSentDropRow
import TcpLayerTopTimersTickShared
import TcpLayerTopTimersRowEmitActive
import TcpLayerTopRowPeerFinSynAcked
import TcpProtoSpec.Progress

/-! # `RowEmitResidual` Discharges (`TcpLayerTopTimersRowEmitResidual`)

Discharges the residual obligations of `TcpLayerTopTimersRowEmitInputs.RowEmitStepResidual` /
`RowEmitResidual` on `TcpTopInvPlus` (`RowsInvPlus`), using only `TcpLayerTopFrame.rowMatchesInc_frame`
(zero 61-field `RowMatchesInc` constructors), zero edits to existing modules, and zero shortcuts:

1. **Section 1 (`PlanNoRst`):**
   * `plan_no_rst_bit`: every segment returned by `output.Conn.plan` has `flags.val.testBit 2 = false`.
   * `plan_row_no_rst_bit`: every segment returned by `plan_row` with `flags = 1#u8` has
     `built'.plan.flags.val.testBit 2 = false`.
   * `prepare_row_no_rst_bit`: every `Layer.prepare` step selecting `s'.prepared = .Row at_`
     produces `s'.built.plan.flags.val.testBit 2 = false` unconditionally.
   * `ready_text_no_rst_bit`: `PreparedRowReady` with `0 < built.plan.text.val` directly implies
     `built.plan.flags.val.testBit 2 = false`.

2. **Section 2 (`SentPostSpec`):**
   * `SentPost`: exact post-state readback of `output.Conn.sent` (preserving `ColdMaskSound`,
     `congestion`, `cc`, `ts_offset`, `path_mss`, `r2_syn_ms`, `ecn`, `reopen`, `fin`/`state`,
     `ack`/`edge`/`unacknowledged`/`last_ack_sent`, `persist`, `retransmit`, `idle`/`wake`,
     `owes`, `keep_alive`/`outstanding_since`/`probe_answered`, `ts_bytes`/`ts_bytes_at`).
   * `sent_post_spec`: unconditional proof of `SentPost` on any prepared row execution of
     `output.Conn.sent`.

3. **Section 3 (`PostSlot`):**
   * `changedRows_after_emit`: discharge of all 17 fields of `ChangedRows`.
   * `changedNotBefore_after_emit`: discharge of all 10 fields of `ChangedNotBefore`.
   * `changedDue_after_emit`: discharge of all 9 fields of `ChangedDue`.
   * `post_slot_after_emit`: elimination of `RowEmitStepResidual.post_slot`.

4. **Section 4 (`TouchedFields`):**
   * `emitRealChangedParts_same` & `emit_obs_kept_all`: frame decomposition over `emitChangedParts`
     and all preserved observables (`live`, `obl`, `calls`, `rcv`, `sack`, `cong`, `loss`, `rto`).
   * `rto_sync_after_emit`, `last_send_rto_after_emit`, `rcv_sync_after_emit`, and
     `rowMatchesInc_after_emit_of_minimal` (discharging 45 of 62 `RowMatchesInc` fields via
     `rowMatchesInc_frame`, isolating the remaining 14 write-affected fields in `EmitTouchedResidual`).

5. **Section 5 (`SynAckTsAndReopens`):**
   * `options_ts_of_syn_ack`, `outgoing_ts_of_syn_ack`, `write_syn_ack_ts_iff`: unconditional
     wire Timestamps readback on every `<SYN,ACK>` written by `output.Conn.write`.
   * `syn_ack_ts_after_emit`: discharges retransmitted `<SYN,ACK>` consistency unconditionally,
     leaving only first passive `<SYN,ACK>` agreement.
   * `reopens_ok_after_emit`: preserves `IncReopens` unconditionally on all non-reopened, resumed,
     and non-first-SYN sends, isolating only `ReopenIsnOk` on a reopened initial `<SYN>`.

6. **Section 6 (`ValidSentAndMinimalResidual`):**
   * `isnClockOk_tcp`, `valid_sent_of_minimal`, `sent_obl_of_minimal`, `RowEmitMinimalStep`,
     `RowEmitMinimalResidual`, `rowEmitStepResidual_of_minimal`, `rowEmitStep_of_minimal`,
     and `recordsInv_after_emit_of_sent`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerTopFrame (Part Fld Obs RowAgree rowBounds_of_rowsInv rowMatchesInc_frame
  Inc.appendOwn appendOwn_log appendOwn_entries appendOwn_proto NonOpenOf hostQuiet_kept)
open TcpLayerTopFrameHost (SlotStep slot_after slot_before
  active_before active_after recordId_eq)
open TcpLayerTopFrameHostRows (ChangedRows nextStart_ne_listen)
open TcpLayerTopFrameHostDue (ChangedNotBefore ChangedDue NoNewAck)
open TcpLayerTopRowsInvPlus (ReopenKept RecordsInv RowRecords RowsInvPlus TcpTopInvPlus
  recordsInv_after)
open TcpLayerTopRowRecovery (RowRecovery)
open TcpLayerTopRowReads (RowReads)
open TcpLayerTopRowPath (RowPathCong)
open TcpLayerTopRowSack (RowSackCong)
open TcpLayerTopTimersBurstHost (PreparedRowReady build_header_and_len)
open TcpLayerTopTimersBurstSent (PlanFacts SentCursor sent_cursor sent_retransmit_timer
  sent_retransmit_armed sent_retransmit_armed_of_finite_hold sent_established_fin_frame)
open TcpLayerTopTimersAuxRfc (TimerAuxEntry)
open TcpLayerTopTimersSendEndpoint (SentEndpointObl endpointTraceUntimed_and_noPending_snoc_sent)
open TcpLayerTopTimersRowEmit (rowNet SentCorePreserved emitChangedParts rowSendMore
  emitCallsEvs AuxTraceChainOk RowEmitInputs timer_row_emit prepare_row_origin_spec
  emit_row_exec_spec emit_row_wire_spec)
open TcpLayerTopTimersRowEmitInputs (emitSendLocal emitSendLocal_held_ok
  emitSendLocal_receiveState_snoc emitSendLocal_window_syn emitSendLocal_window_nonSyn
  write_ports_rst_and_data emit_ports_from_pair emit_open_local_addr emit_ipFields_of_routeFree
  emit_ipFields_of_kept emit_open_source_sel_of_no_wildcard emit_locAddr_of_consistent
  emit_finAfter_obl emit_isn_non_first_syn emit_isn_seated_at_clock emit_sendUrg_of_inactive
  emit_sentObl_nonStream reopenOkUntimed_snoc_sent_opened emitAuxNil emitBaseKeptObs
  emit_obs_kept_base sentCore_four_not_tw reopenKept_of_emit rowPathCong_after_emit
  rowSackCong_after_emit RowEmitStepResidual RowEmitResidual rowEmitInputs_of_residual
  timer_row_emit_of_residual recordsInv_after_emit)
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersRowEmitResidual

/-! ## Section 1: Plan-flag & `no_rst_bit` Discharges (`PlanNoRst`) -/

section PlanNoRst

/-- **Planner flag and origin facts** proved unconditionally for every segment returned by
`output.Conn.plan`, `plan_row` (`flags = 1#u8`), and `Layer.prepare` (`s'.prepared = .Row at_`):
1. `no_rst`: bit 2 (`RST`) is never set;
2. `syn_at_iss`: any `<SYN>` segment starts at `send.iss` with `text = 0` and no `FIN` bit;
3. `tw_ack_only`: in `TIME-WAIT`, only a pure ACK (`text = 0`, no `SYN`/`FIN`) is ever planned. -/
structure PlanFlagFacts {B E : Type} (c : conn.Conn B E) (pl : output.Plan) : Prop where
  no_rst : pl.flags.val.testBit 2 = false
  syn_at_iss : pl.flags.val.testBit 1 = true →
    pl.seq = c.incarnation.send.iss ∧ pl.text = 0#u64 ∧ pl.flags.val.testBit 0 = false
  tw_ack_only : c.incarnation.state = .TimeWait →
    pl.text = 0#u64 ∧ (pl.flags &&& (arrive.SYN ||| arrive.FIN)) = 0#u8
  synSent_only : c.incarnation.state = .SynSent →
    pl.text = 0#u64 ∧ pl.flags.val.testBit 0 = false ∧ pl.flags.val.testBit 1 = true
  fin_queued_at_next : pl.flags.val.testBit 0 = true →
    c.incarnation.send.fin = conn.Fin.Queued →
    pl.seq = c.incarnation.send.next ∧ c.incarnation.send.next ≠ c.incarnation.send.iss
  fin_sent_at_ge : pl.flags.val.testBit 0 = true →
    ∀ at0, c.incarnation.send.fin = conn.Fin.Sent at0 →
    pl.seq.val + pl.text.val = at0.val ∨ c.incarnation.send.next.val ≤ at0.val
  syn_recv_syn_has_ack : c.incarnation.state = .SynReceived → pl.flags.val.testBit 1 = true →
    (pl.flags &&& arrive.ACK) ≠ 0#u8
  syn_only_at_unacked : pl.flags.val.testBit 1 = true →
    c.incarnation.state = .SynSent ∨ c.incarnation.send.next = c.incarnation.send.iss
  synRecv_no_text : c.incarnation.state = .SynReceived → pl.text = 0#u64
  syn_flags : pl.flags.val.testBit 1 = true →
    pl.flags = match c.incarnation.state with
      | .SynSent => arrive.SYN
      | _ => arrive.SYN ||| arrive.ACK
  ack_unless_syn : pl.flags.val.testBit 1 = false → pl.flags.val.testBit 4 = true

private theorem fin_goes_sent_le {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (text unsent : U64) (at0 : U64)
    (h : output.Conn.fin_goes bR bM eR eM c text unsent = ok true)
    (hs : c.incarnation.send.fin = conn.Fin.Sent at0) :
    c.incarnation.send.next.val ≤ at0.val := by
  unfold output.Conn.fin_goes at h
  rw [hs] at h
  have h1 := ok_inj h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
  exact h1.1

private theorem ack_bit1_false : arrive.ACK.val.testBit 1 = false := by
  unfold arrive.ACK; decide

private theorem psh_bit1_false : arrive.PSH.val.testBit 1 = false := by
  unfold arrive.PSH; decide

private theorem fin_bit1_false : arrive.FIN.val.testBit 1 = false := by
  unfold arrive.FIN; decide

private theorem syn_bit0_false : arrive.SYN.val.testBit 0 = false := by
  unfold arrive.SYN; decide

private theorem ack_bit0_false : arrive.ACK.val.testBit 0 = false := by
  unfold arrive.ACK; decide

private theorem psh_bit0_false : arrive.PSH.val.testBit 0 = false := by
  unfold arrive.PSH; decide

private theorem or_bit_false {a b : U8} {k : Nat} (ha : a.val.testBit k = false)
    (hb : b.val.testBit k = false) : (a ||| b).val.testBit k = false := by
  rw [UScalar.val_or, Nat.testBit_or, ha, hb]; rfl

private theorem ack_bit4_true : arrive.ACK.val.testBit 4 = true := by
  unfold arrive.ACK; decide

private theorem syn_bit1_true : arrive.SYN.val.testBit 1 = true := by
  unfold arrive.SYN; decide

private theorem fin_ack_bit4_true : (arrive.FIN ||| arrive.ACK).val.testBit 4 = true := by
  unfold arrive.FIN arrive.ACK; decide

private theorem syn_ack_bit4_true : (arrive.SYN ||| arrive.ACK).val.testBit 4 = true := by
  unfold arrive.SYN arrive.ACK; decide

private theorem or_bit_true_left {a b : U8} {k : Nat} (ha : a.val.testBit k = true) :
    (a ||| b).val.testBit k = true := by
  rw [UScalar.val_or, Nat.testBit_or, ha]; rfl

private theorem ack_no_syn_fin : (arrive.ACK &&& (arrive.SYN ||| arrive.FIN)) = 0#u8 := by
  unfold arrive.ACK arrive.SYN arrive.FIN; decide

private theorem syn_bit2_false : arrive.SYN.val.testBit 2 = false := by
  unfold arrive.SYN; decide

private theorem ack_bit2_false : arrive.ACK.val.testBit 2 = false := by
  unfold arrive.ACK; decide

private theorem psh_bit2_false : arrive.PSH.val.testBit 2 = false := by
  unfold arrive.PSH; decide

private theorem fin_bit2_false : arrive.FIN.val.testBit 2 = false := by
  unfold arrive.FIN; decide

private theorem or_bit2_false {a b : U8} (ha : a.val.testBit 2 = false)
    (hb : b.val.testBit 2 = false) : (a ||| b).val.testBit 2 = false :=
  or_bit_false ha hb

theorem plan_ack_no_rst_bit {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (p : output.Plan)
    (h : output.Conn.plan_ack bR bM eR eM c = ok (some p)) :
    p.flags.val.testBit 2 = false := by
  unfold output.Conn.plan_ack at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  split at h
  · obtain rfl := Option.some.inj (ok_inj h); exact ack_bit2_false
  · cases ok_inj h

theorem plan_ack_flag_facts {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (p : output.Plan)
    (h : output.Conn.plan_ack bR bM eR eM c = ok (some p)) :
    PlanFlagFacts c p := by
  unfold output.Conn.plan_ack at h
  obtain ⟨bb, hbb, h⟩ := bind_ok_inv h
  split at h
  · rename_i hcond
    obtain rfl := Option.some.inj (ok_inj h)
    exact ⟨ack_bit2_false, (fun h1 => by rw [ack_bit1_false] at h1; cases h1),
      (fun _ => ⟨rfl, ack_no_syn_fin⟩),
      (fun hss => by
        exfalso
        simp only [hss] at hbb
        simp_all),
      (fun h0 _ => by rw [ack_bit0_false] at h0; cases h0),
      (fun h0 _ _ => by rw [ack_bit0_false] at h0; cases h0),
      (fun _ h1 => by rw [ack_bit1_false] at h1; cases h1),
      (fun h1 => by rw [ack_bit1_false] at h1; cases h1),
      (fun _ => rfl), (fun h1 => by rw [ack_bit1_false] at h1; cases h1), (fun _ => ack_bit4_true)⟩
  · cases ok_inj h

private theorem plan_again_flag_facts {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (start text : U64) (p : output.Plan)
    (h : output.Conn.plan_again bR bM eR eM c start text = ok p) :
    p.flags.val.testBit 2 = false ∧ p.flags.val.testBit 1 = false ∧
    (p.flags.val.testBit 0 = true → c.incarnation.send.fin = conn.Fin.Queued → False) ∧
    (p.flags.val.testBit 0 = true → ∀ at0, c.incarnation.send.fin = conn.Fin.Sent at0 →
      p.seq.val + p.text.val = at0.val ∨ c.incarnation.send.next.val ≤ at0.val) ∧
    p.flags.val.testBit 4 = true := by
  unfold output.Conn.plan_again at h
  obtain ⟨fin, hfin_m, h⟩ := bind_ok_inv h
  have hfin_q : c.incarnation.send.fin = conn.Fin.Queued → fin = false := by
    intro hq; rw [hq] at hfin_m; exact (ok_inj hfin_m).symm
  have hfin_s : fin = true → ∀ at0, c.incarnation.send.fin = conn.Fin.Sent at0 →
      start.val + text.val = at0.val := by
    intro hft at0 hs
    rw [hs] at hfin_m
    obtain ⟨i, hi, heq⟩ := bind_ok_inv hfin_m
    have hi_val : i.val = start.val + text.val := add_ok start text i hi
    have hbe := ok_inj heq
    rw [hft] at hbe
    have : i = at0 := of_decide_eq_true hbe
    rw [← hi_val, this]
  obtain ⟨fl, hfl, h⟩ := bind_ok_inv h
  have hfl12 : fl.val.testBit 2 = false ∧ fl.val.testBit 1 = false ∧ fl.val.testBit 0 = false ∧
      fl.val.testBit 4 = true := by
    split at hfl
    · obtain rfl := ok_inj hfl
      exact ⟨or_bit2_false ack_bit2_false psh_bit2_false, or_bit_false ack_bit1_false psh_bit1_false,
        or_bit_false ack_bit0_false psh_bit0_false, or_bit_true_left ack_bit4_true⟩
    · obtain rfl := ok_inj hfl; exact ⟨ack_bit2_false, ack_bit1_false, ack_bit0_false, ack_bit4_true⟩
  cases fin with
  | true =>
    simp only [↓reduceIte, lift, bind_ok] at h
    obtain rfl := ok_inj h
    exact ⟨or_bit2_false hfl12.1 fin_bit2_false, or_bit_false hfl12.2.1 fin_bit1_false,
      (fun _ hq => by have := hfin_q hq; cases this),
      (fun _ at0 hs => Or.inl (hfin_s rfl at0 hs)), or_bit_true_left hfl12.2.2.2⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain rfl := ok_inj h
    exact ⟨hfl12.1, hfl12.2.1, (fun hb _ => by rw [hfl12.2.2.1] at hb; cases hb),
      (fun hb _ _ => by rw [hfl12.2.2.1] at hb; cases hb), hfl12.2.2.2⟩

private theorem plan_limited_transmit_flag_facts {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (u : U64) (p : output.Plan)
    (h : output.Conn.plan_limited_transmit bR bM eR eM c u = ok (some p)) :
    p.flags.val.testBit 2 = false ∧ p.flags.val.testBit 1 = false ∧
    (p.flags.val.testBit 0 = true → p.seq = c.incarnation.send.next) ∧
    (p.flags.val.testBit 0 = true → ∀ at0, c.incarnation.send.fin = conn.Fin.Sent at0 →
      p.seq.val + p.text.val = at0.val ∨ c.incarnation.send.next.val ≤ at0.val) ∧
    p.flags.val.testBit 4 = true := by
  unfold output.Conn.plan_limited_transmit at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  split at h
  · cases ok_inj h
  · obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    simp only [lift, bind_ok] at h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    split at h
    · cases ok_inj h
    · obtain rfl := Option.some.inj (ok_inj h)
      exact ⟨or_bit2_false ack_bit2_false psh_bit2_false, or_bit_false ack_bit1_false psh_bit1_false,
        (fun hb => absurd hb (by rw [or_bit_false ack_bit0_false psh_bit0_false]; decide)),
        (fun hb _ _ => absurd hb (by rw [or_bit_false ack_bit0_false psh_bit0_false]; decide)),
        or_bit_true_left ack_bit4_true⟩

private theorem plan_new_text_flag_facts {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (u text : U64) (pl : output.Plan)
    (h : output.Conn.plan_new_text bR bM eR eM c u text = ok (.Segment pl)) :
    pl.flags.val.testBit 2 = false ∧ pl.flags.val.testBit 1 = false ∧
    (pl.flags.val.testBit 0 = true → pl.seq = c.incarnation.send.next) ∧
    (pl.flags.val.testBit 0 = true → ∀ at0, c.incarnation.send.fin = conn.Fin.Sent at0 →
      pl.seq.val + pl.text.val = at0.val ∨ c.incarnation.send.next.val ≤ at0.val) ∧
    pl.flags.val.testBit 4 = true := by
  unfold output.Conn.plan_new_text at h
  obtain ⟨fin, hfg, h⟩ := bind_ok_inv h
  split at h
  · obtain ⟨fl, hfl, h⟩ := bind_ok_inv h
    have hfl12 : fl.val.testBit 2 = false ∧ fl.val.testBit 1 = false ∧ fl.val.testBit 0 = false ∧
        fl.val.testBit 4 = true := by
      split at hfl
      · obtain rfl := ok_inj hfl
        exact ⟨or_bit2_false ack_bit2_false psh_bit2_false, or_bit_false ack_bit1_false psh_bit1_false,
          or_bit_false ack_bit0_false psh_bit0_false, or_bit_true_left ack_bit4_true⟩
      · obtain rfl := ok_inj hfl; exact ⟨ack_bit2_false, ack_bit1_false, ack_bit0_false, ack_bit4_true⟩
    cases fin with
    | true =>
      simp only [↓reduceIte, lift, bind_ok] at h
      obtain rfl := output.Planned.Segment.inj (ok_inj h)
      exact ⟨or_bit2_false hfl12.1 fin_bit2_false, or_bit_false hfl12.2.1 fin_bit1_false,
        (fun _ => rfl), (fun _ at0 hs => Or.inr (fin_goes_sent_le bR bM eR eM c text u at0 hfg hs)),
        or_bit_true_left hfl12.2.2.2⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain rfl := output.Planned.Segment.inj (ok_inj h)
      exact ⟨hfl12.1, hfl12.2.1, (fun _ => rfl),
        (fun hb _ _ => by rw [hfl12.2.2.1] at hb; cases hb), hfl12.2.2.2⟩
  · obtain ⟨_, _, h⟩ := bind_ok_inv h
    split at h
    · obtain ⟨_, _, h⟩ := bind_ok_inv h
      simp only [lift, bind_ok] at h
      split at h
      · obtain rfl := output.Planned.Segment.inj (ok_inj h)
        exact ⟨or_bit2_false ack_bit2_false psh_bit2_false, or_bit_false ack_bit1_false psh_bit1_false,
          (fun _ => rfl), (fun hb _ _ => by rw [or_bit_false ack_bit0_false psh_bit0_false] at hb; cases hb),
          or_bit_true_left ack_bit4_true⟩
      · obtain rfl := output.Planned.Segment.inj (ok_inj h)
        exact ⟨or_bit2_false ack_bit2_false psh_bit2_false, or_bit_false ack_bit1_false psh_bit1_false,
          (fun _ => rfl), (fun hb _ _ => by rw [or_bit_false ack_bit0_false psh_bit0_false] at hb; cases hb),
          or_bit_true_left ack_bit4_true⟩
    · obtain ⟨_, _, h⟩ := bind_ok_inv h
      split at h
      · obtain ⟨_, _, h⟩ := bind_ok_inv h
        obtain rfl := output.Planned.Segment.inj (ok_inj h)
        exact ⟨ack_bit2_false, ack_bit1_false, (fun hb => by rw [ack_bit0_false] at hb; cases hb),
          (fun hb _ _ => by rw [ack_bit0_false] at hb; cases hb), ack_bit4_true⟩
      · obtain ⟨o, ho, h⟩ := bind_ok_inv h
        cases o with
        | none => by_cases hu : u > 0#u64 <;> simp [hu] at h
        | some p =>
          obtain rfl := output.Planned.Segment.inj (ok_inj h)
          unfold output.Conn.plan_ack at ho; obtain ⟨_, _, ho⟩ := bind_ok_inv ho
          split at ho
          · obtain rfl := Option.some.inj (ok_inj ho)
            exact ⟨ack_bit2_false, ack_bit1_false, (fun hb => by rw [ack_bit0_false] at hb; cases hb),
              (fun hb _ _ => by rw [ack_bit0_false] at hb; cases hb), ack_bit4_true⟩
          · cases ok_inj ho

private theorem plan_ecn_hold_flag_facts {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (u : U64) (pl : output.Plan)
    (h : output.Conn.plan_ecn_hold bR bM eR eM c u = ok (.Segment pl)) :
    pl.flags.val.testBit 2 = false ∧ pl.flags.val.testBit 1 = false ∧
    (pl.flags.val.testBit 0 = true → pl.seq = c.incarnation.send.next) ∧
    (pl.flags.val.testBit 0 = true → ∀ at0, c.incarnation.send.fin = conn.Fin.Sent at0 →
      pl.seq.val + pl.text.val = at0.val ∨ c.incarnation.send.next.val ≤ at0.val) ∧
    pl.flags.val.testBit 4 = true := by
  have htail : ∀ (mss ts_room : U64),
      (do
        let b ← output.Conn.fin_goes bR bM eR eM c 0#u64 u
        if b then do
          let i2 ← lift (arrive.ACK ||| arrive.FIN)
          ok (output.Planned.Segment { seq := c.incarnation.send.next, text := 0#u64, flags := i2 })
        else do
          let b1 ← seq.reached c.incarnation.timers.persist c.now
          if ((((c.incarnation.send.window = 0#u64) && b1) && (u > 0#u64)) &&
              (mss > 0#u64)) && (ts_room > 0#u64) then do
            let i2 ← output.Conn.fits bR bM eR eM c u mss
            let fits ← seq.min64 i2 ts_room
            let i3 ← lift (arrive.ACK ||| arrive.PSH)
            if fits > 0#u64 then
              ok (output.Planned.Segment { seq := c.incarnation.send.next, text := fits, flags := i3 })
            else
              ok (output.Planned.Segment { seq := c.incarnation.send.next, text := 1#u64, flags := i3 })
          else do
            let b2 ← match c.incarnation.keep_alive_owed with
              | conn.KeepAlive.No => ok false
              | conn.KeepAlive.Owed => ok true
            if (b2 && (c.incarnation.send.max = c.incarnation.send.una)) && (¬ c.incarnation.ack_owed) then do
              let i2 ← c.incarnation.send.next - 1#u64
              ok (output.Planned.Segment { seq := i2, text := 0#u64, flags := arrive.ACK })
            else do
              let o ← output.Conn.plan_ack bR bM eR eM c
              match o with
              | none => if u > 0#u64 then ok output.Planned.Held else ok output.Planned.Nothing
              | some p => ok (output.Planned.Segment p)) = ok (.Segment pl) →
      pl.flags.val.testBit 2 = false ∧ pl.flags.val.testBit 1 = false ∧
      (pl.flags.val.testBit 0 = true → pl.seq = c.incarnation.send.next) ∧
      (pl.flags.val.testBit 0 = true → ∀ at0, c.incarnation.send.fin = conn.Fin.Sent at0 →
        pl.seq.val + pl.text.val = at0.val ∨ c.incarnation.send.next.val ≤ at0.val) ∧
      pl.flags.val.testBit 4 = true := by
    intro mss ts_room ht
    obtain ⟨bf, hfg, ht⟩ := bind_ok_inv ht
    cases bf with
    | true =>
      simp only [↓reduceIte, lift, bind_ok] at ht
      obtain rfl := output.Planned.Segment.inj (ok_inj ht)
      exact ⟨or_bit2_false ack_bit2_false fin_bit2_false, or_bit_false ack_bit1_false fin_bit1_false,
        (fun _ => rfl), (fun _ at0 hs => Or.inr (fin_goes_sent_le bR bM eR eM c 0#u64 u at0 hfg hs)),
        or_bit_true_left ack_bit4_true⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at ht
      obtain ⟨_, _, ht⟩ := bind_ok_inv ht
      split at ht
      · obtain ⟨_, _, ht⟩ := bind_ok_inv ht
        obtain ⟨_, _, ht⟩ := bind_ok_inv ht
        simp only [lift, bind_ok] at ht
        split at ht
        · obtain rfl := output.Planned.Segment.inj (ok_inj ht)
          exact ⟨or_bit2_false ack_bit2_false psh_bit2_false, or_bit_false ack_bit1_false psh_bit1_false,
            (fun _ => rfl), (fun hb _ _ => by rw [or_bit_false ack_bit0_false psh_bit0_false] at hb; cases hb),
            or_bit_true_left ack_bit4_true⟩
        · obtain rfl := output.Planned.Segment.inj (ok_inj ht)
          exact ⟨or_bit2_false ack_bit2_false psh_bit2_false, or_bit_false ack_bit1_false psh_bit1_false,
            (fun _ => rfl), (fun hb _ _ => by rw [or_bit_false ack_bit0_false psh_bit0_false] at hb; cases hb),
            or_bit_true_left ack_bit4_true⟩
      · obtain ⟨_, _, ht⟩ := bind_ok_inv ht
        split at ht
        · obtain ⟨_, _, ht⟩ := bind_ok_inv ht
          obtain rfl := output.Planned.Segment.inj (ok_inj ht)
          exact ⟨ack_bit2_false, ack_bit1_false, (fun hb => by rw [ack_bit0_false] at hb; cases hb),
            (fun hb _ _ => by rw [ack_bit0_false] at hb; cases hb), ack_bit4_true⟩
        · obtain ⟨o, ho, ht⟩ := bind_ok_inv ht
          cases o with
          | none => by_cases hu : u > 0#u64 <;> simp [hu] at ht
          | some p =>
            obtain rfl := output.Planned.Segment.inj (ok_inj ht)
            unfold output.Conn.plan_ack at ho; obtain ⟨_, _, ho⟩ := bind_ok_inv ho
            split at ho
            · obtain rfl := Option.some.inj (ok_inj ho)
              exact ⟨ack_bit2_false, ack_bit1_false, (fun hb => by rw [ack_bit0_false] at hb; cases hb),
                (fun hb _ _ => by rw [ack_bit0_false] at hb; cases hb), ack_bit4_true⟩
            · cases ok_inj ho
  unfold output.Conn.plan_ecn_hold at h
  obtain ⟨mss, _, h⟩ := bind_ok_inv h
  obtain ⟨ts_room, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  split at h
  · obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    split at h
    · obtain ⟨fin, hfg, h⟩ := bind_ok_inv h
      simp only [lift, bind_ok] at h
      cases fin with
      | true =>
        simp only [↓reduceIte, lift, bind_ok] at h
        obtain rfl := output.Planned.Segment.inj (ok_inj h)
        exact ⟨or_bit2_false (or_bit2_false ack_bit2_false psh_bit2_false) fin_bit2_false,
          or_bit_false (or_bit_false ack_bit1_false psh_bit1_false) fin_bit1_false, (fun _ => rfl),
          (fun _ at0 hs => Or.inr (fin_goes_sent_le bR bM eR eM c _ u at0 hfg hs)),
          or_bit_true_left (or_bit_true_left ack_bit4_true)⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        obtain rfl := output.Planned.Segment.inj (ok_inj h)
        exact ⟨or_bit2_false ack_bit2_false psh_bit2_false, or_bit_false ack_bit1_false psh_bit1_false,
          (fun _ => rfl), (fun hb _ _ => by rw [or_bit_false ack_bit0_false psh_bit0_false] at hb; cases hb),
          or_bit_true_left ack_bit4_true⟩
    · exact htail mss ts_room h
  · exact htail mss ts_room h

private theorem plan_new_tx_flag_facts {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (u : U64) (counted : Bool) (pl : output.Plan)
    (h : output.Conn.plan_new_tx bR bM eR eM c u counted = ok (.Segment pl)) :
    pl.flags.val.testBit 2 = false ∧ pl.flags.val.testBit 1 = false ∧
    (pl.flags.val.testBit 0 = true → pl.seq = c.incarnation.send.next) ∧
    (pl.flags.val.testBit 0 = true → ∀ at0, c.incarnation.send.fin = conn.Fin.Sent at0 →
      pl.seq.val + pl.text.val = at0.val ∨ c.incarnation.send.next.val ≤ at0.val) ∧
    pl.flags.val.testBit 4 = true := by
  have hpersist : ∀ (c1 : conn.Conn B E) (s : conn.Sending) (mss ts_room : U64) (cond : Bool),
      s.next = c.incarnation.send.next →
      (do
        let b1 ← seq.reached c.incarnation.timers.persist c.now
        if (((cond && b1) && (u > 0#u64)) && (mss > 0#u64)) && (ts_room > 0#u64) then do
          let i ← output.Conn.fits bR bM eR eM c1 u mss
          let fits ← seq.min64 i ts_room
          let i1 ← lift (arrive.ACK ||| arrive.PSH)
          if fits > 0#u64 then
            ok (output.Planned.Segment { seq := s.next, text := fits, flags := i1 })
          else
            ok (output.Planned.Segment { seq := s.next, text := 1#u64, flags := i1 })
        else do
          let b2 ← match c.incarnation.keep_alive_owed with
            | conn.KeepAlive.No => ok false
            | conn.KeepAlive.Owed => ok true
          if (b2 && (s.max = s.una)) && (¬ c.incarnation.ack_owed) then do
            let i ← s.next - 1#u64
            ok (output.Planned.Segment { seq := i, text := 0#u64, flags := arrive.ACK })
          else do
            let o ← output.Conn.plan_ack bR bM eR eM c1
            match o with
            | none => if u > 0#u64 then ok output.Planned.Held else ok output.Planned.Nothing
            | some p => ok (output.Planned.Segment p)) = ok (.Segment pl) →
      pl.flags.val.testBit 2 = false ∧ pl.flags.val.testBit 1 = false ∧
      (pl.flags.val.testBit 0 = true → pl.seq = c.incarnation.send.next) ∧
      (pl.flags.val.testBit 0 = true → ∀ at0, c.incarnation.send.fin = conn.Fin.Sent at0 →
        pl.seq.val + pl.text.val = at0.val ∨ c.incarnation.send.next.val ≤ at0.val) ∧
      pl.flags.val.testBit 4 = true := by
    intro c1 s mss ts_room cond hsn hp
    obtain ⟨_, _, hp⟩ := bind_ok_inv hp
    split at hp
    · obtain ⟨_, _, hp⟩ := bind_ok_inv hp
      obtain ⟨_, _, hp⟩ := bind_ok_inv hp
      simp only [lift, bind_ok] at hp
      split at hp
      · obtain rfl := output.Planned.Segment.inj (ok_inj hp)
        exact ⟨or_bit2_false ack_bit2_false psh_bit2_false, or_bit_false ack_bit1_false psh_bit1_false,
          (fun _ => hsn), (fun hb _ _ => by rw [or_bit_false ack_bit0_false psh_bit0_false] at hb; cases hb),
          or_bit_true_left ack_bit4_true⟩
      · obtain rfl := output.Planned.Segment.inj (ok_inj hp)
        exact ⟨or_bit2_false ack_bit2_false psh_bit2_false, or_bit_false ack_bit1_false psh_bit1_false,
          (fun _ => hsn), (fun hb _ _ => by rw [or_bit_false ack_bit0_false psh_bit0_false] at hb; cases hb),
          or_bit_true_left ack_bit4_true⟩
    · obtain ⟨_, _, hp⟩ := bind_ok_inv hp
      split at hp
      · obtain ⟨_, _, hp⟩ := bind_ok_inv hp
        obtain rfl := output.Planned.Segment.inj (ok_inj hp)
        exact ⟨ack_bit2_false, ack_bit1_false, (fun hb => by rw [ack_bit0_false] at hb; cases hb),
          (fun hb _ _ => by rw [ack_bit0_false] at hb; cases hb), ack_bit4_true⟩
      · obtain ⟨o, ho, hp⟩ := bind_ok_inv hp
        cases o with
        | none => by_cases hu : u > 0#u64 <;> simp [hu] at hp
        | some p =>
          obtain rfl := output.Planned.Segment.inj (ok_inj hp)
          unfold output.Conn.plan_ack at ho; obtain ⟨_, _, ho⟩ := bind_ok_inv ho
          split at ho
          · obtain rfl := Option.some.inj (ok_inj ho)
            exact ⟨ack_bit2_false, ack_bit1_false, (fun hb => by rw [ack_bit0_false] at hb; cases hb),
              (fun hb _ _ => by rw [ack_bit0_false] at hb; cases hb), ack_bit4_true⟩
          · cases ok_inj ho
  unfold output.Conn.plan_new_tx at h
  split at h
  · exact plan_ecn_hold_flag_facts bR bM eR eM c u pl h
  · obtain ⟨mss, _, h⟩ := bind_ok_inv h
    obtain ⟨ts_room, _, h⟩ := bind_ok_inv h
    obtain ⟨⟨r, in_fast⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
    obtain ⟨hold, _, h⟩ := bind_ok_inv h
    split at h
    · obtain ⟨⟨s, r1, text⟩, hs_eq_m, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
      have hs_eq : s = c.incarnation.send := by
        split at hs_eq_m
        · obtain ⟨_, _, hs_eq_m⟩ := bind_ok_inv hs_eq_m
          obtain ⟨_, _, hs_eq_m⟩ := bind_ok_inv hs_eq_m
          obtain ⟨⟨r2, b1⟩, _, hs_eq_m⟩ := bind_ok_inv hs_eq_m
          simp only [uncurry_apply_pair] at hs_eq_m
          obtain ⟨⟨s1, i⟩, hs1, hs_eq_m⟩ := bind_ok_inv hs_eq_m
          simp only [uncurry_apply_pair] at hs_eq_m
          have hs1_eq : s1 = c.incarnation.send := by
            split at hs1
            · obtain ⟨_, _, hs1⟩ := bind_ok_inv hs1
              obtain ⟨_, _, hs1⟩ := bind_ok_inv hs1
              simp only [lift, bind_ok] at hs1
              obtain ⟨_, _, hs1⟩ := bind_ok_inv hs1
              obtain ⟨_, _, hs1⟩ := bind_ok_inv hs1
              obtain ⟨_, _, hs1⟩ := bind_ok_inv hs1
              exact (Prod.mk.inj (ok_inj hs1)).1.symm
            · exact (Prod.mk.inj (ok_inj hs1)).1.symm
          exact ((Prod.mk.inj (ok_inj hs_eq_m)).1.symm).trans hs1_eq
        · exact (Prod.mk.inj (ok_inj hs_eq_m)).1.symm
      have hs_nxt : s.next = c.incarnation.send.next := congrArg conn.Sending.next hs_eq
      obtain ⟨fin, hfg, h⟩ := bind_ok_inv h
      split at h
      · obtain ⟨fl, hfl, h⟩ := bind_ok_inv h
        have hfl12 : fl.val.testBit 2 = false ∧ fl.val.testBit 1 = false ∧ fl.val.testBit 0 = false ∧
            fl.val.testBit 4 = true := by
          split at hfl
          · obtain rfl := ok_inj hfl
            exact ⟨or_bit2_false ack_bit2_false psh_bit2_false, or_bit_false ack_bit1_false psh_bit1_false,
              or_bit_false ack_bit0_false psh_bit0_false, or_bit_true_left ack_bit4_true⟩
          · obtain rfl := ok_inj hfl; exact ⟨ack_bit2_false, ack_bit1_false, ack_bit0_false, ack_bit4_true⟩
        cases fin with
        | true =>
          simp only [↓reduceIte, lift, bind_ok] at h
          obtain rfl := output.Planned.Segment.inj (ok_inj h)
          exact ⟨or_bit2_false hfl12.1 fin_bit2_false, or_bit_false hfl12.2.1 fin_bit1_false,
            (fun _ => hs_nxt),
            (fun _ at0 hs => Or.inr (by
              have hle := fin_goes_sent_le bR bM eR eM _ text u at0 hfg (by dsimp only; rw [hs_eq]; exact hs)
              dsimp only at hle; rw [hs_nxt] at hle; exact hle)), or_bit_true_left hfl12.2.2.2⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at h
          obtain rfl := output.Planned.Segment.inj (ok_inj h)
          exact ⟨hfl12.1, hfl12.2.1, (fun _ => hs_nxt),
            (fun hb _ _ => by rw [hfl12.2.2.1] at hb; cases hb), hfl12.2.2.2⟩
      · exact hpersist _ s mss ts_room _ hs_nxt h
    · exact hpersist _ c.incarnation.send mss ts_room _ rfl h

private theorem plan_new_cold_flag_facts {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (u : U64) (pl : output.Plan)
    (h : output.Conn.plan_new_cold bR bM eR eM c u = ok (.Segment pl)) :
    pl.flags.val.testBit 2 = false ∧ pl.flags.val.testBit 1 = false ∧
    (pl.flags.val.testBit 0 = true → pl.seq = c.incarnation.send.next) ∧
    (pl.flags.val.testBit 0 = true → ∀ at0, c.incarnation.send.fin = conn.Fin.Sent at0 →
      pl.seq.val + pl.text.val = at0.val ∨ c.incarnation.send.next.val ≤ at0.val) ∧
    pl.flags.val.testBit 4 = true := by
  unfold output.Conn.plan_new_cold at h
  obtain ⟨o, ho, h⟩ := bind_ok_inv h
  cases o with
  | some p =>
    obtain rfl := output.Planned.Segment.inj (ok_inj h)
    exact plan_limited_transmit_flag_facts bR bM eR eM c u p ho
  | none =>
    simp only [lift, bind_ok] at h
    split at h
    · unfold output.Conn.plan_new_initial at h
      simp only [lift, bind_ok] at h
      split at h
      · exact plan_new_tx_flag_facts bR bM eR eM c u true pl h
      · obtain ⟨⟨a, text⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
        have hr := plan_new_text_flag_facts bR bM eR eM _ u text pl h
        exact hr
    · exact plan_new_tx_flag_facts bR bM eR eM c u false pl h

private theorem plan_new_flag_facts {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (pl : output.Plan)
    (h : output.Conn.plan_new bR bM eR eM c = ok (.Segment pl)) :
    pl.flags.val.testBit 2 = false ∧ pl.flags.val.testBit 1 = false ∧
    (pl.flags.val.testBit 0 = true → pl.seq = c.incarnation.send.next) ∧
    (pl.flags.val.testBit 0 = true → ∀ at0, c.incarnation.send.fin = conn.Fin.Sent at0 →
      pl.seq.val + pl.text.val = at0.val ∨ c.incarnation.send.next.val ≤ at0.val) ∧
    pl.flags.val.testBit 4 = true := by
  unfold output.Conn.plan_new at h
  obtain ⟨u, _, h⟩ := bind_ok_inv h
  split at h
  · obtain ⟨⟨f, b⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
    obtain ⟨⟨ka, b1⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
    split at h
    · obtain ⟨o, ho, h⟩ := bind_ok_inv h
      unfold output.segment_or_nothing at h
      cases o with
      | none => cases ok_inj h
      | some p =>
        obtain rfl := output.Planned.Segment.inj (ok_inj h)
        unfold output.Conn.plan_ack at ho; obtain ⟨_, _, ho⟩ := bind_ok_inv ho
        split at ho
        · obtain rfl := Option.some.inj (ok_inj ho)
          exact ⟨ack_bit2_false, ack_bit1_false, (fun hb => by rw [ack_bit0_false] at hb; cases hb),
            (fun hb _ _ => by rw [ack_bit0_false] at hb; cases hb), ack_bit4_true⟩
        · cases ok_inj ho
    · simp only [lift, bind_ok] at h
      have hf_eq : f = c.incarnation.send.fin := by
        cases h0 : c.incarnation.send.fin <;> simp_all
      split at h
      · have hr := plan_new_cold_flag_facts bR bM eR eM _ u pl h
        exact ⟨hr.1, hr.2.1, hr.2.2.1, fun hb at0 hs => hr.2.2.2.1 hb at0 (by dsimp only; rw [hf_eq]; exact hs),
          hr.2.2.2.2⟩
      · obtain ⟨⟨a, text⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
        have hr := plan_new_text_flag_facts bR bM eR eM _ u text pl h
        exact ⟨hr.1, hr.2.1, hr.2.2.1, fun hb at0 hs => hr.2.2.2.1 hb at0 (by dsimp only; rw [hf_eq]; exact hs),
          hr.2.2.2.2⟩
  · simp only [lift, bind_ok] at h
    split at h
    · exact plan_new_cold_flag_facts bR bM eR eM _ u pl h
    · obtain ⟨⟨a, text⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
      have hr := plan_new_text_flag_facts bR bM eR eM _ u text pl h
      exact hr

private theorem plan_resend_flag_facts {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (p : output.Plan)
    (h : output.Conn.plan_resend bR bM eR eM c = ok (some p)) :
    p.flags.val.testBit 2 = false ∧ p.flags.val.testBit 1 = false ∧
    (p.flags.val.testBit 0 = true → c.incarnation.send.fin = conn.Fin.Queued → False) ∧
    (p.flags.val.testBit 0 = true → ∀ at0, c.incarnation.send.fin = conn.Fin.Sent at0 →
      p.seq.val + p.text.val = at0.val ∨ c.incarnation.send.next.val ≤ at0.val) ∧
    p.flags.val.testBit 4 = true := by
  unfold output.Conn.plan_resend at h
  obtain ⟨⟨r, b⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
  split at h
  · unfold output.Conn.plan_lost at h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
    split at h
    · cases ok_inj h
    · simp only [lift, bind_ok] at h
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      split at h
      · cases ok_inj h
      · obtain ⟨p0, hp0, h⟩ := bind_ok_inv h
        obtain rfl := Option.some.inj (ok_inj h)
        exact plan_again_flag_facts bR bM eR eM _ _ _ p0 hp0
  · unfold output.Conn.plan_first at h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
    obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
    simp only [lift, bind_ok] at h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨p0, hp0, h⟩ := bind_ok_inv h
    split at h
    · cases ok_inj h
    · obtain rfl := Option.some.inj (ok_inj h)
      exact plan_again_flag_facts bR bM eR eM _ _ _ p0 hp0

private theorem plan_syn_flag_facts {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (fl : U8) (p : output.Plan)
    (hfl2 : fl.val.testBit 2 = false) (hfl0 : fl.val.testBit 0 = false)
    (hfl1 : fl.val.testBit 1 = true)
    (h : output.Conn.plan_syn bR bM eR eM c fl = ok (some p)) :
    p.flags.val.testBit 2 = false ∧
    (p.flags.val.testBit 1 = true → p.seq = c.incarnation.send.iss ∧ p.text = 0#u64 ∧ p.flags.val.testBit 0 = false) ∧
    p.text = 0#u64 ∧ p.flags.val.testBit 0 = false ∧
    (p.flags.val.testBit 1 = true → p.flags = fl) ∧
    (p.flags.val.testBit 1 = false → p.flags.val.testBit 4 = true) ∧
    (c.incarnation.state = .SynSent → p.flags.val.testBit 1 = true) := by
  unfold output.Conn.plan_syn at h
  split at h
  · obtain rfl := Option.some.inj (ok_inj h)
    exact ⟨hfl2, fun _ => ⟨rfl, rfl, hfl0⟩, rfl, hfl0, fun _ => rfl,
      (fun h1 => by rw [hfl1] at h1; cases h1), fun _ => hfl1⟩
  · have hf := plan_ack_flag_facts bR bM eR eM c p h
    unfold output.Conn.plan_ack at h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    split at h
    · obtain rfl := Option.some.inj (ok_inj h)
      exact ⟨hf.no_rst, hf.syn_at_iss, rfl, ack_bit0_false,
        (fun hs => by rw [ack_bit1_false] at hs; cases hs), (fun _ => ack_bit4_true),
        (fun hss => (hf.synSent_only hss).2.2)⟩
    · cases ok_inj h

private theorem plan_open_flag_facts {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (pl : output.Plan)
    (h : output.Conn.plan_open bR bM eR eM c = ok (.Segment pl)) :
    pl.flags.val.testBit 2 = false ∧
    (pl.flags.val.testBit 1 = true → pl.seq = c.incarnation.send.iss ∧ pl.text = 0#u64 ∧ pl.flags.val.testBit 0 = false) ∧
    (pl.flags.val.testBit 0 = true → c.incarnation.send.fin = conn.Fin.Queued →
      pl.seq = c.incarnation.send.next ∧ c.incarnation.send.next ≠ c.incarnation.send.iss) ∧
    (pl.flags.val.testBit 0 = true → ∀ at0, c.incarnation.send.fin = conn.Fin.Sent at0 →
      pl.seq.val + pl.text.val = at0.val ∨ c.incarnation.send.next.val ≤ at0.val) ∧
    (pl.flags.val.testBit 1 = true → c.incarnation.send.next = c.incarnation.send.iss) ∧
    (pl.flags.val.testBit 1 = true → pl.flags = arrive.SYN ||| arrive.ACK) ∧
    (pl.flags.val.testBit 1 = false → pl.flags.val.testBit 4 = true) := by
  unfold output.Conn.plan_open at h
  split at h
  · rename_i heq_ni
    simp only [lift, bind_ok] at h
    obtain ⟨o, ho, h⟩ := bind_ok_inv h
    unfold output.segment_or_nothing at h
    cases o with
    | none => cases ok_inj h
    | some p =>
      obtain rfl := output.Planned.Segment.inj (ok_inj h)
      obtain ⟨h2, hs, _, hf0, synFlags, h4, -⟩ := plan_syn_flag_facts bR bM eR eM c _ p
        (or_bit2_false syn_bit2_false ack_bit2_false) (or_bit_false syn_bit0_false ack_bit0_false)
        (or_bit_true_left syn_bit1_true) ho
      exact ⟨h2, hs, (fun h0 _ => by rw [hf0] at h0; cases h0),
        (fun h0 _ _ => by rw [hf0] at h0; cases h0), (fun _ => heq_ni), synFlags, h4⟩
  · rename_i hne_ni
    obtain ⟨⟨r, b⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
    split at h
    · obtain ⟨h2, h1, h0, hfs, h4⟩ := plan_new_flag_facts bR bM eR eM _ pl h
      exact ⟨h2, (fun ht => by rw [h1] at ht; cases ht), (fun hb _ => ⟨h0 hb, hne_ni⟩), hfs,
        (fun ht => by rw [h1] at ht; cases ht), (fun ht => by rw [h1] at ht; cases ht), (fun _ => h4)⟩
    · unfold output.Conn.plan_owed at h
      obtain ⟨o, ho, h⟩ := bind_ok_inv h
      cases o with
      | none =>
        obtain ⟨h2, h1, h0, hfs, h4⟩ := plan_new_flag_facts bR bM eR eM _ pl h
        exact ⟨h2, (fun ht => by rw [h1] at ht; cases ht), (fun hb _ => ⟨h0 hb, hne_ni⟩), hfs,
          (fun ht => by rw [h1] at ht; cases ht), (fun ht => by rw [h1] at ht; cases ht), (fun _ => h4)⟩
      | some p =>
        obtain ⟨sh, _, h⟩ := bind_ok_inv h
        split at h
        · obtain ⟨o1, ho1, h⟩ := bind_ok_inv h
          cases o1 with
          | none => cases ok_inj h
          | some a =>
            obtain rfl := output.Planned.Segment.inj (ok_inj h)
            have hf := plan_ack_flag_facts bR bM eR eM _ a ho1
            have noSyn : a.flags.val.testBit 1 = false := by
              unfold output.Conn.plan_ack at ho1
              obtain ⟨_, _, ho1⟩ := bind_ok_inv ho1
              split at ho1
              · obtain rfl := Option.some.inj (ok_inj ho1)
                exact ack_bit1_false
              · cases ok_inj ho1
            exact ⟨hf.no_rst, hf.syn_at_iss, hf.fin_queued_at_next, hf.fin_sent_at_ge,
              (fun ht => by rw [noSyn] at ht; cases ht), (fun ht => by rw [noSyn] at ht; cases ht),
              hf.ack_unless_syn⟩
        · obtain rfl := output.Planned.Segment.inj (ok_inj h)
          obtain ⟨h2, h1, h0, hfs, h4⟩ := plan_resend_flag_facts bR bM eR eM _ p ho
          exact ⟨h2, (fun ht => by rw [h1] at ht; cases ht), (fun hb hq => False.elim (h0 hb hq)), hfs,
            (fun ht => by rw [h1] at ht; cases ht), (fun ht => by rw [h1] at ht; cases ht), (fun _ => h4)⟩

private theorem syn_ack_has_ack : ((arrive.SYN ||| arrive.ACK) &&& arrive.ACK) ≠ 0#u8 := by
  unfold arrive.SYN arrive.ACK; decide

/-- **Unconditional `PlanFlagFacts` for `output.Conn.plan`**. -/
theorem plan_flag_facts {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (pl : output.Plan)
    (h : output.Conn.plan bR bM eR eM c = ok (.Segment pl)) :
    PlanFlagFacts c pl := by
  unfold output.Conn.plan at h
  cases hst : c.incarnation.state <;> simp only [hst] at h
  · obtain ⟨o, ho, h⟩ := bind_ok_inv h; unfold output.segment_or_nothing at h
    cases o with | none => cases ok_inj h | some p => obtain rfl := output.Planned.Segment.inj (ok_inj h); exact plan_ack_flag_facts bR bM eR eM c p ho
  · obtain ⟨o, ho, h⟩ := bind_ok_inv h; unfold output.segment_or_nothing at h
    cases o with | none => cases ok_inj h | some p => obtain rfl := output.Planned.Segment.inj (ok_inj h); exact plan_ack_flag_facts bR bM eR eM c p ho
  · obtain ⟨o, ho, h⟩ := bind_ok_inv h; unfold output.segment_or_nothing at h
    cases o with | none => cases ok_inj h | some p =>
      obtain rfl := output.Planned.Segment.inj (ok_inj h)
      obtain ⟨h2, hs, ht0, hf0, synFlags, h4, hss1⟩ := plan_syn_flag_facts bR bM eR eM c arrive.SYN p syn_bit2_false syn_bit0_false
        syn_bit1_true ho
      exact ⟨h2, hs, (fun htw => by rw [hst] at htw; cases htw), (fun hss => ⟨ht0, hf0, hss1 hss⟩),
        (fun h0 _ => by rw [hf0] at h0; cases h0), (fun h0 _ _ => by rw [hf0] at h0; cases h0),
        (fun hsr _ => by rw [hst] at hsr; cases hsr), (fun _ => Or.inl hst),
        (fun hsr => by rw [hst] at hsr; cases hsr), (fun hs => by rw [hst]; exact synFlags hs), h4⟩
  · unfold output.Conn.plan_syn_received at h
    split at h
    · rename_i heq_ni
      simp only [lift, bind_ok] at h
      obtain ⟨o, ho, h⟩ := bind_ok_inv h; unfold output.segment_or_nothing at h
      cases o with | none => cases ok_inj h | some p =>
        obtain rfl := output.Planned.Segment.inj (ok_inj h)
        obtain ⟨h2, hs, ht0, hf0, synFlags, h4, -⟩ := plan_syn_flag_facts bR bM eR eM c _ p
          (or_bit2_false syn_bit2_false ack_bit2_false) (or_bit_false syn_bit0_false ack_bit0_false)
          (or_bit_true_left syn_bit1_true) ho
        have hsa : p.flags.val.testBit 1 = true → (p.flags &&& arrive.ACK) ≠ 0#u8 := by
          intro _
          rw [output.Conn.plan_syn, ite_eq_left heq_ni] at ho
          obtain rfl := Option.some.inj (ok_inj ho)
          exact syn_ack_has_ack
        exact ⟨h2, hs, (fun htw => by rw [hst] at htw; cases htw), (fun hss => by rw [hst] at hss; cases hss),
          (fun h0 _ => by rw [hf0] at h0; cases h0), (fun h0 _ _ => by rw [hf0] at h0; cases h0),
          (fun _ h1 => hsa h1), (fun _ => Or.inr heq_ni),
          (fun _ => ht0), (fun hs => by rw [hst]; exact synFlags hs), h4⟩
    · rename_i hne_ni
      obtain ⟨⟨f, b⟩, hfb, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
      have hfb_eq : f = c.incarnation.send.fin ∧ (b = true → c.incarnation.send.fin = conn.Fin.Queued) := by
        cases h0 : c.incarnation.send.fin <;> simp_all
      split at h
      · rename_i hb_t
        have hq := hfb_eq.2 hb_t
        split at h
        · simp only [lift, bind_ok] at h
          obtain rfl := output.Planned.Segment.inj (ok_inj h)
          exact ⟨or_bit2_false fin_bit2_false ack_bit2_false,
            (fun h1 => by rw [or_bit_false fin_bit1_false ack_bit1_false] at h1; cases h1),
            (fun htw => by rw [hst] at htw; cases htw),
            (fun hss => by rw [hst] at hss; cases hss),
            (fun _ _ => ⟨rfl, hne_ni⟩),
            (fun _ _ hs => by rw [hq] at hs; cases hs),
            (fun _ h1 => by rw [or_bit_false fin_bit1_false ack_bit1_false] at h1; cases h1),
            (fun h1 => by rw [or_bit_false fin_bit1_false ack_bit1_false] at h1; cases h1),
            (fun _ => rfl), (fun h1 => by rw [or_bit_false fin_bit1_false ack_bit1_false] at h1; cases h1),
            (fun _ => fin_ack_bit4_true)⟩
        · obtain ⟨o, ho, h⟩ := bind_ok_inv h; unfold output.segment_or_nothing at h
          cases o with | none => cases ok_inj h | some p =>
            obtain rfl := output.Planned.Segment.inj (ok_inj h)
            have hf := plan_ack_flag_facts bR bM eR eM _ p ho
            exact ⟨hf.no_rst, hf.syn_at_iss, (fun htw => by rw [hst] at htw; cases htw),
              (fun hss => by rw [hst] at hss; cases hss),
              (fun h0 hq0 => hf.fin_queued_at_next h0 (by dsimp only; rw [hfb_eq.1]; exact hq0)),
              (fun h0 at0 hs0 => hf.fin_sent_at_ge h0 at0 (by dsimp only; rw [hfb_eq.1]; exact hs0)),
              (fun hsr h1 => hf.syn_recv_syn_has_ack hsr h1),
              (fun h1 => hf.syn_only_at_unacked h1), hf.synRecv_no_text, hf.syn_flags,
              hf.ack_unless_syn⟩
      · obtain ⟨o, ho, h⟩ := bind_ok_inv h; unfold output.segment_or_nothing at h
        cases o with | none => cases ok_inj h | some p =>
          obtain rfl := output.Planned.Segment.inj (ok_inj h)
          have hf := plan_ack_flag_facts bR bM eR eM _ p ho
          exact ⟨hf.no_rst, hf.syn_at_iss, (fun htw => by rw [hst] at htw; cases htw),
            (fun hss => by rw [hst] at hss; cases hss),
            (fun h0 hq0 => hf.fin_queued_at_next h0 (by dsimp only; rw [hfb_eq.1]; exact hq0)),
            (fun h0 at0 hs0 => hf.fin_sent_at_ge h0 at0 (by dsimp only; rw [hfb_eq.1]; exact hs0)),
            (fun hsr h1 => hf.syn_recv_syn_has_ack hsr h1),
            (fun h1 => hf.syn_only_at_unacked h1), hf.synRecv_no_text, hf.syn_flags,
            hf.ack_unless_syn⟩
  · obtain ⟨h2, hs, hfq, hfs, hsu, synFlags, h4⟩ := plan_open_flag_facts bR bM eR eM c pl h
    exact ⟨h2, hs, (fun htw => by rw [hst] at htw; cases htw), (fun hss => by rw [hst] at hss; cases hss), hfq, hfs,
      (fun hsr _ => by rw [hst] at hsr; cases hsr), (fun h1 => Or.inr (hsu h1)),
      (fun hsr => by rw [hst] at hsr; cases hsr), (fun hs => by rw [hst]; exact synFlags hs), h4⟩
  · obtain ⟨h2, hs, hfq, hfs, hsu, synFlags, h4⟩ := plan_open_flag_facts bR bM eR eM c pl h
    exact ⟨h2, hs, (fun htw => by rw [hst] at htw; cases htw), (fun hss => by rw [hst] at hss; cases hss), hfq, hfs,
      (fun hsr _ => by rw [hst] at hsr; cases hsr), (fun h1 => Or.inr (hsu h1)),
      (fun hsr => by rw [hst] at hsr; cases hsr), (fun hs => by rw [hst]; exact synFlags hs), h4⟩
  · obtain ⟨h2, hs, hfq, hfs, hsu, synFlags, h4⟩ := plan_open_flag_facts bR bM eR eM c pl h
    exact ⟨h2, hs, (fun htw => by rw [hst] at htw; cases htw), (fun hss => by rw [hst] at hss; cases hss), hfq, hfs,
      (fun hsr _ => by rw [hst] at hsr; cases hsr), (fun h1 => Or.inr (hsu h1)),
      (fun hsr => by rw [hst] at hsr; cases hsr), (fun hs => by rw [hst]; exact synFlags hs), h4⟩
  · obtain ⟨h2, hs, hfq, hfs, hsu, synFlags, h4⟩ := plan_open_flag_facts bR bM eR eM c pl h
    exact ⟨h2, hs, (fun htw => by rw [hst] at htw; cases htw), (fun hss => by rw [hst] at hss; cases hss), hfq, hfs,
      (fun hsr _ => by rw [hst] at hsr; cases hsr), (fun h1 => Or.inr (hsu h1)),
      (fun hsr => by rw [hst] at hsr; cases hsr), (fun hs => by rw [hst]; exact synFlags hs), h4⟩
  · obtain ⟨h2, hs, hfq, hfs, hsu, synFlags, h4⟩ := plan_open_flag_facts bR bM eR eM c pl h
    exact ⟨h2, hs, (fun htw => by rw [hst] at htw; cases htw), (fun hss => by rw [hst] at hss; cases hss), hfq, hfs,
      (fun hsr _ => by rw [hst] at hsr; cases hsr), (fun h1 => Or.inr (hsu h1)),
      (fun hsr => by rw [hst] at hsr; cases hsr), (fun hs => by rw [hst]; exact synFlags hs), h4⟩
  · obtain ⟨h2, hs, hfq, hfs, hsu, synFlags, h4⟩ := plan_open_flag_facts bR bM eR eM c pl h
    exact ⟨h2, hs, (fun htw => by rw [hst] at htw; cases htw), (fun hss => by rw [hst] at hss; cases hss), hfq, hfs,
      (fun hsr _ => by rw [hst] at hsr; cases hsr), (fun h1 => Or.inr (hsu h1)),
      (fun hsr => by rw [hst] at hsr; cases hsr), (fun hs => by rw [hst]; exact synFlags hs), h4⟩
  · obtain ⟨o, ho, h⟩ := bind_ok_inv h; unfold output.segment_or_nothing at h
    cases o with | none => cases ok_inj h | some p => obtain rfl := output.Planned.Segment.inj (ok_inj h); exact plan_ack_flag_facts bR bM eR eM c p ho

/-- Every plan outside `SYN-SENT` carries `ACK` (bit 4): a non-SYN plan by `ack_unless_syn`, and a
SYN plan is `<SYN,ACK>` by `syn_flags`. -/
theorem PlanFlagFacts.ack_unless_synSent {B E : Type} {c : conn.Conn B E} {pl : output.Plan}
    (h : PlanFlagFacts c pl) (hst : c.incarnation.state ≠ .SynSent) :
    pl.flags.val.testBit 4 = true := by
  cases h1 : pl.flags.val.testBit 1 with
  | false => exact h.ack_unless_syn h1
  | true =>
    have hf := h.syn_flags h1
    have hsa : pl.flags = arrive.SYN ||| arrive.ACK := by
      rw [hf]
      cases hs : c.incarnation.state <;> first | exact absurd hs hst | rfl
    exact (congrArg (fun f : U8 => f.val.testBit 4) hsa).trans syn_ack_bit4_true

/-- A plan carrying text already has a send cursor beyond the SYN. -/
theorem plan_text_after_syn_cursor {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (plan : output.Plan)
    (run : output.Conn.plan bR bM eR eM row = ok (.Segment plan))
    (positive : 0 < plan.text.val) :
    row.incarnation.send.next ≠ row.incarnation.send.iss := by
  intro same
  have facts := plan_flag_facts bR bM eR eM row plan run
  have impossibleOpen (openRun : output.Conn.plan_open bR bM eR eM row = ok (.Segment plan)) : False := by
    unfold output.Conn.plan_open at openRun
    simp only [same, ↓reduceIte, lift, bind_ok] at openRun
    obtain ⟨chosen, chosenRun, result⟩ := bind_ok_inv openRun
    unfold output.segment_or_nothing at result
    cases chosen with
    | none => cases ok_inj result
    | some syn =>
      obtain rfl := output.Planned.Segment.inj (ok_inj result)
      rw [output.Conn.plan_syn, ite_eq_left same] at chosenRun
      obtain rfl := Option.some.inj (ok_inj chosenRun)
      exact Nat.lt_irrefl 0 positive
  unfold output.Conn.plan at run
  cases state : row.incarnation.state <;> simp only [state] at run
  all_goals first
    | exact impossibleOpen run
    | have zero := facts.synSent_only state
      rw [zero.1] at positive
      exact Nat.lt_irrefl 0 positive
    | have zero := facts.synRecv_no_text state
      rw [zero] at positive
      exact Nat.lt_irrefl 0 positive
    | have zero := facts.tw_ack_only state
      rw [zero.1] at positive
      exact Nat.lt_irrefl 0 positive
    | obtain ⟨chosen, chosenRun, result⟩ := bind_ok_inv run
      unfold output.segment_or_nothing at result
      cases chosen with
      | none => cases ok_inj result
      | some ack =>
        obtain rfl := output.Planned.Segment.inj (ok_inj result)
        unfold output.Conn.plan_ack at chosenRun
        obtain ⟨_, _, chosenRun⟩ := bind_ok_inv chosenRun
        split at chosenRun
        · obtain rfl := Option.some.inj (ok_inj chosenRun)
          exact Nat.lt_irrefl 0 positive
        · cases ok_inj chosenRun

/-- **Unconditional `no_rst_bit` for `output.Conn.plan`**. -/
theorem plan_no_rst_bit {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (pl : output.Plan)
    (h : output.Conn.plan bR bM eR eM c = ok (.Segment pl)) :
    pl.flags.val.testBit 2 = false :=
  (plan_flag_facts bR bM eR eM c pl h).no_rst

/-- **Unconditional `PlanFlagFacts` for `plan_row`** (`flags = 1#u8`). -/
theorem plan_row_flag_facts {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row after : conn.Conn B E) (key : Array U8 32#usize)
    (built built' : output.Built) (now : U64) (flags : U8)
    (hrun : plan_row bR bM eR eM row key built now = ok (flags, after, built'))
    (h1 : flags = 1#u8) :
    PlanFlagFacts after built'.plan := by
  have hne : flags ≠ 0#u8 := by rw [h1]; decide
  have hnot_pa : PLAN_AGAIN ≠ flags := by rw [h1]; unfold PLAN_AGAIN; decide
  have finishBuild : ∀ (cur : conn.Conn B E) (clk : U64) (chosen : output.Plan),
      PlanFlagFacts cur chosen →
      (do
        let output ← output.Conn.build bR bM eR eM { cur with now := clk } chosen
        match output with
        | none => ok (0#u8, { cur with now := clk }, built)
        | some out => ok (1#u8, { cur with now := clk }, out)) = ok (flags, after, built') →
      PlanFlagFacts after built'.plan := by
    intro cur clk chosen hf hbr
    obtain ⟨o, hb, hfin⟩ := bind_ok_inv hbr
    cases o with
    | none => exact absurd (Prod.mk.inj (ok_inj hfin)).1.symm hne
    | some out =>
      obtain ⟨_, hp_ab⟩ := Prod.mk.inj (ok_inj hfin)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp_ab
      rw [TcpLayerSegmentOut.build_facts bR bM eR eM { cur with now := clk } chosen out hb]
      exact ⟨hf.no_rst, hf.syn_at_iss, hf.tw_ack_only, hf.synSent_only, hf.fin_queued_at_next, hf.fin_sent_at_ge,
        hf.syn_recv_syn_has_ack, hf.syn_only_at_unacked, hf.synRecv_no_text, hf.syn_flags, hf.ack_unless_syn⟩
  unfold plan_row at hrun
  obtain ⟨_, _, hrun⟩ := bind_ok_inv hrun
  obtain ⟨selected, _, hrun⟩ := bind_ok_inv hrun
  obtain ⟨plan, planned, hrun⟩ := bind_ok_inv hrun
  cases plan with
  | Nothing => exact absurd (Prod.mk.inj (ok_inj hrun)).1.symm hne
  | Held =>
    obtain ⟨_, _, hrun⟩ := bind_ok_inv hrun
    exact absurd (Prod.mk.inj (ok_inj hrun)).1.symm hne
  | Segment pl =>
    have hpl_f : PlanFlagFacts selected pl := plan_flag_facts bR bM eR eM selected pl planned
    dsimp only at hrun
    by_cases hasText : pl.text > 0#u64
    case' neg =>
      rw [ite_eq_right hasText] at hrun
      let restarted := selected
      have unchanged : restarted = selected := rfl
      rw [← unchanged] at hrun
      have hrest_f : PlanFlagFacts restarted pl := hpl_f
    case' pos =>
      rw [ite_eq_left hasText] at hrun
      obtain ⟨idle, _, hrun⟩ := bind_ok_inv hrun
      obtain ⟨rto, _, hrun⟩ := bind_ok_inv hrun
      by_cases idleDue : idle > rto
      case' neg =>
        rw [ite_eq_right idleDue] at hrun
        let restarted := selected
        have unchanged : restarted = selected := rfl
        rw [← unchanged] at hrun
        have hrest_f : PlanFlagFacts restarted pl := hpl_f
      case' pos =>
        rw [ite_eq_left idleDue] at hrun
        obtain ⟨⟨again, restarted⟩, hrr, hrun⟩ := bind_ok_inv hrun; simp only [uncurry_apply_pair] at hrun
        have hrest_eqs : restarted.incarnation.state = selected.incarnation.state ∧
            restarted.incarnation.send = selected.incarnation.send := by
          unfold output.Conn.restart_after_idle at hrr
          obtain ⟨_, _, hrr⟩ := bind_ok_inv hrr; obtain ⟨_, _, hrr⟩ := bind_ok_inv hrr
          obtain ⟨⟨_, _⟩, _, hrr⟩ := bind_ok_inv hrr; simp only [uncurry_apply_pair] at hrr
          obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj hrr); exact ⟨rfl, rfl⟩
        have hrest_f : PlanFlagFacts restarted pl :=
          ⟨hpl_f.no_rst, fun hb => by rw [hrest_eqs.2]; exact hpl_f.syn_at_iss hb,
           fun htw => hpl_f.tw_ack_only (hrest_eqs.1.symm.trans htw),
           fun hss => hpl_f.synSent_only (hrest_eqs.1.symm.trans hss),
           fun h0 hq => by rw [hrest_eqs.2] at hq ⊢; exact hpl_f.fin_queued_at_next h0 hq,
           fun h0 at0 hs => by rw [hrest_eqs.2] at hs ⊢; exact hpl_f.fin_sent_at_ge h0 at0 hs,
           fun hsr h1 => hpl_f.syn_recv_syn_has_ack (hrest_eqs.1.symm.trans hsr) h1,
           fun h1 => by rw [hrest_eqs.1, hrest_eqs.2]; exact hpl_f.syn_only_at_unacked h1,
           fun hsr => hpl_f.synRecv_no_text (hrest_eqs.1.symm.trans hsr),
           fun h1 => by rw [hrest_eqs.1]; exact hpl_f.syn_flags h1,
           hpl_f.ack_unless_syn⟩
        by_cases retry : again = true
        case' neg => rw [ite_eq_right retry] at hrun
        case' pos =>
          rw [ite_eq_left retry] at hrun
          exact absurd (Prod.mk.inj (ok_inj hrun)).1 hnot_pa
    all_goals
      split at hrun
      · simp only [lift, bind_ok] at hrun
        split at hrun
        · obtain ⟨⟨allow, checked⟩, hchk, hrun⟩ := bind_ok_inv hrun; simp only [uncurry_apply_pair] at hrun
          obtain ⟨actualAllow, actual, actualRun, _, allowed⟩ :=
            TcpLayerTopTimersTickRow.check_retrans_r1_r2_spec bR bM eR eM restarted now
          obtain ⟨sameAllow, sameRow⟩ := Prod.mk.inj (ok_inj (actualRun.symm.trans hchk))
          subst actualAllow; subst sameRow
          cases allow with
          | true =>
            simp only [↓reduceIte] at hrun
            obtain ⟨clk, _, hrun⟩ := bind_ok_inv hrun
            have hsh := (allowed rfl).1
            exact finishBuild actual clk pl
              ⟨hrest_f.no_rst,
                fun hb => by rw [show actual.incarnation.send = restarted.incarnation.send from congrArg (·.incarnation.send) hsh]; exact hrest_f.syn_at_iss hb,
                fun htw => hrest_f.tw_ack_only ((congrArg (·.incarnation.state) hsh).symm.trans htw),
                fun hss => hrest_f.synSent_only ((congrArg (·.incarnation.state) hsh).symm.trans hss),
                fun h0 hq => by
                  have hse : actual.incarnation.send = restarted.incarnation.send := congrArg (·.incarnation.send) hsh
                  rw [hse] at hq ⊢; exact hrest_f.fin_queued_at_next h0 hq,
                fun h0 at0 hs => by
                  have hse : actual.incarnation.send = restarted.incarnation.send := congrArg (·.incarnation.send) hsh
                  rw [hse] at hs ⊢; exact hrest_f.fin_sent_at_ge h0 at0 hs,
                fun hsr h1 => hrest_f.syn_recv_syn_has_ack ((congrArg (·.incarnation.state) hsh).symm.trans hsr) h1,
                fun h1 => by
                  rw [show actual.incarnation.state = restarted.incarnation.state from congrArg (·.incarnation.state) hsh,
                    show actual.incarnation.send = restarted.incarnation.send from congrArg (·.incarnation.send) hsh]
                  exact hrest_f.syn_only_at_unacked h1,
                fun hsr => hrest_f.synRecv_no_text ((congrArg (·.incarnation.state) hsh).symm.trans hsr),
                fun h1 => by
                  rw [show actual.incarnation.state = restarted.incarnation.state from congrArg (·.incarnation.state) hsh]
                  exact hrest_f.syn_flags h1,
                hrest_f.ack_unless_syn⟩ hrun
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hrun
            obtain ⟨_, _, hrun⟩ := bind_ok_inv hrun
            obtain ⟨timers, _, hrun⟩ := bind_ok_inv hrun
            obtain ⟨ack, hAck, hrun⟩ := bind_ok_inv hrun
            cases ack with
            | none => exact absurd (Prod.mk.inj (ok_inj hrun)).1.symm hne
            | some ack =>
              obtain ⟨clk, _, hrun⟩ := bind_ok_inv hrun
              exact finishBuild _ clk ack (plan_ack_flag_facts bR bM eR eM _ ack hAck) hrun
        · obtain ⟨clk, _, hrun⟩ := bind_ok_inv hrun
          exact finishBuild _ clk pl hrest_f hrun
      · obtain ⟨clk, _, hrun⟩ := bind_ok_inv hrun
        exact finishBuild _ clk pl hrest_f hrun

/-- **Unconditional `no_rst_bit` for `plan_row`**. -/
theorem plan_row_no_rst_bit {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row after : conn.Conn B E) (key : Array U8 32#usize)
    (built built' : output.Built) (now : U64) (flags : U8)
    (hrun : plan_row bR bM eR eM row key built now = ok (flags, after, built'))
    (h1 : flags = 1#u8) :
    built'.plan.flags.val.testBit 2 = false :=
  (plan_row_flag_facts bR bM eR eM row after key built built' now flags hrun h1).no_rst

private theorem offer_flag_facts {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerRowsSelf_RowsConnInst)
    (s s1 : Tcp M Bf Rn Rw Ow) (at0 at_ : Usize) (now : U64) (len : Usize)
    (h : Tcp.offer mem s at0 now = ok (some len, s1))
    (hsel : s1.prepared = Prepared.Row at_) :
    ∃ row : conn.Conn Bf Rn,
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s1.rows at_ = ok (some row) ∧
      PlanFlagFacts row s1.built.plan := by
  have htail : ∀ (base : Tcp M Bf Rn Rw Ow) (r_in : conn.Conn Bf Rn) (back : Option (conn.Conn Bf Rn) → Rw),
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut base.rows at0 = ok (some r_in, back) →
      (if r_in.owes then do
        let (r, b) ← match r_in.reset with
          | conn.Reset.None => ok (conn.Reset.None, true)
          | conn.Reset.Owed _ _ _ _ _ _ _ => ok (r_in.reset, false)
        if b then
          let (i, eff1) ← if now > base.clock then ok (now, now) else ok (base.clock, base.clock)
          let (planned, c, b1) ← plan_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
            mem.coreconvertAsMutSelf_BufferSliceU8Inst
            mem.coreconvertAsRefSelf_RunsSliceRunInst
            mem.coreconvertAsMutSelf_RunsSliceRunInst
            { r_in with reset := r } base.key base.built eff1
          let (b2, c2, planned1) ←
            if planned = PLAN_AGAIN then do
              let (planned2, c3, b3) ← plan_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
                mem.coreconvertAsMutSelf_BufferSliceU8Inst
                mem.coreconvertAsRefSelf_RunsSliceRunInst
                mem.coreconvertAsMutSelf_RunsSliceRunInst c base.key b1 eff1
              ok (b3, c3, planned2)
            else ok (b1, c, planned)
          if planned1 != 1#u8 then
            ok (none, { base with rows := back (some c2), built := b2, clock := i })
          else
            let i2 ← output.Built.length b2
            ok (some i2, { base with rows := back (some c2), prepared := Prepared.Row at0, built := b2, clock := i })
        else
          Tcp.offer_reset mem { base with rows := back (some { r_in with reset := r }) } at0 now
      else ok (none, { base with rows := back (some r_in) })) = ok (some len, s1) →
      ∃ row : conn.Conn Bf Rn,
        mem.fictionet_corelayerRowsSelf_RowsConnInst.row s1.rows at_ = ok (some row) ∧
        PlanFlagFacts row s1.built.plan := by
    intro base r_in back hmut ht
    split at ht
    · obtain ⟨⟨r, b⟩, _, ht⟩ := bind_ok_inv ht; simp only [uncurry_apply_pair] at ht
      cases b with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at ht
        have hp := (TcpLayerTopTimersProgress.offer_reset_facts mem hRows _ s1 at0 now (some len) ht).2.2.2.1 len rfl
        rw [hp] at hsel; cases hsel
      | true =>
        simp only [↓reduceIte] at ht
        obtain ⟨⟨i_clk, eff1⟩, _, ht⟩ := bind_ok_inv ht; simp only [uncurry_apply_pair] at ht
        obtain ⟨⟨planned, c, b1⟩, hpr1, ht⟩ := bind_ok_inv ht; simp only [uncurry_apply_pair] at ht
        obtain ⟨⟨b2, c2, planned1⟩, hstep, ht⟩ := bind_ok_inv ht; simp only [uncurry_apply_pair] at ht
        have hpr : ∃ r0 b0, plan_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
            mem.coreconvertAsMutSelf_BufferSliceU8Inst
            mem.coreconvertAsRefSelf_RunsSliceRunInst
            mem.coreconvertAsMutSelf_RunsSliceRunInst r0 base.key b0 eff1 = ok (planned1, c2, b2) := by
          split at hstep
          · obtain ⟨⟨p2, c3, b3⟩, hpr2, hstep⟩ := bind_ok_inv hstep; simp only [uncurry_apply_pair] at hstep
            obtain ⟨rfl, hp⟩ := Prod.mk.inj (ok_inj hstep); obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
            exact ⟨c, b1, hpr2⟩
          · obtain ⟨rfl, hp⟩ := Prod.mk.inj (ok_inj hstep); obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
            exact ⟨{ r_in with reset := r }, base.built, hpr1⟩
        obtain ⟨r0, b0, hpr⟩ := hpr
        split at ht
        · cases (Prod.mk.inj (ok_inj ht)).1
        · rename_i hnot
          have h1 : planned1 = 1#u8 := bne_eq_false_iff_eq.mp (Bool.eq_false_iff.mpr hnot)
          obtain ⟨_, _, ht⟩ := bind_ok_inv ht
          obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj ht)
          have hat_eq : at0 = at_ := Prepared.Row.inj hsel
          subst at0
          obtain ⟨_, hread⟩ := hRows.2.1 base.rows at_ r_in back hmut c2
          exact ⟨c2, by rw [hread at_]; simp, plan_row_flag_facts _ _ _ _ r0 c2 base.key b0 b2 eff1 planned1 hpr h1⟩
    · cases (Prod.mk.inj (ok_inj ht)).1
  unfold Tcp.offer at h
  simp only [TcpLayerTier1.offer_time_wait_read, bind_ok, TcpLayerTier1.offer_wake_active_read] at h
  obtain ⟨⟨o, back⟩, hmut, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
  cases o with
  | none => simp only at h; cases (Prod.mk.inj (ok_inj h)).1
  | some row =>
    simp only at h
    by_cases active : TcpLayerTier1.offerWakeActive row = true <;>
      simp only [active, ↓reduceIte] at h
    · obtain ⟨_, _, h⟩ := bind_ok_inv h
      split at h
      · unfold Tcp.offer_after_tick at h
        obtain ⟨⟨o0, _⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
        cases o0 with
        | none => simp only at h; cases (Prod.mk.inj (ok_inj h)).1
        | some _ =>
          simp only at h
          obtain ⟨⟨⟨_, _, _⟩, _⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
          obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
          obtain ⟨_, _, h⟩ := bind_ok_inv h
          obtain ⟨self1, _, h⟩ := bind_ok_inv h
          obtain ⟨⟨o1, back1⟩, hmut1, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
          cases o1 with
          | none => simp only at h; cases (Prod.mk.inj (ok_inj h)).1
          | some row2 => simp only at h; exact htail self1 row2 back1 hmut1 h
      · exact htail s row back hmut h
    · exact htail s row back hmut h

private theorem choose_rows_cold_loop_flag_facts {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerRowsSelf_RowsConnInst) :
    ∀ (fuel : Nat) (s s1 : Tcp M Bf Rn Rw Ow) (now : U64) (count at0 seen at_ len : Usize),
      count.val - seen.val ≤ fuel →
      Tcp.choose_rows_cold_loop mem s now count at0 seen = ok (some (at_, len), s1) →
      ∃ row : conn.Conn Bf Rn,
        mem.fictionet_corelayerRowsSelf_RowsConnInst.row s1.rows at_ = ok (some row) ∧
        PlanFlagFacts row s1.built.plan
  | 0, s, s1, now, count, at0, seen, _, _, hfuel, h => by
    rw [Tcp.choose_rows_cold_loop] at h
    have hge : ¬ (seen < count) := fun hlt => by have : seen.val < count.val := hlt; omega
    simp only [hge, ↓reduceIte] at h; cases (Prod.mk.inj (ok_inj h)).1
  | fuel + 1, s, s1, now, count, at0, seen, at_, len, hfuel, h => by
    rw [Tcp.choose_rows_cold_loop] at h
    by_cases hlt : seen < count
    · simp only [hlt, ↓reduceIte] at h
      obtain ⟨⟨o, self1⟩, hof, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
      cases o with
      | none =>
        obtain ⟨seen1, hseen1, h⟩ := bind_ok_inv h
        obtain ⟨_, _, h⟩ := bind_ok_inv h
        have hseen_v : seen1.val = seen.val + 1 := add_ok seen 1#usize seen1 hseen1
        have hlt_v : seen.val < count.val := hlt
        split at h <;> exact choose_rows_cold_loop_flag_facts hRows fuel self1 s1 now count _ seen1 at_ len (by omega) h
      | some l0 =>
        cases hp : self1.prepared with
        | Nothing => simp only [hp] at h; cases (Prod.mk.inj (ok_inj h)).1
        | Reset => simp only [hp] at h; cases (Prod.mk.inj (ok_inj h)).1
        | Row ridx =>
          simp only [hp] at h
          obtain ⟨hpair, rfl⟩ := Prod.mk.inj (ok_inj h)
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hpair)
          exact offer_flag_facts hRows s self1 at0 ridx now l0 hof hp
    · simp only [hlt, ↓reduceIte] at h; cases (Prod.mk.inj (ok_inj h)).1

private theorem choose_len_loop0_flag_facts {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerRowsSelf_RowsConnInst) :
    ∀ (fuel : Nat) (s s1 : Tcp M Bf Rn Rw Ow) (now : U64) (count at0 seen at_ len : Usize),
      count.val - seen.val ≤ fuel →
      Tcp.choose_len_loop0 mem s now count at0 seen = ok (some len, s1) →
      s1.prepared = Prepared.Row at_ →
      ∃ row : conn.Conn Bf Rn,
        mem.fictionet_corelayerRowsSelf_RowsConnInst.row s1.rows at_ = ok (some row) ∧
        PlanFlagFacts row s1.built.plan
  | 0, s, s1, now, count, at0, seen, _, _, hfuel, h, _ => by
    rw [Tcp.choose_len_loop0] at h
    have hge : ¬ (seen < count) := fun hlt => by have : seen.val < count.val := hlt; omega
    simp only [hge, ↓reduceIte] at h; cases (Prod.mk.inj (ok_inj h)).1
  | fuel + 1, s, s1, now, count, at0, seen, at_, len, hfuel, h, hsel => by
    rw [Tcp.choose_len_loop0] at h
    by_cases hlt : seen < count
    · simp only [hlt, ↓reduceIte] at h
      obtain ⟨⟨o, self1⟩, hof, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
      cases o with
      | none =>
        obtain ⟨seen1, hseen1, h⟩ := bind_ok_inv h
        obtain ⟨_, _, h⟩ := bind_ok_inv h
        have hseen_v : seen1.val = seen.val + 1 := add_ok seen 1#usize seen1 hseen1
        have hlt_v : seen.val < count.val := hlt
        split at h <;> exact choose_len_loop0_flag_facts hRows fuel self1 s1 now count _ seen1 at_ len (by omega) h hsel
      | some l0 =>
        obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj h)
        exact offer_flag_facts hRows s self1 at0 at_ now l0 hof hsel
    · simp only [hlt, ↓reduceIte] at h; cases (Prod.mk.inj (ok_inj h)).1

private theorem choose_len_loop1_flag_facts {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerRowsSelf_RowsConnInst) :
    ∀ (fuel : Nat) (s s1 : Tcp M Bf Rn Rw Ow) (now : U64) (count at0 seen at_ len : Usize),
      count.val - seen.val ≤ fuel →
      Tcp.choose_len_loop1 mem s now count at0 seen = ok (some len, s1) →
      s1.prepared = Prepared.Row at_ →
      ∃ row : conn.Conn Bf Rn,
        mem.fictionet_corelayerRowsSelf_RowsConnInst.row s1.rows at_ = ok (some row) ∧
        PlanFlagFacts row s1.built.plan
  | 0, s, s1, now, count, at0, seen, _, _, hfuel, h, _ => by
    rw [Tcp.choose_len_loop1] at h
    have hge : ¬ (seen < count) := fun hlt => by have : seen.val < count.val := hlt; omega
    simp only [hge, ↓reduceIte] at h; cases (Prod.mk.inj (ok_inj h)).1
  | fuel + 1, s, s1, now, count, at0, seen, at_, len, hfuel, h, hsel => by
    rw [Tcp.choose_len_loop1] at h
    by_cases hlt : seen < count
    · simp only [hlt, ↓reduceIte] at h
      obtain ⟨⟨o, self1⟩, hof, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
      cases o with
      | none =>
        obtain ⟨seen1, hseen1, h⟩ := bind_ok_inv h
        obtain ⟨_, _, h⟩ := bind_ok_inv h
        have hseen_v : seen1.val = seen.val + 1 := add_ok seen 1#usize seen1 hseen1
        have hlt_v : seen.val < count.val := hlt
        split at h <;> exact choose_len_loop1_flag_facts hRows fuel self1 s1 now count _ seen1 at_ len (by omega) h hsel
      | some l0 =>
        obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj h)
        exact offer_flag_facts hRows s self1 at0 at_ now l0 hof hsel
    · simp only [hlt, ↓reduceIte] at h; cases (Prod.mk.inj (ok_inj h)).1

/-- **Unconditional `PlanFlagFacts` for `Layer.prepare`**: whenever `prepare s now` selects
`s'.prepared = .Row at_` with slot row `row`, `PlanFlagFacts row s'.built.plan` holds. -/
theorem prepare_row_flag_facts {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    (laws : TcpStorageLaws mem) {s s' : Tcp M Bf Rn Rw Ow}
    (now : U64) (hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit))
    (at_ : Usize) (row : conn.Conn Bf Rn)
    (prep : (tcpTakes mem).LayerInst.prepare s now = ok (some hd, s'))
    (selected : s'.prepared = .Row at_)
    (hslot : SlotSome mem s' at_ row) :
    PlanFlagFacts row s'.built.plan := by
  have hprep := prep
  change Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare mem s now =
    ok (some hd, s') at hprep
  unfold Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare at hprep
  obtain ⟨⟨o, s1⟩, hcl, hprep⟩ := bind_ok_inv hprep; simp only [uncurry_apply_pair] at hprep
  cases o with
  | none => cases (Prod.mk.inj (ok_inj hprep)).1
  | some len =>
    cases hp1 : s1.prepared with
    | Nothing => simp only [hp1] at hprep; cases (Prod.mk.inj (ok_inj hprep)).1
    | Reset =>
      simp only [hp1] at hprep
      obtain ⟨_, _, hprep⟩ := bind_ok_inv hprep
      obtain ⟨_, _, hprep⟩ := bind_ok_inv hprep
      obtain ⟨_, _, hprep⟩ := bind_ok_inv hprep
      obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj hprep)
      rw [hp1] at selected; cases selected
    | Row ridx =>
      simp only [hp1] at hprep
      obtain ⟨o1, _, hprep⟩ := bind_ok_inv hprep
      cases o1 with
      | none => cases (Prod.mk.inj (ok_inj hprep)).1
      | some _ =>
        simp only [lift, bind_ok] at hprep
        obtain ⟨⟨b_out, _, _⟩, hbo, hprep⟩ := bind_ok_inv hprep; simp only [uncurry_apply_pair] at hprep
        obtain ⟨_, _, hprep⟩ := bind_ok_inv hprep
        obtain ⟨_, hs'_eq⟩ := Prod.mk.inj (ok_inj hprep)
        have hb_eq : b_out = s1.built := by
          split at hbo
          · obtain ⟨_, _, hbo⟩ := bind_ok_inv hbo; exact (Prod.mk.inj (ok_inj hbo)).1.symm
          · exact (Prod.mk.inj (ok_inj hbo)).1.symm
        have hs1_eq : s1 = s' := (by rw [← hs'_eq, hb_eq, ← hp1] : s' = s1).symm
        subst s1
        have hres : ∃ row0 : conn.Conn Bf Rn,
            mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows at_ = ok (some row0) ∧
            PlanFlagFacts row0 s'.built.plan := by
          unfold Tcp.choose_len at hcl
          split at hcl
          · obtain ⟨⟨eff, _⟩, _, hcl⟩ := bind_ok_inv hcl; simp only [uncurry_apply_pair] at hcl
            obtain ⟨self2, _, hcl⟩ := bind_ok_inv hcl
            split at hcl
            · simp only [lift, bind_ok] at hcl
              split at hcl
              · obtain ⟨⟨o3, self3⟩, hc3, hcl⟩ := bind_ok_inv hcl; simp only [uncurry_apply_pair] at hcl
                cases o3 with
                | none =>
                  obtain ⟨_, _, hcl⟩ := bind_ok_inv hcl
                  obtain ⟨_, _, hcl⟩ := bind_ok_inv hcl
                  split at hcl
                  · obtain ⟨_, _, hcl⟩ := bind_ok_inv hcl
                    obtain ⟨_, hs_r⟩ := Prod.mk.inj (ok_inj hcl); rw [← hs_r] at selected; cases selected
                  · obtain ⟨_, hs_r⟩ := Prod.mk.inj (ok_inj hcl); rw [← hs_r] at selected; cases selected
                | some p =>
                  obtain ⟨p_at, p_len⟩ := p
                  obtain ⟨_, hs_r⟩ := Prod.mk.inj (ok_inj hcl)
                  have hat_eq : p_at = at_ := by
                    have : s'.prepared = Prepared.Row p_at := by rw [← hs_r]
                    exact Prepared.Row.inj (this.symm.trans selected)
                  subst p_at
                  have hrows_eq : s'.rows = self3.rows := by rw [← hs_r]
                  have hbuilt_eq : s'.built = self3.built := by rw [← hs_r]
                  rw [hrows_eq, hbuilt_eq]
                  unfold Tcp.choose_rows_cold at hc3
                  obtain ⟨cnt, _, hc3⟩ := bind_ok_inv hc3
                  obtain ⟨at0, _, hc3⟩ := bind_ok_inv hc3
                  exact choose_rows_cold_loop_flag_facts laws.rows cnt.val self2 self3 eff cnt at0 0#usize at_ p_len (by simp) hc3
              · obtain ⟨_, _, hcl⟩ := bind_ok_inv hcl
                obtain ⟨_, _, hcl⟩ := bind_ok_inv hcl
                split at hcl
                · obtain ⟨_, _, hcl⟩ := bind_ok_inv hcl
                  obtain ⟨_, hs_r⟩ := Prod.mk.inj (ok_inj hcl); rw [← hs_r] at selected; cases selected
                · obtain ⟨_, hs_r⟩ := Prod.mk.inj (ok_inj hcl); rw [← hs_r] at selected; cases selected
            · obtain ⟨cnt, _, hcl⟩ := bind_ok_inv hcl
              obtain ⟨at0, _, hcl⟩ := bind_ok_inv hcl
              exact choose_len_loop0_flag_facts laws.rows cnt.val self2 s' now cnt at0 0#usize at_ len (by simp) hcl selected
          · obtain ⟨cnt, _, hcl⟩ := bind_ok_inv hcl
            obtain ⟨at0, _, hcl⟩ := bind_ok_inv hcl
            exact choose_len_loop1_flag_facts laws.rows cnt.val s s' now cnt at0 0#usize at_ len (by simp) hcl selected
        obtain ⟨row0, hrow0, hff⟩ := hres
        obtain ⟨_, _, _, hr_at⟩ := hslot
        have hrow_eq : row0 = row := Option.some.inj (ok_inj (hrow0.symm.trans hr_at))
        subst row0
        exact hff

/-- **Unconditional `no_rst_bit` for `Layer.prepare`**: whenever `prepare s now` selects
`s'.prepared = .Row at_`, the planned segment has `s'.built.plan.flags.val.testBit 2 = false`. -/
theorem prepare_row_no_rst_bit {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    (laws : TcpStorageLaws mem) {s s' : Tcp M Bf Rn Rw Ow}
    (now : U64) (hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit))
    (at_ : Usize) (row : conn.Conn Bf Rn)
    (prep : (tcpTakes mem).LayerInst.prepare s now = ok (some hd, s'))
    (selected : s'.prepared = .Row at_)
    (hslot : SlotSome mem s' at_ row) :
    s'.built.plan.flags.val.testBit 2 = false :=
  (prepare_row_flag_facts laws now hd at_ row prep selected hslot).no_rst

/-- The IP TOS byte `prepare` puts in `hd.requested` for a selected row is the native
`conn.Conn.tx_tos` of that row's planned segment (the cold path through `tx_ip_fields`; with
`COLD_TX` clear the row's TOS setting is zero and ECN is off, so `tx_tos` is zero too). -/
theorem prepare_row_tx_tos {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    (now : U64) (hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit))
    (at_ : Usize) (row : conn.Conn Bf Rn)
    (hRows : RowsInv mem laws config key s' cs l)
    (prep : (tcpTakes mem).LayerInst.prepare s now = ok (some hd, s'))
    (selected : s'.prepared = .Row at_)
    (hslot : SlotSome mem s' at_ row) :
    ∃ tos : U8,
      conn.Conn.tx_tos mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst
        row s'.built.plan.seq s'.built.plan.text s'.built.plan.flags = ok tos ∧
      hd.requested.tos = tos := by
  have hcms := (hRows.cold_mask_sound at_ row hslot).1
  have ⟨_, _, _, hslot_row⟩ := hslot
  have hprep := prep
  change Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare mem s now =
    ok (some hd, s') at hprep
  unfold Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare at hprep
  obtain ⟨⟨o, s1⟩, _, hprep⟩ := bind_ok_inv hprep; simp only [uncurry_apply_pair] at hprep
  cases o with
  | none => cases (Prod.mk.inj (ok_inj hprep)).1
  | some len =>
    cases hp1 : s1.prepared with
    | Nothing => simp only [hp1] at hprep; cases (Prod.mk.inj (ok_inj hprep)).1
    | Reset =>
      simp only [hp1] at hprep
      obtain ⟨_, _, hprep⟩ := bind_ok_inv hprep
      obtain ⟨_, _, hprep⟩ := bind_ok_inv hprep
      obtain ⟨_, _, hprep⟩ := bind_ok_inv hprep
      obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj hprep)
      rw [hp1] at selected; cases selected
    | Row ridx =>
      simp only [hp1] at hprep
      obtain ⟨o1, ho1, hprep⟩ := bind_ok_inv hprep
      cases o1 with
      | none => cases (Prod.mk.inj (ok_inj hprep)).1
      | some row1 =>
        simp only [lift, bind_ok] at hprep
        obtain ⟨⟨b_out, reqTos, reqHop⟩, hbo, hprep⟩ := bind_ok_inv hprep
        simp only [uncurry_apply_pair] at hprep
        obtain ⟨rq, hsend, hprep⟩ := bind_ok_inv hprep
        obtain ⟨hhd, hs'_eq⟩ := Prod.mk.inj (ok_inj hprep)
        obtain rfl := Option.some.inj hhd
        have hb_eq : b_out = s1.built := by
          split at hbo
          · obtain ⟨_, _, hbo⟩ := bind_ok_inv hbo; exact (Prod.mk.inj (ok_inj hbo)).1.symm
          · exact (Prod.mk.inj (ok_inj hbo)).1.symm
        have hs1_eq : s1 = s' := (by rw [← hs'_eq, hb_eq, ← hp1] : s' = s1).symm
        subst s1
        have hridx : ridx = at_ := Prepared.Row.inj (hp1.symm.trans selected)
        subst ridx
        have hrow1_eq : row1 = row := Option.some.inj (ok_inj (ho1.symm.trans hslot_row))
        subst row1
        have hrq : rq.tos = reqTos := by
          unfold send_of_with at hsend
          obtain ⟨⟨_, _⟩, _, hsend⟩ := bind_ok_inv hsend
          simp only [uncurry_apply_pair] at hsend
          obtain ⟨_, _, hsend⟩ := bind_ok_inv hsend
          obtain rfl := ok_inj hsend
          rfl
        have htos_hop : ∃ tos : U8, reqTos = tos ∧
            conn.Conn.tx_tos mem.coreconvertAsRefSelf_BufferSliceU8Inst
              mem.coreconvertAsMutSelf_BufferSliceU8Inst
              mem.coreconvertAsRefSelf_RunsSliceRunInst
              mem.coreconvertAsMutSelf_RunsSliceRunInst
              row s'.built.plan.seq s'.built.plan.text s'.built.plan.flags = ok tos := by
          by_cases hct : ((row.incarnation.cold_mask &&& conn.COLD_TX) != 0#u8) = true
          · simp only [hct, ↓reduceIte] at hbo
            obtain ⟨⟨_, _⟩, htxf, hbo⟩ := bind_ok_inv hbo
            obtain ⟨_, hp_eq⟩ := Prod.mk.inj (ok_inj hbo)
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp_eq
            unfold tx_ip_fields at htxf
            obtain ⟨i_tos, hitos, htxf⟩ := bind_ok_inv htxf
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj htxf)
            exact ⟨i_tos, rfl, hitos⟩
          · have hct_f : ((row.incarnation.cold_mask &&& conn.COLD_TX) != 0#u8) = false :=
              Bool.eq_false_iff.mpr hct
            simp only [hct_f, Bool.false_eq_true, ↓reduceIte] at hbo
            obtain ⟨_, hp_eq⟩ := Prod.mk.inj (ok_inj hbo)
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp_eq
            have hzero : (row.cold_mask.val &&& conn.COLD_TX.val) = 0 := by
              have heq0 : (row.incarnation.cold_mask &&& conn.COLD_TX) = 0#u8 :=
                bne_eq_false_iff_eq.mp hct_f
              simpa [UScalar.val_and] using congrArg UScalar.val heq0
            have hnct : coldTx row = false := by
              cases hc : coldTx row
              · rfl
              · exact absurd hzero (hcms hc)
            have htos0 : row.settings.tos = 0#u8 := by
              by_contra hne_t
              have : coldTx row = true := by
                unfold coldTx
                have hb : (row.tos != 0#u8) = true := bne_iff_ne.mpr hne_t
                simp [hb]
              rw [hnct] at this; cases this
            have hecn0 : row.incarnation.agreed.ecn = .Off := by
              cases he : row.incarnation.agreed.ecn with
              | Off => rfl
              | On =>
                exfalso
                have : coldTx row = true := by
                  unfold coldTx
                  change (_ || _ || _ || (match row.incarnation.agreed.ecn with | .On => true | .Off => false) ||
                    _ || _ || _ || _ || _ || _ || _ || _ || _ || _) = true
                  simp [he]
                rw [hnct] at this; cases this
            refine ⟨0#u8, rfl, ?_⟩
            unfold conn.Conn.tx_tos
            simp only [hecn0, bind_ok, Bool.false_eq_true, ↓reduceIte, htos0]
            rfl
        obtain ⟨tos, hrt, htx⟩ := htos_hop
        exact ⟨tos, htx, hrq.trans hrt⟩

/-- `htx_ect` for the emitted segment: the `Tx.ect` bit `rowEmitStepResidual_of_minimal` builds
from `hd.requested.tos` (ECT(0) or ECT(1)) is set only with ECN agreed. With ECN off
`tx_tos` keeps the Diffserv bits only (`tx_tos_ecn_rfc`), so the ECN field is Not-ECT. -/
theorem prepare_row_tx_ect {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    (now : U64) (hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit))
    (at_ : Usize) (row : conn.Conn Bf Rn)
    (hRows : RowsInv mem laws config key s' cs l)
    (prep : (tcpTakes mem).LayerInst.prepare s now = ok (some hd, s'))
    (selected : s'.prepared = .Row at_)
    (hslot : SlotSome mem s' at_ row) :
    ((hd.requested.tos.val % 4 == 2) || (hd.requested.tos.val % 4 == 1)) = true →
      row.agreed.ecn = .On := by
  intro hect
  obtain ⟨tos, htx, heq⟩ := prepare_row_tx_tos now hd at_ row hRows prep selected hslot
  rw [heq] at hect
  change row.incarnation.agreed.ecn = .On
  cases hecn : row.incarnation.agreed.ecn with
  | On => rfl
  | Off =>
    exfalso
    have htos := (TcpLayerSackEcn.tx_tos_ecn_rfc _ _ _ _ row _ _ _ tos htx).1 hecn
    have key : ∀ n : Nat, n.testBit 0 = false → n.testBit 1 = false → n % 4 = 0 := by
      intro n h0 h1
      have e0 : n.testBit 0 = (n % 2 == 1) := by
        simp [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]
      have e1 : n.testBit 1 = ((n / 2) % 2 == 1) := by
        simp [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]
      rw [e0, beq_eq_false_iff_ne] at h0
      rw [e1, beq_eq_false_iff_ne] at h1
      omega
    have hmod : tos.val % 4 = 0 := by
      rw [htos, UScalar.val_and]
      have h252 : (252#u8 : U8).val = 252 := rfl
      rw [h252]
      apply key
      · rw [Nat.testBit_and]; have : (252 : Nat).testBit 0 = false := rfl; rw [this, Bool.and_false]
      · rw [Nat.testBit_and]; have : (252 : Nat).testBit 1 = false := rfl; rw [this, Bool.and_false]
    rw [hmod] at hect
    simp at hect

/-- On any prepared row carrying text (`0 < built.plan.text.val`), `PreparedRowReady.plan_origin`
alone already discharges `no_rst_bit`. -/
theorem ready_text_no_rst_bit {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (b : output.Built) (len : Usize)
    (ready : PreparedRowReady bR bM eR eM c b len)
    (hpos : 0 < b.plan.text.val) :
    b.plan.flags.val.testBit 2 = false := by
  obtain ⟨src, _, hp⟩ := ready.plan_origin hpos
  exact plan_no_rst_bit bR bM eR eM src b.plan hp

/-- **Once our FIN is acknowledged no first hand-off can be armed.** A planned segment
(`PlanFlagFacts`, `PlanTextSpan`) on a row whose FIN went at `at' < SND.UNA`, with an empty
send buffer, SND.UNA ≤ SND.NXT and SND.UNA ≠ ISS, carries no text, SYN or FIN at SND.UNA:
text needs a queued octet past SND.UNA, a SYN starts at ISS, and a FIN goes at or after
SND.NXT or at its own place `at'`. So `canArmDeferredFirst` (`output.rs`
`arm_deferred_first`) is false there (FIN-WAIT-2). -/
theorem finAcked_cannot_arm {B E : Type} {row : conn.Conn B E} {plan : output.Plan}
    (flags : PlanFlagFacts row plan) (span : TcpLayerSegmentFin.PlanTextSpan row plan)
    {at' : U64} (sent : row.incarnation.send.fin = conn.Fin.Sent at')
    (acked : at'.val < row.incarnation.send.una.val)
    (empty : row.send_buffer.len = 0#usize)
    (unaNext : row.incarnation.send.una.val ≤ row.incarnation.send.next.val)
    (synAcked : row.incarnation.send.una ≠ row.incarnation.send.iss) :
    TcpLayerTopTimersChosen.canArmDeferredFirst row plan = false := by
  cases h : TcpLayerTopTimersChosen.canArmDeferredFirst row plan with
  | false => rfl
  | true =>
    exfalso
    simp only [TcpLayerTopTimersChosen.canArmDeferredFirst, Bool.and_eq_true,
      decide_eq_true_eq] at h
    have hseq : plan.seq = row.incarnation.send.una := h.1.1.2
    have hseqv : plan.seq.val = row.incarnation.send.una.val := congrArg UScalar.val hseq
    have hlen : row.send_buffer.len.val = 0 := by simp [empty]
    have hocc := h.2
    simp only [Bool.or_eq_true, bne_iff_ne] at hocc
    rcases hocc with htext | hmask
    · have hpos : 0 < plan.text.val :=
        Nat.pos_of_ne_zero (fun h0 => htext (UScalar.eq_of_val_eq (by simpa using h0)))
      obtain ⟨hsp1, hsp2, -⟩ := span hpos
      omega
    · cases hb1 : plan.flags.val.testBit 1 with
      | true =>
        exact synAcked (hseq.symm.trans (flags.syn_at_iss hb1).1)
      | false =>
        cases hb0 : plan.flags.val.testBit 0 with
        | true =>
          rcases flags.fin_sent_at_ge hb0 at' sent with hat | hat <;> omega
        | false =>
          apply hmask
          apply UScalar.eq_of_val_eq
          have hs : (arrive.SYN : U8).val = 2 := by simp [arrive.SYN]
          have hf : (arrive.FIN : U8).val = 1 := by simp [arrive.FIN]
          have hmask0 : plan.flags.val &&& 3 = 0 := by
            apply Nat.eq_of_testBit_eq; intro k
            rw [Nat.testBit_and, Nat.zero_testBit]
            cases k with
            | zero => simp [hb0]
            | succ k =>
              cases k with
              | zero => simp [hb1]
              | succ k =>
                have hlt : 3 < 2 ^ (k + 1 + 1) := by
                  have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ k + 1 + 1 by omega)
                  omega
                rw [Nat.testBit_lt_two_pow hlt]; simp
          rw [UScalar.val_and, UScalar.val_or, hs, hf, show (2 : Nat) ||| 1 = 3 from rfl, hmask0]
          simp

end PlanNoRst

/-! ## Section 2: Extended `output.Conn.sent` Post-State Specification (`SentPostSpec`) -/

section SentPostSpec

open Classical in
private noncomputable def sentCwrAfter {B E : Type} (row : conn.Conn B E) (plan : output.Plan) (prevMax : U64) : Bool :=
  if row.incarnation.ecn.cwr_owed = true ∧ row.incarnation.agreed.ecn = conn.Ecn.On ∧
    (plan.flags &&& arrive.SYN) = 0#u8 ∧ 0 < plan.text.val ∧
    prevMax.val < min (plan.seq.val + plan.text.val) seq.FAR.val ∧
    0 < row.incarnation.send.window.val
  then false
  else row.incarnation.ecn.cwr_owed


/-- Exact post-state properties of `output.Conn.sent` beyond `SentCorePreserved` and `SentCursor`. -/
structure SentPost {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    (lwB : PoolProofs.Lawful bR bM)
    (c c1 : conn.Conn B E) (b : output.Built) (now end1 : U64) : Prop where
  cold_mask_sound : ColdMaskSound c1
  congestion_eq : c1.incarnation.congestion = c.incarnation.congestion
  cc_eq : c1.incarnation.cc = c.incarnation.cc
  ts_offset_eq : c1.incarnation.send_cold.ts_offset = c.incarnation.send_cold.ts_offset
  path_mss_eq : c1.incarnation.send_cold.path_mss = c.incarnation.send_cold.path_mss
  r2_syn_ms_eq : c1.incarnation.retrans.r2_syn_ms = c.incarnation.retrans.r2_syn_ms
  ecn_cwr_eq : c1.incarnation.ecn.cwr_owed = sentCwrAfter c b.plan c.incarnation.send.max
  ecn_ece_eq : c1.incarnation.ecn.ece_owed = c.incarnation.ecn.ece_owed
  ecn_reduced_eq : c1.incarnation.ecn.reduced_until = c.incarnation.ecn.reduced_until
  ecn_hold_le : c1.incarnation.ecn.timer_hold = true → c.incarnation.ecn.timer_hold = true
  ecn_hold_kept : c1.incarnation.ecn.timer_hold = c.incarnation.ecn.timer_hold
  fin_eq :
    c1.incarnation.send.fin =
      if (((b.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) then
        conn.Fin.Sent (UScalar.mk (BitVec.ofNat 64 (b.plan.seq.val + b.plan.text.val)))
      else c.incarnation.send.fin
  state_eq :
    c1.incarnation.state =
      if (((b.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) then
        match c.incarnation.state with
        | .SynReceived | .Established => .FinWait1
        | .CloseWait => .LastAck
        | s => s
      else c.incarnation.state
  reopen_eq :
    c1.reopen =
      if (((b.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) then
        match c.incarnation.state with
        | .SynReceived => if c.reopen.from_tw then { c.reopen with saved := none, from_tw := false } else c.reopen
        | _ => c.reopen
      else c.reopen
  ack_set : (b.plan.flags &&& arrive.ACK) ≠ 0#u8 →
    c1.incarnation.ack_owed = false ∧
    c1.incarnation.last_ack_sent = c.incarnation.recv.next ∧
    c1.incarnation.timers.ack = seq.FAR ∧
    c1.incarnation.recv.unacknowledged = 0#u8 ∧
    c.incarnation.recv.edge.val ≤ c1.incarnation.recv.edge.val ∧
    c1.incarnation.recv.edge.val - c.incarnation.recv.next.val ≤
      ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val) ∧
    c1.incarnation.recv.edge.val - c.incarnation.recv.next.val ≤ 1073741824 ∧
    c1.incarnation.recv.edge.val - c.incarnation.recv.next.val ≤ 65535 * 2 ^ c.incarnation.agreed.receive_shift.val ∧
    c1.incarnation.recv.edge.val < seq.LIMIT.val - 1 ∧
    ((((b.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) = 0#u8) →
      c1.incarnation.recv.edge.val =
        max c.incarnation.recv.edge.val
          (c.incarnation.recv.next.val + b.window.val * 2 ^ c.incarnation.agreed.receive_shift.val))
  ack_clear : (b.plan.flags &&& arrive.ACK) = 0#u8 →
    c1.incarnation.ack_owed = c.incarnation.ack_owed ∧
    c1.incarnation.last_ack_sent = c.incarnation.last_ack_sent ∧
    c1.incarnation.timers.ack = c.incarnation.timers.ack ∧
    c1.incarnation.recv.unacknowledged = c.incarnation.recv.unacknowledged ∧
    c1.incarnation.recv.edge = c.incarnation.recv.edge
  persist_eq :
    let u1 := c1.send_buffer.len.val - (c1.incarnation.send.next.val - c1.incarnation.send.una.val)
    (u1 = 0 ∨ c1.incarnation.send.next ≠ c1.incarnation.send.una → c1.incarnation.timers.persist = seq.FAR) ∧
    (0 < u1 ∧ c1.incarnation.send.next = c1.incarnation.send.una →
      (c1.incarnation.timers.persist = c.incarnation.timers.persist ∧ c.incarnation.timers.persist ≠ seq.FAR ∧
        b.plan.text = 0#u64) ∨
      c1.incarnation.timers.persist.val = min (now.val + TcpLayerTopTimersEmitRow.persistDelay c1) seq.FAR.val)
  idle_off : c.incarnation.idle = conn.Idle.Off →
    c1.incarnation.keep_alive_at = c.incarnation.keep_alive_at ∧
    c1.incarnation.user_timeout_at = c.incarnation.user_timeout_at ∧
    c1.incarnation.timers.idle = c.incarnation.timers.idle ∧
    c1.incarnation.keep_alive_owed = c.incarnation.keep_alive_owed ∧
    c1.incarnation.probes_unanswered = c.incarnation.probes_unanswered ∧
    c1.incarnation.keep_alive_from = c.incarnation.keep_alive_from ∧
    c1.incarnation.outstanding_since = c.incarnation.outstanding_since
  idle_on : c.incarnation.idle = conn.Idle.On →
    c1.incarnation.keep_alive_at.val = keepAliveDeadline c1 ∧
    c1.incarnation.user_timeout_at.val = userTimeoutDeadline c1 ∧
    c1.incarnation.timers.idle.val = min c1.incarnation.keep_alive_at.val c1.incarnation.user_timeout_at.val ∧
    (c1.incarnation.keep_alive_from = c.incarnation.keep_alive_from ∨ c1.incarnation.keep_alive_from = now) ∧
    (c1.incarnation.outstanding_since = c.incarnation.outstanding_since ∨ c1.incarnation.outstanding_since = now) ∧
    (c.settings.keep_alive_ms = seq.FAR → c1.incarnation.keep_alive_owed = conn.KeepAlive.No)
  probes_unanswered_eq : c1.incarnation.probes_unanswered =
    match c.incarnation.idle with
    | .On =>
      if b.plan.seq.val < c.incarnation.send.next.val ∧ b.plan.text = 0#u64 ∧
          (b.plan.flags &&& arrive.FIN) = 0#u8 then
        core.num.U8.saturating_add c.incarnation.probes_unanswered 1#u8
      else c.incarnation.probes_unanswered
    | .Off => c.incarnation.probes_unanswered
  keep_alive_from_eq : c1.incarnation.keep_alive_from =
    match c.incarnation.idle with
    | .On =>
      if b.plan.seq.val < c.incarnation.send.next.val ∧ b.plan.text = 0#u64 ∧
          (b.plan.flags &&& arrive.FIN) = 0#u8 then now
      else c.incarnation.keep_alive_from
    | .Off => c.incarnation.keep_alive_from
  first_handoff_cleared_or_kept :
    c1.incarnation.retrans.first_handoff = .None ∨
      c1.incarnation.retrans.first_handoff = c.incarnation.retrans.first_handoff
  una_since_le : c.incarnation.retrans.una_since.val ≤ now.val → c1.incarnation.retrans.una_since.val ≤ now.val
  probe_since_ok : (c.incarnation.retrans.probe_since = seq.FAR ∨ c.incarnation.retrans.probe_since.val ≤ now.val) →
    (c1.incarnation.retrans.probe_since = seq.FAR ∨ c1.incarnation.retrans.probe_since.val ≤ now.val)
  probe_answered_le : c1.incarnation.probe_answered = conn.Answered.Yes → c.incarnation.probe_answered = conn.Answered.Yes
  keep_alive_owed_no : c.incarnation.keep_alive_owed = conn.KeepAlive.No → c1.incarnation.keep_alive_owed = conn.KeepAlive.No
  wake_eq :
    (c.incarnation.timers.wake.val =
      min c.incarnation.timers.retransmit.val
        (min c.incarnation.timers.ack.val
          (min c.incarnation.timers.time_wait.val
            (min c.incarnation.timers.persist.val c.incarnation.timers.idle.val)))) →
    c1.incarnation.timers.wake.val =
      min c1.incarnation.timers.retransmit.val
        (min c1.incarnation.timers.ack.val
          (min c1.incarnation.timers.time_wait.val
            (min c1.incarnation.timers.persist.val c1.incarnation.timers.idle.val)))
  owes_kept :
    (c1.incarnation.ack_owed = true ∨
     c1.incarnation.send.fin ≠ conn.Fin.None ∨
     c1.incarnation.resend ≠ conn.Resend.No ∨
     c1.incarnation.keep_alive_owed = conn.KeepAlive.Owed ∨
     c1.reset ≠ conn.Reset.None ∨
     c1.incarnation.send.next = c1.incarnation.send.iss ∨
     (0 < c1.send_buffer.len.val - (c1.incarnation.send.next.val - c1.incarnation.send.una.val) ∧
       c1.incarnation.send.next = c1.incarnation.send.una)) →
    c1.owes = c.owes
  retransmit_kept_empty : end1 = b.plan.seq →
    c1.incarnation.timers.retransmit = c.incarnation.timers.retransmit

private theorem min5_perm (a b c d e : Nat) :
    min a (min b (min c (min d e))) = min a (min d (min c (min b e))) := by
  omega

/-- Bounds on `conn.Conn.window_offered`: the returned window never exceeds the buffer room
(given `edge - next ≤ room`) and its shifted 16-bit field stays strictly below `LIMIT - 1`. -/
private theorem window_offered_bounds {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (lw : PoolProofs.Lawful bR bM)
    (c : conn.Conn B E)
    (hbuf_le : c.recv_buffer.len.val ≤ (lw.view c.recv_buffer.storage).length)
    (hsh : c.incarnation.agreed.receive_shift.val ≤ 14)
    (hedge_1g : c.incarnation.recv.edge.val - c.incarnation.recv.next.val ≤ 1073741824)
    (hedge_room : c.incarnation.recv.edge.val - c.incarnation.recv.next.val ≤
      (lw.view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (hnxt_le : c.incarnation.recv.next.val ≤ c.incarnation.recv.edge.val)
    (hedge_lt : c.incarnation.recv.edge.val < seq.LIMIT.val - 1) :
    ∃ w : U64,
      conn.Conn.window_offered bR bM eR eM c = ok w ∧
      w.val ≤ (lw.view c.recv_buffer.storage).length - c.recv_buffer.len.val ∧
      c.incarnation.recv.next.val +
        min (w.val >>> c.incarnation.agreed.receive_shift.val) 65535 *
          2 ^ c.incarnation.agreed.receive_shift.val < seq.LIMIT.val - 1 := by
  have hsh_lt : c.incarnation.agreed.receive_shift.val < UScalarTy.U64.numBits := by
    simp [UScalarTy.numBits]; omega
  have hpow : 2 ^ c.incarnation.agreed.receive_shift.val ≤ 2 ^ 14 :=
    Nat.pow_le_pow_right (by decide) hsh
  have hsh_le_self : ∀ n : Nat,
      min (n >>> c.incarnation.agreed.receive_shift.val) 65535 *
        2 ^ c.incarnation.agreed.receive_shift.val ≤ n := by
    intro n
    calc min (n >>> c.incarnation.agreed.receive_shift.val) 65535 *
          2 ^ c.incarnation.agreed.receive_shift.val
        ≤ (n >>> c.incarnation.agreed.receive_shift.val) *
            2 ^ c.incarnation.agreed.receive_shift.val :=
          Nat.mul_le_mul_right _ (Nat.min_le_left _ _)
      _ = (n / 2 ^ c.incarnation.agreed.receive_shift.val) *
            2 ^ c.incarnation.agreed.receive_shift.val := by rw [Nat.shiftRight_eq_div_pow]
      _ ≤ n := Nat.div_mul_le_self n _
  have hkept_val : (core.num.U64.saturating_sub c.incarnation.recv.edge c.incarnation.recv.next).val =
      c.incarnation.recv.edge.val - c.incarnation.recv.next.val :=
    TcpLayerScoreboard.sat_val c.incarnation.recv.edge c.incarnation.recv.next
  have hkept_ok : c.incarnation.recv.next.val +
      min ((core.num.U64.saturating_sub c.incarnation.recv.edge c.incarnation.recv.next).val >>>
        c.incarnation.agreed.receive_shift.val) 65535 *
        2 ^ c.incarnation.agreed.receive_shift.val < seq.LIMIT.val - 1 := by
    have h1 := hsh_le_self (core.num.U64.saturating_sub c.incarnation.recv.edge c.incarnation.recv.next).val
    rw [hkept_val] at h1 ⊢
    omega
  unfold conn.Conn.window_offered conn.Conn.receive_window seq.sub0 conn.Conn.room ring.Ring.room
  simp only [lift, bind_ok, lw.as_ref]
  obtain ⟨rm, hrm, hrmv⟩ := ok_of_spec
    (UScalar.sub_spec (x := Slice.len (lw.view c.recv_buffer.storage)) (y := c.recv_buffer.len)
      (by simpa [Slice.len_val] using hbuf_le))
  rw [hrm, bind_ok]
  simp only [lift, bind_ok]
  have hrm_le : (UScalar.cast .U64 rm).val ≤
      (lw.view c.recv_buffer.storage).length - c.recv_buffer.len.val := by
    rw [← Slice.len_val, ← hrmv.1, UScalar.cast_val_eq]
    exact Nat.mod_le _ _
  by_cases heq : UScalar.cast .U64 rm = core.num.U64.saturating_sub c.incarnation.recv.edge c.incarnation.recv.next
  · simp only [heq, ↓reduceIte]
    exact ⟨_, rfl, by rw [hkept_val]; exact hedge_room, hkept_ok⟩
  · simp only [heq, ↓reduceIte]
    unfold conn.Conn.update_step ring.Ring.capacity
    simp only [lw.as_ref, bind_ok]
    obtain ⟨half, hhalf, _, hhalf_hi⟩ := ok_of_spec
      (core.num.Usize.div_ceil.spec_bounds (Slice.len (lw.view c.recv_buffer.storage)) 2#usize (by decide))
    rw [hhalf, bind_ok]
    simp only [lift, bind_ok]
    obtain ⟨step, hstep, hstepv⟩ := TcpLayerTopTimersTickRow.seq_min64_spec
      (UScalar.cast .U64 half) c.incarnation.agreed.send_mss
    rw [hstep, bind_ok]
    have hhalf_le : (UScalar.cast .U64 half).val ≤ 9223372036854775808 := by
      rw [UScalar.cast_val_eq]
      have hlen_lt : (Slice.len (lw.view c.recv_buffer.storage)).val < 2 ^ 64 := by
        have hb := (Slice.len (lw.view c.recv_buffer.storage)).hBounds
        rcases System.Platform.numBits_eq with e | e
        · change (Slice.len (lw.view c.recv_buffer.storage)).val < 2 ^ System.Platform.numBits at hb
          rw [e] at hb; omega
        · change (Slice.len (lw.view c.recv_buffer.storage)).val < 2 ^ System.Platform.numBits at hb
          rw [e] at hb; omega
      have h2 : (2#usize : Usize).val = 2 := by scalar_tac
      rw [h2] at hhalf_hi
      have hmod_le : half.val % 2 ^ UScalarTy.U64.numBits ≤ half.val := Nat.mod_le _ _
      omega
    obtain ⟨sum, hsum, _⟩ := ok_of_spec
      (UScalar.add_spec (x := core.num.U64.saturating_sub c.incarnation.recv.edge c.incarnation.recv.next)
        (y := step) (by
          have hst_le : step.val ≤ (UScalar.cast .U64 half).val := by omega
          have hu64 : UScalar.max .U64 = 18446744073709551615 := by
            simp only [UScalar.max, UScalarTy.numBits]; decide
          rw [hkept_val, hu64]
          omega))
    rw [hsum, bind_ok]
    by_cases hge : UScalar.cast .U64 rm >= sum
    · simp only [hge, ↓reduceIte]
      obtain ⟨i2, hi2, hi2v, -⟩ := ok_of_spec
        (UScalar.ShiftLeft_IScalar_spec 1#u64 31#i32 (UScalar.size .U64) (by decide) (by decide) rfl)
      have hi2_eq : i2.val = 2147483648 := by
        rw [hi2v, Nat.shiftLeft_eq]
        have h1 : (1#u64 : U64).val = 1 := rfl
        have h31 : (31#i32 : I32).toNat = 31 := by decide
        have hsz : UScalar.size .U64 = 2 ^ 64 := by scalar_tac
        rw [h1, h31, hsz]
        norm_num
      have hi2_le : i2.val ≤ seq.LIMIT.val := by
        have hlim : seq.LIMIT.val = 4611686018427387904 := by simp [seq.LIMIT]
        omega
      obtain ⟨i3, hi3, hi3v⟩ := ok_of_spec (UScalar.sub_spec (x := seq.LIMIT) (y := i2) hi2_le)
      rw [hi2, bind_ok, hi3, bind_ok]
      by_cases hnl : c.incarnation.recv.next >= i3
      · simp only [hnl, ↓reduceIte]
        unfold conn.Conn.window_offered_near_limit
        obtain ⟨j0, hj0, hj0v, -⟩ := ok_of_spec
          (UScalar.ShiftLeft_spec 65535#u64 c.incarnation.agreed.receive_shift (UScalar.size .U64) hsh_lt rfl)
        obtain ⟨j1, hj1, hj1v⟩ := TcpLayerTopTimersTickRow.seq_min64_spec (UScalar.cast .U64 rm) j0
        have hlim1 : (1#u64 : U64).val ≤ seq.LIMIT.val := by simp [seq.LIMIT]
        obtain ⟨j3, hj3, hj3v⟩ := ok_of_spec (UScalar.sub_spec (x := seq.LIMIT) (y := 1#u64) hlim1)
        rw [hj0, bind_ok, hj1, bind_ok, lift, bind_ok, hj3, bind_ok]
        have hj1_le_rm : j1.val ≤ (lw.view c.recv_buffer.storage).length - c.recv_buffer.len.val := by omega
        split
        · rename_i hlt_lim
          have hlt_v : (core.num.U64.saturating_add c.incarnation.recv.next j1).val < j3.val := hlt_lim
          rw [TcpLayerTopTimersTickRow.u64_sat_add_val] at hlt_v
          have hfar : seq.FAR.val = 18446744073709551615 := TcpLayerTopTimersTickRow.seq_FAR_nat
          have hlim : seq.LIMIT.val = 4611686018427387904 := by simp [seq.LIMIT]
          have hj3_eq : j3.val = seq.LIMIT.val - 1 := by
            have : (1#u64 : U64).val = 1 := rfl; omega
          have hadd_lt : c.incarnation.recv.next.val + j1.val < seq.LIMIT.val - 1 := by omega
          have hj0_eq : j0.val = 65535 * 2 ^ c.incarnation.agreed.receive_shift.val := by
            rw [hj0v, Nat.shiftLeft_eq]
            have h65 : (65535#u64 : U64).val = 65535 := rfl
            have hlt64 : 65535 * 2 ^ c.incarnation.agreed.receive_shift.val < UScalar.size .U64 := by
              have h1 : 65535 * 2 ^ c.incarnation.agreed.receive_shift.val ≤ 65535 * 2 ^ 14 :=
                Nat.mul_le_mul_left _ hpow
              have h2 : UScalar.size .U64 = 2 ^ 64 := by scalar_tac
              omega
            rw [h65]; exact Nat.mod_eq_of_lt hlt64
          have hsh_le_j1 : min ((UScalar.cast .U64 rm).val >>> c.incarnation.agreed.receive_shift.val) 65535 *
              2 ^ c.incarnation.agreed.receive_shift.val ≤ j1.val := by
            rw [hj1v, hj0_eq]
            exact Nat.le_min.mpr ⟨hsh_le_self (UScalar.cast .U64 rm).val,
              Nat.mul_le_mul_right _ (Nat.min_le_right _ _)⟩
          exact ⟨UScalar.cast .U64 rm, rfl, hrm_le, by omega⟩
        · exact ⟨_, rfl, by rw [hkept_val]; exact hedge_room, hkept_ok⟩
      · simp only [hnl, ↓reduceIte]
        have hlt_i3 : c.incarnation.recv.next.val < i3.val := by
          have : ¬ (i3.val ≤ c.incarnation.recv.next.val) := by
            simpa [TcpLayerTopTimersTickRow.uscalar_ge_iff] using hnl
          omega
        have hmul_1g : min ((UScalar.cast .U64 rm).val >>> c.incarnation.agreed.receive_shift.val) 65535 *
            2 ^ c.incarnation.agreed.receive_shift.val ≤ 65535 * 2 ^ 14 := by
          calc min ((UScalar.cast .U64 rm).val >>> c.incarnation.agreed.receive_shift.val) 65535 *
                2 ^ c.incarnation.agreed.receive_shift.val
              ≤ 65535 * 2 ^ c.incarnation.agreed.receive_shift.val :=
                Nat.mul_le_mul_right _ (Nat.min_le_right _ _)
            _ ≤ 65535 * 2 ^ 14 := Nat.mul_le_mul_left _ hpow
        exact ⟨UScalar.cast .U64 rm, rfl, hrm_le, by omega⟩
    · simp only [hge, ↓reduceIte]
      exact ⟨_, rfl, by rw [hkept_val]; exact hedge_room, hkept_ok⟩

/-- Full bounds on `arrive.Conn.offer_window` including `edge' - next ≤ room` and `edge' < LIMIT - 1`. -/
private theorem offer_window_full_bounds {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (lw : PoolProofs.Lawful bR bM)
    (c : conn.Conn B E)
    (hbuf_le : c.recv_buffer.len.val ≤ (lw.view c.recv_buffer.storage).length)
    (hsh : c.incarnation.agreed.receive_shift.val ≤ 14)
    (hedge_room : c.incarnation.recv.edge.val - c.incarnation.recv.next.val ≤
      (lw.view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (hedge_1g : c.incarnation.recv.edge.val - c.incarnation.recv.next.val ≤ 1073741824)
    (hedge_sh : c.incarnation.recv.edge.val - c.incarnation.recv.next.val ≤
      65535 * 2 ^ c.incarnation.agreed.receive_shift.val)
    (hnxt_le : c.incarnation.recv.next.val ≤ c.incarnation.recv.edge.val)
    (hedge_lt : c.incarnation.recv.edge.val < seq.LIMIT.val - 1) :
    ∃ edge' : U64,
      arrive.Conn.offer_window bR bM eR eM c =
        ok { c with incarnation.recv := { c.incarnation.recv with edge := edge' } } ∧
      c.incarnation.recv.edge.val ≤ edge'.val ∧
      edge'.val - c.incarnation.recv.next.val ≤
        (lw.view c.recv_buffer.storage).length - c.recv_buffer.len.val ∧
      edge'.val - c.incarnation.recv.next.val ≤ 1073741824 ∧
      edge'.val - c.incarnation.recv.next.val ≤ 65535 * 2 ^ c.incarnation.agreed.receive_shift.val ∧
      edge'.val < seq.LIMIT.val - 1 := by
  unfold arrive.Conn.offer_window
  obtain ⟨w, hw, hw_room, hw_lim⟩ :=
    window_offered_bounds bR bM eR eM lw c hbuf_le hsh hedge_1g hedge_room hnxt_le hedge_lt
  rw [hw, bind_ok]
  have hsh_lt : c.incarnation.agreed.receive_shift.val < UScalarTy.U64.numBits := by
    simp [UScalarTy.numBits]; omega
  obtain ⟨wsh, hwsh, hwshv, -⟩ := ok_of_spec
    (UScalar.ShiftRight_spec w c.incarnation.agreed.receive_shift hsh_lt)
  rw [hwsh, bind_ok]
  obtain ⟨fld, hfld, hfldv⟩ := TcpLayerTopTimersTickRow.seq_min64_spec wsh 65535#u64
  rw [hfld, bind_ok]
  obtain ⟨fsh, hfsh, hfshv, -⟩ := ok_of_spec
    (UScalar.ShiftLeft_spec fld c.incarnation.agreed.receive_shift (UScalar.size .U64) hsh_lt rfl)
  rw [hfsh, bind_ok]
  have hpow : 2 ^ c.incarnation.agreed.receive_shift.val ≤ 2 ^ 14 :=
    Nat.pow_le_pow_right (by decide) hsh
  have hf_eq : fld.val = min (w.val >>> c.incarnation.agreed.receive_shift.val) 65535 := by
    have h65 : (65535#u64 : U64).val = 65535 := rfl
    rw [hfldv, hwshv, h65]
  have hfsh_eq : fsh.val = fld.val * 2 ^ c.incarnation.agreed.receive_shift.val := by
    rw [hfshv, Nat.shiftLeft_eq]
    have hf1 : fld.val ≤ 65535 := by rw [hf_eq]; exact Nat.min_le_right _ _
    have hlt64 : fld.val * 2 ^ c.incarnation.agreed.receive_shift.val < UScalar.size .U64 := by
      have h1 : fld.val * 2 ^ c.incarnation.agreed.receive_shift.val ≤ 65535 * 2 ^ 14 :=
        Nat.mul_le_mul hf1 hpow
      have h2 : UScalar.size .U64 = 2 ^ 64 := by scalar_tac
      omega
    exact Nat.mod_eq_of_lt hlt64
  have hfsh_le_w : fsh.val ≤ w.val := by
    rw [hfsh_eq, hf_eq]
    calc min (w.val >>> c.incarnation.agreed.receive_shift.val) 65535 *
          2 ^ c.incarnation.agreed.receive_shift.val
        ≤ (w.val >>> c.incarnation.agreed.receive_shift.val) *
            2 ^ c.incarnation.agreed.receive_shift.val :=
          Nat.mul_le_mul_right _ (Nat.min_le_left _ _)
      _ = (w.val / 2 ^ c.incarnation.agreed.receive_shift.val) *
            2 ^ c.incarnation.agreed.receive_shift.val := by rw [Nat.shiftRight_eq_div_pow]
      _ ≤ w.val := Nat.div_mul_le_self _ _
  have hfsh_le_sh : fsh.val ≤ 65535 * 2 ^ c.incarnation.agreed.receive_shift.val := by
    rw [hfsh_eq, hf_eq]; exact Nat.mul_le_mul_right _ (Nat.min_le_right _ _)
  have hfsh_le_1g : fsh.val ≤ 1073741824 := by
    have h1 : 65535 * 2 ^ c.incarnation.agreed.receive_shift.val ≤ 65535 * 2 ^ 14 :=
      Nat.mul_le_mul_left _ hpow
    omega
  have hlim_u64 : seq.LIMIT.val - 1 ≤ UScalar.max .U64 := by
    have h1 : seq.LIMIT.val = 4611686018427387904 := by simp [seq.LIMIT]
    have h2 : UScalar.max .U64 = 18446744073709551615 := by rw [UScalar.max_def]; decide
    omega
  obtain ⟨ed, hed, hedv⟩ := ok_of_spec
    (UScalar.add_spec (x := c.incarnation.recv.next) (y := fsh) (by rw [hfsh_eq, hf_eq] at *; omega))
  rw [hed, bind_ok]
  unfold seq.max64
  by_cases hlt : c.incarnation.recv.edge < ed
  · simp only [hlt, ↓reduceIte, bind_ok]
    refine ⟨ed, rfl, by scalar_tac, by omega, by omega, by omega, ?_⟩
    rw [hedv, hfsh_eq, hf_eq]; exact hw_lim
  · simp only [hlt, ↓reduceIte, bind_ok]
    exact ⟨c.incarnation.recv.edge, rfl, le_rfl, hedge_room, hedge_1g, hedge_sh, hedge_lt⟩

/-- For any non-SYN built segment, `b.window * 2^shift` obeys all receive-window invariants. -/
private theorem build_nonSyn_window_bounds {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful bR bM)
    (c : conn.Conn B E) (pl : output.Plan) (b : output.Built)
    (hnosyn : (pl.flags &&& arrive.SYN) = 0#u8)
    (hwf_rb : RingWf lwB c.recv_buffer)
    (hrx_sh : c.incarnation.agreed.receive_shift.val ≤ 14)
    (hedge_1g : c.incarnation.recv.edge.val - c.incarnation.recv.next.val ≤ 1073741824)
    (hedge_room : c.incarnation.recv.edge.val - c.incarnation.recv.next.val ≤
      (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (hnxt_le : c.incarnation.recv.next.val ≤ c.incarnation.recv.edge.val)
    (hedge_lt : c.incarnation.recv.edge.val < seq.LIMIT.val - 1)
    (hb : output.Conn.build bR bM eR eM c pl = ok (some b)) :
    b.window.val * 2 ^ c.incarnation.agreed.receive_shift.val ≤
      (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val ∧
    b.window.val * 2 ^ c.incarnation.agreed.receive_shift.val ≤ 1073741824 ∧
    b.window.val * 2 ^ c.incarnation.agreed.receive_shift.val ≤
      65535 * 2 ^ c.incarnation.agreed.receive_shift.val ∧
    c.incarnation.recv.next.val + b.window.val * 2 ^ c.incarnation.agreed.receive_shift.val < seq.LIMIT.val - 1 := by
  have hwf_eq : output.Conn.window_field bR bM eR eM c pl.flags = ok b.window := by
    unfold output.Conn.build at hb
    obtain ⟨w, hw, hb⟩ := bind_ok_inv hb
    simp only [lift, bind_ok] at hb
    obtain ⟨nf, _, hb⟩ := bind_ok_inv hb
    cases nf with
    | true =>
      simp only [↓reduceIte] at hb
      obtain ⟨o_hl, _, hb⟩ := bind_ok_inv hb
      cases o_hl with
      | none => cases ok_inj hb
      | some _ => obtain rfl := Option.some.inj (ok_inj hb); exact hw
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hb
      obtain ⟨⟨_, _⟩, _, hb⟩ := bind_ok_inv hb; simp only [uncurry_apply_pair] at hb
      obtain ⟨_, _, hb⟩ := bind_ok_inv hb
      obtain ⟨_, _, hb⟩ := bind_ok_inv hb
      split at hb
      · obtain rfl := Option.some.inj (ok_inj hb); exact hw
      · obtain ⟨o_hl, _, hb⟩ := bind_ok_inv hb
        cases o_hl with
        | none => cases ok_inj hb
        | some _ => obtain rfl := Option.some.inj (ok_inj hb); exact hw
  unfold output.Conn.window_field at hwf_eq
  simp only [lift, bind_ok, hnosyn, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hwf_eq
  obtain ⟨w, hw, hw_room, hw_lim⟩ :=
    window_offered_bounds bR bM eR eM lwB c hwf_rb.2.1 hrx_sh hedge_1g hedge_room hnxt_le hedge_lt
  rw [hw, bind_ok] at hwf_eq
  have hsh_lt : c.incarnation.agreed.receive_shift.val < UScalarTy.U64.numBits := by
    simp [UScalarTy.numBits]; omega
  obtain ⟨wsh, hwsh, hwshv, -⟩ := ok_of_spec
    (UScalar.ShiftRight_spec w c.incarnation.agreed.receive_shift hsh_lt)
  rw [hwsh, bind_ok] at hwf_eq
  obtain ⟨fld, hfld, hfldv⟩ := TcpLayerTopTimersTickRow.seq_min64_spec wsh 65535#u64
  rw [hfld, bind_ok] at hwf_eq
  have hbw_eq : b.window = UScalar.cast .U16 fld := (ok_inj hwf_eq).symm
  rw [hbw_eq]
  have h65 : (65535#u64 : U64).val = 65535 := rfl
  have hf_eq : (UScalar.cast .U16 fld).val = min (w.val >>> c.incarnation.agreed.receive_shift.val) 65535 := by
    rw [UScalar.cast_val_eq, hfldv, hwshv, h65]
    have hlt16 : min (w.val >>> c.incarnation.agreed.receive_shift.val) 65535 < 2 ^ UScalarTy.U16.numBits := by
      have : min (w.val >>> c.incarnation.agreed.receive_shift.val) 65535 ≤ 65535 := Nat.min_le_right _ _
      simp [UScalarTy.numBits]
    exact Nat.mod_eq_of_lt hlt16
  have hpow : 2 ^ c.incarnation.agreed.receive_shift.val ≤ 2 ^ 14 :=
    Nat.pow_le_pow_right (by decide) hrx_sh
  have hle_w : (UScalar.cast .U16 fld).val * 2 ^ c.incarnation.agreed.receive_shift.val ≤ w.val := by
    rw [hf_eq]
    calc min (w.val >>> c.incarnation.agreed.receive_shift.val) 65535 *
          2 ^ c.incarnation.agreed.receive_shift.val
        ≤ (w.val >>> c.incarnation.agreed.receive_shift.val) *
            2 ^ c.incarnation.agreed.receive_shift.val :=
          Nat.mul_le_mul_right _ (Nat.min_le_left _ _)
      _ = (w.val / 2 ^ c.incarnation.agreed.receive_shift.val) *
            2 ^ c.incarnation.agreed.receive_shift.val := by rw [Nat.shiftRight_eq_div_pow]
      _ ≤ w.val := Nat.div_mul_le_self _ _
  have hle_sh : (UScalar.cast .U16 fld).val * 2 ^ c.incarnation.agreed.receive_shift.val ≤
      65535 * 2 ^ c.incarnation.agreed.receive_shift.val := by
    rw [hf_eq]; exact Nat.mul_le_mul_right _ (Nat.min_le_right _ _)
  have hle_1g : (UScalar.cast .U16 fld).val * 2 ^ c.incarnation.agreed.receive_shift.val ≤ 1073741824 := by
    have h1 : 65535 * 2 ^ c.incarnation.agreed.receive_shift.val ≤ 65535 * 2 ^ 14 :=
      Nat.mul_le_mul_left _ hpow
    omega
  exact ⟨le_trans hle_w hw_room, hle_1g, hle_sh, by rw [hf_eq]; exact hw_lim⟩

private theorem syn_fin_syn_eq (flags : U8) :
    (((flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) = 0#u8) ↔
    ((flags &&& arrive.SYN) = 0#u8) := by
  have heq : ((flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) = (flags &&& arrive.SYN) := by
    apply UScalar.eq_of_val_eq
    have hs : arrive.SYN.val = 2 := by unfold arrive.SYN; decide
    have hf : arrive.FIN.val = 1 := by unfold arrive.FIN; decide
    simp only [UScalar.val_and, UScalar.val_or, hs, hf]
    apply Nat.eq_of_testBit_eq
    intro k
    simp only [Nat.testBit_and, Nat.testBit_or]
    cases flags.val.testBit k <;> cases (2 : Nat).testBit k <;> cases (1 : Nat).testBit k <;> rfl
  rw [heq]

private theorem syn_fin_fin_eq (flags : U8) :
    (((flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) = 0#u8) ↔
    ((flags &&& arrive.FIN) = 0#u8) := by
  have heq : ((flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) = (flags &&& arrive.FIN) := by
    apply UScalar.eq_of_val_eq
    have hs : arrive.SYN.val = 2 := by unfold arrive.SYN; decide
    have hf : arrive.FIN.val = 1 := by unfold arrive.FIN; decide
    simp only [UScalar.val_and, UScalar.val_or, hs, hf]
    apply Nat.eq_of_testBit_eq
    intro k
    simp only [Nat.testBit_and, Nat.testBit_or]
    cases flags.val.testBit k <;> cases (2 : Nat).testBit k <;> cases (1 : Nat).testBit k <;> rfl
  rw [heq]

/-- Predicate preserved across `output.Conn.sent_cold`. -/
private def SentColdPres {B E : Type} (now : U64) (x y : conn.Conn B E) : Prop :=
  ColdMaskSound y ∧
  y.incarnation.state = x.incarnation.state ∧ y.reopen = x.reopen ∧
  y.incarnation.send = x.incarnation.send ∧ y.incarnation.recv = x.incarnation.recv ∧
  y.incarnation.agreed = x.incarnation.agreed ∧ y.incarnation.congestion = x.incarnation.congestion ∧
  y.incarnation.cc = x.incarnation.cc ∧ y.incarnation.rtt = x.incarnation.rtt ∧
  y.incarnation.ecn.ece_owed = x.incarnation.ecn.ece_owed ∧
  y.incarnation.ecn.reduced_until = x.incarnation.ecn.reduced_until ∧
  y.incarnation.ecn.timer_hold = x.incarnation.ecn.timer_hold ∧
  y.incarnation.timers = x.incarnation.timers ∧
  y.incarnation.retrans.r2_syn_ms = x.incarnation.retrans.r2_syn_ms ∧
  y.incarnation.retrans.una_since = x.incarnation.retrans.una_since ∧
  y.incarnation.idle = x.incarnation.idle ∧
  y.incarnation.ack_owed = x.incarnation.ack_owed ∧
  y.incarnation.last_ack_sent = x.incarnation.last_ack_sent ∧
  y.incarnation.keep_alive_owed = x.incarnation.keep_alive_owed ∧
  y.incarnation.probes_unanswered = x.incarnation.probes_unanswered ∧
  y.incarnation.keep_alive_from = x.incarnation.keep_alive_from ∧
  y.incarnation.outstanding_since = x.incarnation.outstanding_since ∧
  y.incarnation.keep_alive_at = x.incarnation.keep_alive_at ∧
  y.incarnation.user_timeout_at = x.incarnation.user_timeout_at ∧
  y.incarnation.send_cold.ts_offset = x.incarnation.send_cold.ts_offset ∧
  y.incarnation.send_cold.path_mss = x.incarnation.send_cold.path_mss ∧
  y.settings = x.settings ∧ y.owes = x.owes ∧ y.reset = x.reset ∧
  y.send_buffer = x.send_buffer ∧ y.recv_buffer = x.recv_buffer ∧
  ((x.incarnation.retrans.probe_since = seq.FAR ∨ x.incarnation.retrans.probe_since.val ≤ now.val) →
    (y.incarnation.retrans.probe_since = seq.FAR ∨ y.incarnation.retrans.probe_since.val ≤ now.val)) ∧
  (y.incarnation.probe_answered = conn.Answered.Yes → x.incarnation.probe_answered = conn.Answered.Yes) ∧
  y.incarnation.retrans.first_handoff = x.incarnation.retrans.first_handoff

/-- Standalone preservation lemma for `output.Conn.sent_cold`. -/
private theorem sent_cold_preserves {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (x y : conn.Conn B E) (pl : output.Plan) (prev_max end1 now : U64)
    (hcmsx : ColdMaskSound x)
    (hy : output.Conn.sent_cold bR bM eR eM x pl prev_max end1 now = ok y) :
    SentColdPres now x y := by
  have hsc_tail : ∀ (a z : conn.Conn B E),
      ColdMaskSound a →
      a.incarnation.send_cold.ts_offset = x.incarnation.send_cold.ts_offset →
      a.incarnation.send_cold.path_mss = x.incarnation.send_cold.path_mss →
      { a with incarnation.send_cold := x.incarnation.send_cold } = x →
      TcpLayerTopTimersEmitSent.sentColdTail bR bM eR eM a pl prev_max end1 now = ok z →
      SentColdPres now x z := by
    intro a z hcmsa htso hpm hax hz
    unfold TcpLayerTopTimersEmitSent.sentColdTail at hz
    obtain ⟨r1, hr1, hz⟩ := bind_ok_inv hz
    have hr1_f : ColdMaskSound r1 ∧
        r1.incarnation.state = a.incarnation.state ∧ r1.reopen = a.reopen ∧
        r1.incarnation.send = a.incarnation.send ∧ r1.incarnation.recv = a.incarnation.recv ∧
        r1.incarnation.agreed = a.incarnation.agreed ∧ r1.incarnation.congestion = a.incarnation.congestion ∧
        r1.incarnation.cc = a.incarnation.cc ∧ r1.incarnation.rtt = a.incarnation.rtt ∧
        r1.incarnation.ecn = a.incarnation.ecn ∧ r1.incarnation.timers = a.incarnation.timers ∧
        r1.incarnation.retrans.r2_syn_ms = a.incarnation.retrans.r2_syn_ms ∧
        r1.incarnation.retrans.una_since = a.incarnation.retrans.una_since ∧
        r1.incarnation.idle = a.incarnation.idle ∧ r1.incarnation.ack_owed = a.incarnation.ack_owed ∧
        r1.incarnation.last_ack_sent = a.incarnation.last_ack_sent ∧
        r1.incarnation.keep_alive_owed = a.incarnation.keep_alive_owed ∧
        r1.incarnation.probes_unanswered = a.incarnation.probes_unanswered ∧
        r1.incarnation.keep_alive_from = a.incarnation.keep_alive_from ∧
        r1.incarnation.outstanding_since = a.incarnation.outstanding_since ∧
        r1.incarnation.keep_alive_at = a.incarnation.keep_alive_at ∧
        r1.incarnation.user_timeout_at = a.incarnation.user_timeout_at ∧
        r1.incarnation.send_cold = a.incarnation.send_cold ∧
        r1.settings = a.settings ∧ r1.owes = a.owes ∧ r1.reset = a.reset ∧
        r1.send_buffer = a.send_buffer ∧ r1.recv_buffer = a.recv_buffer ∧
        ((a.incarnation.retrans.probe_since = seq.FAR ∨ a.incarnation.retrans.probe_since.val ≤ now.val) →
          (r1.incarnation.retrans.probe_since = seq.FAR ∨ r1.incarnation.retrans.probe_since.val ≤ now.val)) ∧
        (r1.incarnation.probe_answered = conn.Answered.Yes → a.incarnation.probe_answered = conn.Answered.Yes) ∧
        r1.incarnation.retrans.first_handoff = a.incarnation.retrans.first_handoff := by
      split at hr1
      · rw [TcpLayerTopTimersEmitSent.sent_zwp_spec] at hr1
        obtain rfl := ok_inj hr1
        split
        · exact ⟨hcmsa, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
            rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, id, id, rfl⟩
        · by_cases htxt_z : 0 < pl.text.val
          · rw [ite_eq_left htxt_z]
            refine ⟨⟨fun h => hcmsa.1 h, fun h => hcmsa.2 h⟩,
              rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
              rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, (fun h => by cases h), rfl⟩
            intro hp; dsimp only; split; exact Or.inr (le_refl _); exact hp
          · rw [ite_eq_right htxt_z]
            refine ⟨⟨fun h => hcmsa.1 h, fun h => hcmsa.2 h⟩,
              rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
              rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, id, rfl⟩
            intro hp; dsimp only; split; exact Or.inr (le_refl _); exact hp
      · obtain rfl := ok_inj hr1
        exact ⟨hcmsa, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, id, id, rfl⟩
    obtain ⟨hcms1, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17,
      e18, e19, e20, e21, e22, e23, e24, e25, e26, e27, e28, e29, eHandoff⟩ := hr1_f
    obtain ⟨⟨ea, _⟩, hea, hz⟩ := bind_ok_inv hz; simp only [uncurry_apply_pair, lift, bind_ok] at hz
    have hea_eq : ea = r1.incarnation.agreed.ecn := by
      cases h : r1.incarnation.agreed.ecn <;> rw [h] at hea <;> exact (Prod.mk.inj (ok_inj hea)).1.symm
    obtain ⟨r2, hr2, hz⟩ := bind_ok_inv hz
    have hr2_f : ColdMaskSound r2 ∧
        r2.incarnation.state = r1.incarnation.state ∧ r2.reopen = r1.reopen ∧
        r2.incarnation.send = r1.incarnation.send ∧ r2.incarnation.recv = r1.incarnation.recv ∧
        r2.incarnation.agreed = r1.incarnation.agreed ∧ r2.incarnation.congestion = r1.incarnation.congestion ∧
        r2.incarnation.cc = r1.incarnation.cc ∧ r2.incarnation.rtt = r1.incarnation.rtt ∧
        r2.incarnation.ecn.ece_owed = r1.incarnation.ecn.ece_owed ∧
        r2.incarnation.ecn.reduced_until = r1.incarnation.ecn.reduced_until ∧
        r2.incarnation.ecn.timer_hold = r1.incarnation.ecn.timer_hold ∧
        r2.incarnation.timers = r1.incarnation.timers ∧ r2.incarnation.retrans = r1.incarnation.retrans ∧
        r2.incarnation.idle = r1.incarnation.idle ∧ r2.incarnation.ack_owed = r1.incarnation.ack_owed ∧
        r2.incarnation.last_ack_sent = r1.incarnation.last_ack_sent ∧
        r2.incarnation.keep_alive_owed = r1.incarnation.keep_alive_owed ∧
        r2.incarnation.probes_unanswered = r1.incarnation.probes_unanswered ∧
        r2.incarnation.keep_alive_from = r1.incarnation.keep_alive_from ∧
        r2.incarnation.outstanding_since = r1.incarnation.outstanding_since ∧
        r2.incarnation.keep_alive_at = r1.incarnation.keep_alive_at ∧
        r2.incarnation.user_timeout_at = r1.incarnation.user_timeout_at ∧
        r2.incarnation.probe_answered = r1.incarnation.probe_answered ∧
        r2.incarnation.send_cold = r1.incarnation.send_cold ∧
        r2.settings = r1.settings ∧ r2.owes = r1.owes ∧ r2.reset = r1.reset ∧
        r2.send_buffer = r1.send_buffer ∧ r2.recv_buffer = r1.recv_buffer := by
      have hag_id : ({ r1.incarnation.agreed with ecn := ea } : conn.Agreed) = r1.incarnation.agreed := by
        cases h : r1.incarnation.agreed; rw [h] at hea_eq; simp only at hea_eq; subst hea_eq; rfl
      split at hr2
      · obtain ⟨mask, hmask, _⟩ := TcpLayerTopTimersTickRow.refresh_cold_mask_spec bR bM eR eM _
        obtain rfl := ok_inj (hmask.symm.trans hr2)
        exact ⟨(TcpLayerTopTimersTickCalmMask.refresh_cold_mask_sound bR bM eR eM _ _ hr2).2,
          rfl, rfl, rfl, rfl, hag_id, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · obtain rfl := ok_inj hr2
        have hr1_eq : { r1 with incarnation := { r1.incarnation with agreed := { r1.incarnation.agreed with ecn := ea } } } = r1 := by
          rw [hag_id]
        exact ⟨by rw [hr1_eq]; exact hcms1, rfl, rfl, rfl, rfl, hag_id, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨hcms2, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17,
      f18, f19, f20, f21, f22, f23, f24, f25, f26, f27, f28, f29⟩ := hr2_f
    obtain ⟨⟨rc, _⟩, hrc, hz⟩ := bind_ok_inv hz; simp only [uncurry_apply_pair, lift, bind_ok] at hz
    have hrc_eq : rc = r2.incarnation.congestion.recovery := by
      cases h : r2.incarnation.congestion.recovery <;> rw [h] at hrc <;> exact (Prod.mk.inj (ok_inj hrc)).1.symm
    obtain ⟨sc0, hsc0, hz⟩ := bind_ok_inv hz
    have hsc0_f : sc0.ts_offset = r2.incarnation.send_cold.ts_offset ∧
        sc0.path_mss = r2.incarnation.send_cold.path_mss ∧
        sc0.urgent_active = r2.incarnation.send_cold.urgent_active ∧
        sc0.prev_loss_end = r2.incarnation.send_cold.prev_loss_end := by
      obtain ⟨t0, ht0, htf, _⟩ := TcpLayerTopTimersEmitSent.timer_resent_end_spec
        r2.incarnation.send_cold r2.incarnation.send.una pl.seq prev_max end1
        r2.incarnation.send.window (pl.flags &&& arrive.SYN) _
      obtain rfl := ok_inj (ht0.symm.trans hsc0)
      exact ⟨by rw [htf], by rw [htf], by rw [htf], by rw [htf]⟩
    obtain ⟨_, _, hz⟩ := bind_ok_inv hz
    obtain ⟨sc1, hsc1, hz⟩ := bind_ok_inv hz
    have hsc1_f : sc1.ts_offset = sc0.ts_offset ∧ sc1.path_mss = sc0.path_mss ∧
        sc1.urgent_active = sc0.urgent_active ∧ sc1.prev_loss_end = sc0.prev_loss_end := by
      split at hsc1
      · obtain rfl := ok_inj hsc1; exact ⟨rfl, rfl, rfl, rfl⟩
      · obtain rfl := ok_inj hsc1; exact ⟨rfl, rfl, rfl, rfl⟩
    obtain ⟨_, _, hz⟩ := bind_ok_inv hz
    obtain ⟨i4, hi4, hz⟩ := bind_ok_inv hz
    have hi4_nz : (i4 != 0#u64) = true → (sc1.prev_loss_end != 0#u64) = true := by
      split at hi4
      · rename_i hc; simp only [Bool.and_eq_true] at hc; intro _; exact hc.1.1.1
      · obtain rfl := ok_inj hi4; exact id
    obtain ⟨⟨st2, _⟩, hst2, hz⟩ := bind_ok_inv hz; simp only [uncurry_apply_pair] at hz
    have hst2_eq : st2 = r2.incarnation.agreed.stamps := by
      cases h : r2.incarnation.agreed.stamps <;> rw [h] at hst2 <;> exact (Prod.mk.inj (ok_inj hst2)).1.symm
    have hcg_id : ({ r2.incarnation.congestion with recovery := rc } : congestion.Congestion) = r2.incarnation.congestion := by
      cases h : r2.incarnation.congestion; rw [h] at hrc_eq; simp only at hrc_eq; subst hrc_eq; rfl
    have hag2_id : ({ r2.incarnation.agreed with stamps := st2 } : conn.Agreed) = r2.incarnation.agreed := by
      cases h : r2.incarnation.agreed; rw [h] at hst2_eq; simp only at hst2_eq; subst hst2_eq; rfl
    have hdone : ∀ (sc_fin : conn.SendCold),
        z = { r2 with
          incarnation := { r2.incarnation with
            agreed := { r2.incarnation.agreed with stamps := st2 },
            congestion := { r2.incarnation.congestion with recovery := rc },
            send_cold := sc_fin } } →
        sc_fin.ts_offset = sc1.ts_offset → sc_fin.path_mss = sc1.path_mss →
        sc_fin.urgent_active = sc1.urgent_active →
        ((sc_fin.prev_loss_end != 0#u64) = true → (sc1.prev_loss_end != 0#u64) = true) →
        SentColdPres now x z := by
      intro sc_fin hzeq htso' hpm' hua' hple'
      subst hzeq
      have hua_r2 : sc_fin.urgent_active = r2.incarnation.send_cold.urgent_active :=
        hua'.trans (hsc1_f.2.2.1.trans hsc0_f.2.2.1)
      have hple_r2 : (sc_fin.prev_loss_end != 0#u64) = true →
          (r2.incarnation.send_cold.prev_loss_end != 0#u64) = true := by
        intro h; have h1 := hple' h; rwa [hsc1_f.2.2.2, hsc0_f.2.2.2] at h1
      have ha_eqs : a.incarnation.state = x.incarnation.state ∧ a.reopen = x.reopen ∧
          a.incarnation.send = x.incarnation.send ∧ a.incarnation.recv = x.incarnation.recv ∧
          a.incarnation.agreed = x.incarnation.agreed ∧ a.incarnation.congestion = x.incarnation.congestion ∧
          a.incarnation.cc = x.incarnation.cc ∧ a.incarnation.rtt = x.incarnation.rtt ∧
          a.incarnation.ecn = x.incarnation.ecn ∧ a.incarnation.timers = x.incarnation.timers ∧
          a.incarnation.retrans = x.incarnation.retrans ∧ a.incarnation.idle = x.incarnation.idle ∧
          a.incarnation.ack_owed = x.incarnation.ack_owed ∧ a.incarnation.last_ack_sent = x.incarnation.last_ack_sent ∧
          a.incarnation.keep_alive_owed = x.incarnation.keep_alive_owed ∧
          a.incarnation.probes_unanswered = x.incarnation.probes_unanswered ∧
          a.incarnation.keep_alive_from = x.incarnation.keep_alive_from ∧
          a.incarnation.outstanding_since = x.incarnation.outstanding_since ∧
          a.incarnation.keep_alive_at = x.incarnation.keep_alive_at ∧
          a.incarnation.user_timeout_at = x.incarnation.user_timeout_at ∧
          a.incarnation.probe_answered = x.incarnation.probe_answered ∧
          a.settings = x.settings ∧ a.owes = x.owes ∧ a.reset = x.reset ∧
          a.send_buffer = x.send_buffer ∧ a.recv_buffer = x.recv_buffer := by
        rw [← hax]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      refine ⟨by
        constructor
        · intro hct; apply hcms2.1
          by_cases hplz : (sc_fin.prev_loss_end != 0#u64) = true
          · have hplr := hple_r2 hplz
            unfold coldTx; dsimp only [conn.Conn.send_cold]; rw [hplr]; simp
          · have hplzf : (sc_fin.prev_loss_end != 0#u64) = false := Bool.eq_false_iff.mpr hplz
            unfold coldTx at hct ⊢
            dsimp only [conn.Conn.tos, conn.Conn.hop_limit, conn.Conn.ecn, conn.Conn.agreed,
              conn.Conn.send_cold, conn.Conn.congestion, conn.Conn.state, conn.Conn.send] at hct ⊢
            rw [hst2_eq, hrc_eq, hua_r2, hplzf] at hct
            cases hplr : (r2.incarnation.send_cold.prev_loss_end != 0#u64)
            · simpa only [Bool.false_or, Bool.or_false] using hct
            · simp only [Bool.true_or, Bool.or_true]
        · intro hcr; apply hcms2.2
          by_cases hplz : (sc_fin.prev_loss_end != 0#u64) = true
          · have hplr := hple_r2 hplz
            unfold coldRx; dsimp only [conn.Conn.send_cold]; rw [hplr]; simp
          · have hplzf : (sc_fin.prev_loss_end != 0#u64) = false := Bool.eq_false_iff.mpr hplz
            unfold coldRx at hcr ⊢
            dsimp only [conn.Conn.send_cold, conn.Conn.congestion, conn.Conn.retrans,
              conn.Conn.ecn, conn.Conn.agreed, conn.Conn.recv_cold] at hcr ⊢
            rw [hrc_eq, hua_r2, hplzf] at hcr
            cases hplr : (r2.incarnation.send_cold.prev_loss_end != 0#u64)
            · simpa only [Bool.false_or, Bool.or_false] using hcr
            · simp only [Bool.true_or, Bool.or_true],
        f1.trans (e1.trans ha_eqs.1), f2.trans (e2.trans ha_eqs.2.1),
        f3.trans (e3.trans ha_eqs.2.2.1), f4.trans (e4.trans ha_eqs.2.2.2.1),
        hag2_id.trans (f5.trans (e5.trans ha_eqs.2.2.2.2.1)),
        hcg_id.trans (f6.trans (e6.trans ha_eqs.2.2.2.2.2.1)),
        f7.trans (e7.trans ha_eqs.2.2.2.2.2.2.1),
        f8.trans (e8.trans ha_eqs.2.2.2.2.2.2.2.1),
        f9.trans (by rw [e9, ha_eqs.2.2.2.2.2.2.2.2.1]),
        f10.trans (by rw [e9, ha_eqs.2.2.2.2.2.2.2.2.1]),
        f11.trans (by rw [e9, ha_eqs.2.2.2.2.2.2.2.2.1]),
        f12.trans (e10.trans ha_eqs.2.2.2.2.2.2.2.2.2.1),
        (congrArg conn.RetransLimits.r2_syn_ms f13).trans (e11.trans (congrArg conn.RetransLimits.r2_syn_ms ha_eqs.2.2.2.2.2.2.2.2.2.2.1)),
        (congrArg conn.RetransLimits.una_since f13).trans (e12.trans (congrArg conn.RetransLimits.una_since ha_eqs.2.2.2.2.2.2.2.2.2.2.1)),
        f14.trans (e13.trans ha_eqs.2.2.2.2.2.2.2.2.2.2.2.1),
        f15.trans (e14.trans ha_eqs.2.2.2.2.2.2.2.2.2.2.2.2.1),
        f16.trans (e15.trans ha_eqs.2.2.2.2.2.2.2.2.2.2.2.2.2.1),
        f17.trans (e16.trans ha_eqs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1),
        f18.trans (e17.trans ha_eqs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1),
        f19.trans (e18.trans ha_eqs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1),
        f20.trans (e19.trans ha_eqs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1),
        f21.trans (e20.trans ha_eqs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1),
        f22.trans (e21.trans ha_eqs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1),
        htso'.trans (hsc1_f.1.trans (hsc0_f.1.trans ((congrArg conn.SendCold.ts_offset f24).trans ((congrArg conn.SendCold.ts_offset e22).trans htso)))),
        hpm'.trans (hsc1_f.2.1.trans (hsc0_f.2.1.trans ((congrArg conn.SendCold.path_mss f24).trans ((congrArg conn.SendCold.path_mss e22).trans hpm)))),
        f25.trans (e23.trans ha_eqs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1),
        f26.trans (e24.trans ha_eqs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1),
        f27.trans (e25.trans ha_eqs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1),
        f28.trans (e26.trans ha_eqs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1),
        f29.trans (e27.trans ha_eqs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2),
        fun hp => by rw [f13]; exact e28 (by rw [ha_eqs.2.2.2.2.2.2.2.2.2.2.1]; exact hp),
        fun hp => by rw [← ha_eqs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact e29 (f23 ▸ hp),
        by rw [f13, eHandoff, ha_eqs.2.2.2.2.2.2.2.2.2.2.1]⟩
    split at hz
    · split at hz
      · exact hdone _ (ok_inj hz).symm rfl rfl rfl hi4_nz
      · exact hdone _ (ok_inj hz).symm rfl rfl rfl hi4_nz
    · exact hdone _ (ok_inj hz).symm rfl rfl rfl hi4_nz
  have hsc_lim :
      let sc := TcpLayerTopTimersEmitSent.scLimited x pl prev_max
      sc.ts_offset = x.incarnation.send_cold.ts_offset ∧
      sc.path_mss = x.incarnation.send_cold.path_mss ∧
      sc.urgent_active = x.incarnation.send_cold.urgent_active ∧
      sc.prev_loss_end = x.incarnation.send_cold.prev_loss_end := ⟨rfl, rfl, rfl, rfl⟩
  have hcms_sc : ∀ (sc_in : conn.SendCold),
      sc_in.urgent_active = x.incarnation.send_cold.urgent_active →
      sc_in.prev_loss_end = x.incarnation.send_cold.prev_loss_end →
      ColdMaskSound { x with incarnation.send_cold := sc_in } := by
    intro sc_in hua hple
    refine ⟨fun hct => hcmsx.1 ?_, fun hcr => hcmsx.2 ?_⟩
    · simpa only [coldTx, hua, hple, conn.Conn.tos, conn.Conn.hop_limit, conn.Conn.ecn,
        conn.Conn.agreed, conn.Conn.send_cold, conn.Conn.congestion, conn.Conn.state, conn.Conn.send] using hct
    · simpa only [coldRx, hua, hple, conn.Conn.send_cold, conn.Conn.congestion, conn.Conn.retrans,
        conn.Conn.ecn, conn.Conn.agreed, conn.Conn.recv_cold] using hcr
  have hsc_restore : ∀ (sc_in : conn.SendCold),
      { { x with incarnation.send_cold := sc_in } with incarnation.send_cold := x.incarnation.send_cold } = x := by
    intro sc_in; rfl
  rw [TcpLayerTopTimersEmitSent.sent_cold_eq] at hy
  let sc := TcpLayerTopTimersEmitSent.scLimited x pl prev_max
  let counted := { sc with iw_sent := (TcpLayerTopTimersEmitSent.scIW x pl prev_max end1).iw_sent }
  split at hy
  · split at hy
    · obtain rfl := ok_inj hy
      exact ⟨hcms_sc counted hsc_lim.2.2.1 hsc_lim.2.2.2,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hsc_lim.1, hsc_lim.2.1, rfl, rfl, rfl, rfl, rfl, id, id, rfl⟩
    · exact hsc_tail { x with incarnation.send_cold := counted } y
        (hcms_sc counted hsc_lim.2.2.1 hsc_lim.2.2.2) hsc_lim.1 hsc_lim.2.1 (hsc_restore counted) hy
  · exact hsc_tail { x with incarnation.send_cold := sc } y
      (hcms_sc sc hsc_lim.2.2.1 hsc_lim.2.2.2) hsc_lim.1 hsc_lim.2.1 (hsc_restore sc) hy

/-- Steps 7-9 tail of `output.Conn.sent` factored out to avoid re-elaborating the continuation. -/
private def sentTailExec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (self6 : conn.Conn B E) (tc1 : Bool) (now : U64) (idle : Bool) : Result (conn.Conn B E) := do
  let unsent ← conn.Conn.unsent bR bM eR eM self6
  let (i27, timer_changed2) ←
    if (unsent = 0#u64) || (self6.incarnation.send.next != self6.incarnation.send.una) then
      if self6.incarnation.timers.persist != seq.FAR then ok (seq.FAR, true)
      else ok (self6.incarnation.timers.persist, tc1)
    else
      if self6.incarnation.timers.persist = seq.FAR then do
        let i28 ← output.Conn.persist_ms bR bM eR eM self6
        ok (core.num.U64.saturating_add now i28, true)
      else ok (self6.incarnation.timers.persist, tc1)
  let self7 ←
    if idle then
      alive.Conn.arm_idle bR bM eR eM
        { self6 with incarnation := { self6.incarnation with timers := { self6.incarnation.timers with persist := i27 } } }
    else
      ok { self6 with incarnation := { self6.incarnation with timers := { self6.incarnation.timers with persist := i27 } } }
  let self8 ←
    if timer_changed2 then do
      let t1 ← conn.Timers.settle self7.incarnation.timers
      ok { self7 with incarnation := { self7.incarnation with timers := t1 } }
    else ok self7
  let (self9, more_text) ←
    if unsent > 0#u64 then do
      let (n, b8) ← match self8.settings.nagle with
        | conn.Nagle.On => ok (conn.Nagle.On, false)
        | conn.Nagle.Off => ok (conn.Nagle.Off, true)
      let b9 ← seq.reached self8.incarnation.timers.persist self8.now
      ok ({ self8 with settings := { self8.settings with nagle := n } },
        (((unsent >= self8.incarnation.agreed.send_mss) || b8) ||
        (self8.incarnation.send.next = self8.incarnation.send.una)) || b9)
    else ok (self8, false)
  let (f, b8) ← match self9.incarnation.send.fin with
    | conn.Fin.None => ok (conn.Fin.None, true)
    | conn.Fin.Queued => ok (conn.Fin.Queued, false)
    | conn.Fin.Sent _ => ok (self9.incarnation.send.fin, false)
  let (r9, b9) ← match self9.incarnation.resend with
    | conn.Resend.No => ok (conn.Resend.No, true)
    | conn.Resend.First => ok (conn.Resend.First, false)
    | conn.Resend.Lost => ok (conn.Resend.Lost, false)
  let (ka1, b10) ← match self9.incarnation.keep_alive_owed with
    | conn.KeepAlive.No => ok (conn.KeepAlive.No, false)
    | conn.KeepAlive.Owed => ok (conn.KeepAlive.Owed, true)
  let (r10, b11) ← match self9.reset with
    | conn.Reset.None => ok (conn.Reset.None, true)
    | conn.Reset.Owed _ _ _ _ _ _ _ => ok (self9.reset, false)
  if ((((((¬ self9.incarnation.ack_owed) && (¬ more_text)) && b8) && b9) &&
    (¬ b10)) && b11) && (self9.incarnation.send.next != self9.incarnation.send.iss) then
    ok { self9 with incarnation := { self9.incarnation with resend := r9, keep_alive_owed := ka1, send := { self9.incarnation.send with fin := f } }, owes := false, reset := r10 }
  else
    ok { self9 with incarnation := { self9.incarnation with resend := r9, keep_alive_owed := ka1, send := { self9.incarnation.send with fin := f } }, reset := r10 }

private theorem sent_cold_cwr {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    {row sent : conn.Conn B E} {plan : output.Plan} {prevMax endSeq now : U64}
    (sound : ColdMaskSound row)
    (run : output.Conn.sent_cold bR bM eR eM row plan prevMax endSeq now = ok sent) :
    sent.incarnation.ecn.cwr_owed = sentCwrAfter row plan prevMax := by
  obtain ⟨out, outRun, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, cwr, _⟩ :=
    TcpLayerTopTimersEmitSent.sent_cold_spec bR bM eR eM row plan prevMax endSeq now sound
  rw [run] at outRun
  obtain rfl := ok_inj outRun
  exact cwr

private theorem sent_text_cwr {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row sent : conn.Conn B E) (plan : output.Plan) (prevMax endSeq now largest : U64)
    (sound : ColdMaskSound row)
    (run :
      let before := { row with incarnation.send_cold.largest_flight_segment := largest }
      (if (row.incarnation.cold_mask &&& (conn.COLD_TX ||| conn.COLD_IW ||| conn.COLD_LIMITED) != 0#u8) = true
      then output.Conn.sent_cold bR bM eR eM before plan prevMax endSeq now
      else ok before) = ok sent) :
    sent.incarnation.ecn.cwr_owed = sentCwrAfter row plan prevMax := by
  let before := { row with incarnation.send_cold.largest_flight_segment := largest }
  change (if _ then output.Conn.sent_cold bR bM eR eM before plan prevMax endSeq now
    else ok before) = ok sent at run
  split at run
  · have soundBefore : ColdMaskSound before := sound
    have readback := sent_cold_cwr bR bM eR eM (row := before) (sent := sent)
      (plan := plan) (prevMax := prevMax) (endSeq := endSeq) (now := now) soundBefore run
    exact readback
  · rename_i noCold
    obtain rfl := ok_inj run
    unfold sentCwrAfter
    split
    · rename_i clear
      have tx : coldTx row = true := by simp [coldTx, conn.Conn.agreed, clear.2.1]
      exact (noCold (TcpLayerTopTimersBurstSent.textColdTail_of_tx _ (sound.1 tx)).1).elim
    · rfl

/-- Field preservation from `self5` to `s` across Step 6 of `output.Conn.sent`. -/
private def SentMidPres {B E : Type} (pl : output.Plan) (prev_max _end1 now : U64) (self5 s : conn.Conn B E) : Prop :=
  s.incarnation.state = self5.incarnation.state ∧ s.reopen = self5.reopen ∧
  s.incarnation.send = self5.incarnation.send ∧ s.incarnation.recv = self5.incarnation.recv ∧
  s.incarnation.agreed = self5.incarnation.agreed ∧ s.incarnation.congestion = self5.incarnation.congestion ∧
  s.incarnation.cc = self5.incarnation.cc ∧ s.incarnation.rtt = self5.incarnation.rtt ∧
  s.incarnation.ecn.ece_owed = self5.incarnation.ecn.ece_owed ∧
  s.incarnation.ecn.reduced_until = self5.incarnation.ecn.reduced_until ∧
  (s.incarnation.ecn.timer_hold = true → self5.incarnation.ecn.timer_hold = true) ∧
  s.incarnation.ecn.timer_hold = self5.incarnation.ecn.timer_hold ∧
  s.incarnation.timers.ack = self5.incarnation.timers.ack ∧
  s.incarnation.timers.time_wait = self5.incarnation.timers.time_wait ∧
  s.incarnation.timers.idle = self5.incarnation.timers.idle ∧
  s.incarnation.timers.wake = self5.incarnation.timers.wake ∧
  s.incarnation.retrans.r2_syn_ms = self5.incarnation.retrans.r2_syn_ms ∧
  s.incarnation.idle = self5.incarnation.idle ∧
  s.incarnation.ack_owed = self5.incarnation.ack_owed ∧
  s.incarnation.last_ack_sent = self5.incarnation.last_ack_sent ∧
  s.incarnation.keep_alive_owed = self5.incarnation.keep_alive_owed ∧
  s.incarnation.probes_unanswered = self5.incarnation.probes_unanswered ∧
  s.incarnation.keep_alive_from = self5.incarnation.keep_alive_from ∧
  s.incarnation.outstanding_since = self5.incarnation.outstanding_since ∧
  s.incarnation.keep_alive_at = self5.incarnation.keep_alive_at ∧
  s.incarnation.user_timeout_at = self5.incarnation.user_timeout_at ∧
  s.incarnation.send_cold.ts_offset = self5.incarnation.send_cold.ts_offset ∧
  s.incarnation.send_cold.path_mss = self5.incarnation.send_cold.path_mss ∧
  s.settings = self5.settings ∧ s.owes = self5.owes ∧ s.reset = self5.reset ∧
  s.send_buffer = self5.send_buffer ∧ s.recv_buffer = self5.recv_buffer ∧
  (self5.incarnation.retrans.una_since.val ≤ now.val → s.incarnation.retrans.una_since.val ≤ now.val) ∧
  ((self5.incarnation.retrans.probe_since = seq.FAR ∨ self5.incarnation.retrans.probe_since.val ≤ now.val) →
    (s.incarnation.retrans.probe_since = seq.FAR ∨ s.incarnation.retrans.probe_since.val ≤ now.val)) ∧
  (s.incarnation.probe_answered = conn.Answered.Yes → self5.incarnation.probe_answered = conn.Answered.Yes) ∧
  (s.incarnation.retrans.first_handoff = .None ∨
    s.incarnation.retrans.first_handoff = self5.incarnation.retrans.first_handoff) ∧
  s.incarnation.ecn.cwr_owed = sentCwrAfter self5 pl prev_max

/-- Output of Step 6 handed into Steps 7-9 (`sentTailExec`). -/
private def SentMidOut {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (self5 c1 : conn.Conn B E) (pl : output.Plan) (prev_max end1 now : U64) (tc0 idle : Bool) : Prop :=
  ∃ (self6 : conn.Conn B E) (tc1 : Bool),
    sentTailExec bR bM eR eM self6 tc1 now idle = ok c1 ∧
    ColdMaskSound self6 ∧
    SentMidPres pl prev_max end1 now self5 self6 ∧
    (tc1 = false → self6.incarnation.timers = self5.incarnation.timers ∧ tc0 = false) ∧
    (self6.incarnation.timers.persist = self5.incarnation.timers.persist ∧ pl.text = 0#u64 ∨
      self6.incarnation.timers.persist = seq.FAR) ∧
    (end1 = pl.seq → self6.incarnation.timers.retransmit = self5.incarnation.timers.retransmit)

private theorem sent_post_finish {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (self5 c1 s_in : conn.Conn B E) (pl : output.Plan) (prev_max end1 now : U64)
    (syn_fin : U8) (tc0 idle tc_in : Bool)
    (hcms_in : ColdMaskSound s_in)
    (hpers_in : s_in.incarnation.timers.persist = self5.incarnation.timers.persist ∧ pl.text = 0#u64 ∨
      s_in.incarnation.timers.persist = seq.FAR)
    (htc_in : tc_in = false → s_in.incarnation.timers = self5.incarnation.timers ∧ tc0 = false)
    (hret_in : end1 = pl.seq → s_in.incarnation.timers.retransmit = self5.incarnation.timers.retransmit)
    (hs_eqs : SentMidPres pl prev_max end1 now self5 s_in)
    (hrest : (do
      let self6 ←
        if syn_fin != 0#u8 then
          if pl.text = 0#u64 then
            if (s_in.incarnation.cold_mask &&& conn.COLD_TX != 0#u8) = true then
              output.Conn.sent_cold bR bM eR eM s_in pl prev_max end1 now
            else ok s_in
          else ok s_in
        else ok s_in
      sentTailExec bR bM eR eM self6 tc_in now idle) = ok c1) :
    SentMidOut bR bM eR eM self5 c1 pl prev_max end1 now tc0 idle := by
  obtain ⟨self6, hs6, hrest⟩ := bind_ok_inv hrest
  have cwrKept : self6.incarnation.ecn.cwr_owed = s_in.incarnation.ecn.cwr_owed := by
    have run := hs6
    split at run
    · split at run
      · rename_i noText
        split at run
        · simpa [sentCwrAfter, noText] using sent_cold_cwr bR bM eR eM hcms_in run
        · obtain rfl := ok_inj run; rfl
      · obtain rfl := ok_inj run; rfl
    · obtain rfl := ok_inj run; rfl
  have hs6_s : SentColdPres now s_in self6 := by
    split at hs6
    · split at hs6
      · split at hs6
        · exact sent_cold_preserves bR bM eR eM s_in self6 pl prev_max end1 now hcms_in hs6
        · obtain rfl := ok_inj hs6
          exact ⟨hcms_in, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
            rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, id, id, rfl⟩
      · obtain rfl := ok_inj hs6
        exact ⟨hcms_in, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, id, id, rfl⟩
    · obtain rfl := ok_inj hs6
      exact ⟨hcms_in, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, id, id, rfl⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
    h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, coldHandoff⟩ := hs6_s
  rcases hs_eqs with ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11_le, g11_kp, g12, g13, g14, g15, g16,
    g17, g18, g19, g20, g21, g22, g23, g24, g25, g26, g27, g28, g29, g30, g31, g32, g33, g34, g35, midHandoff, midCwr⟩
  exact ⟨self6, tc_in, hrest, h1,
    ⟨h2.trans g1, h3.trans g2, h4.trans g3, h5.trans g4, h6.trans g5,
      h7.trans g6, h8.trans g7, h9.trans g8, h10.trans g9, h11.trans g10,
      fun ht => g11_le (h12 ▸ ht), h12.trans g11_kp,
      (congrArg conn.Timers.ack h13).trans g12, (congrArg conn.Timers.time_wait h13).trans g13,
      (congrArg conn.Timers.idle h13).trans g14, (congrArg conn.Timers.wake h13).trans g15,
      h14.trans g16, h16.trans g17, h17.trans g18, h18.trans g19, h19.trans g20, h20.trans g21,
      h21.trans g22, h22.trans g23, h23.trans g24, h24.trans g25, h25.trans g26, h26.trans g27,
      h27.trans g28, h28.trans g29, h29.trans g30, h30.trans g31, h31.trans g32,
      fun hu => by rw [h15]; exact g33 hu,
      fun hp => h32 (g34 hp),
      (fun hp => g35 (h33 hp)),
      by rw [coldHandoff]; exact midHandoff, cwrKept.trans midCwr⟩,
    fun htc => ⟨h13.trans (htc_in htc).1, (htc_in htc).2⟩,
    by rw [h13]; exact hpers_in,
    fun he => (congrArg conn.Timers.retransmit h13).trans (hret_in he)⟩

/-- Standalone preservation of Steps 7-9 (`sentTailExec`) of `output.Conn.sent`. -/
private theorem sent_tail_preserves {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c self6 c1 : conn.Conn B E) (pl : output.Plan) (now : U64) (tc1 idle : Bool)
    (hiss_una : self6.incarnation.send.iss.val ≤ self6.incarnation.send.una.val)
    (hidle_iff : idle = (match c.incarnation.idle with | .On => true | .Off => false))
    (hpers_in : self6.incarnation.timers.persist = c.incarnation.timers.persist ∧ pl.text = 0#u64 ∨
      self6.incarnation.timers.persist = seq.FAR)
    (htc_in : tc1 = false → self6.incarnation.timers = c.incarnation.timers ∧ idle = false)
    (htail : sentTailExec bR bM eR eM self6 tc1 now idle = ok c1) :
    c1 = { self6 with incarnation := c1.incarnation, owes := c1.owes } ∧
    c1.incarnation = { self6.incarnation with
      keep_alive_at := c1.incarnation.keep_alive_at,
      user_timeout_at := c1.incarnation.user_timeout_at,
      timers := c1.incarnation.timers } ∧
    c1.incarnation.timers.retransmit = self6.incarnation.timers.retransmit ∧
    c1.incarnation.timers.time_wait = self6.incarnation.timers.time_wait ∧
    c1.incarnation.timers.ack = self6.incarnation.timers.ack ∧
    ((c1.send_buffer.len.val - (c1.incarnation.send.next.val - c1.incarnation.send.una.val) = 0 ∨
        c1.incarnation.send.next ≠ c1.incarnation.send.una → c1.incarnation.timers.persist = seq.FAR) ∧
     (0 < c1.send_buffer.len.val - (c1.incarnation.send.next.val - c1.incarnation.send.una.val) ∧
        c1.incarnation.send.next = c1.incarnation.send.una →
        (c1.incarnation.timers.persist = c.incarnation.timers.persist ∧
          c.incarnation.timers.persist ≠ seq.FAR ∧ pl.text = 0#u64) ∨
        c1.incarnation.timers.persist.val = min (now.val + TcpLayerTopTimersEmitRow.persistDelay c1) seq.FAR.val)) ∧
    (c.incarnation.idle = .Off →
      c1.incarnation.keep_alive_at = self6.incarnation.keep_alive_at ∧
      c1.incarnation.user_timeout_at = self6.incarnation.user_timeout_at ∧
      c1.incarnation.timers.idle = self6.incarnation.timers.idle) ∧
    (c.incarnation.idle = .On →
      c1.incarnation.keep_alive_at.val = keepAliveDeadline c1 ∧
      c1.incarnation.user_timeout_at.val = userTimeoutDeadline c1 ∧
      c1.incarnation.timers.idle.val = min c1.incarnation.keep_alive_at.val c1.incarnation.user_timeout_at.val) ∧
    ((c.incarnation.timers.wake.val =
        min c.incarnation.timers.retransmit.val (min c.incarnation.timers.ack.val
          (min c.incarnation.timers.time_wait.val (min c.incarnation.timers.persist.val c.incarnation.timers.idle.val)))) →
      c1.incarnation.timers.wake.val =
        min c1.incarnation.timers.retransmit.val (min c1.incarnation.timers.ack.val
          (min c1.incarnation.timers.time_wait.val (min c1.incarnation.timers.persist.val c1.incarnation.timers.idle.val)))) ∧
    ((c1.incarnation.ack_owed = true ∨ c1.incarnation.send.fin ≠ conn.Fin.None ∨
      c1.incarnation.resend ≠ conn.Resend.No ∨ c1.incarnation.keep_alive_owed = conn.KeepAlive.Owed ∨
      c1.reset ≠ conn.Reset.None ∨ c1.incarnation.send.next = c1.incarnation.send.iss ∨
      (0 < c1.send_buffer.len.val - (c1.incarnation.send.next.val - c1.incarnation.send.una.val) ∧
        c1.incarnation.send.next = c1.incarnation.send.una)) →
      c1.owes = self6.owes) := by
  unfold sentTailExec at htail
  obtain ⟨u6, hu6, htail⟩ := bind_ok_inv htail
  have hu6_val : u6.val = self6.send_buffer.len.val -
      (self6.incarnation.send.next.val - self6.incarnation.send.una.val) := by
    obtain ⟨u0, hu0, hu0v⟩ := TcpLayerTopTimersPlan.unsent_total bR bM eR eM self6
    obtain rfl := ok_inj (hu0.symm.trans hu6)
    exact hu0v
  obtain ⟨⟨i27, tc2⟩, hi27, htail⟩ := bind_ok_inv htail; simp only [uncurry_apply_pair] at htail
  have hi27_f :
      (u6.val = 0 ∨ self6.incarnation.send.next ≠ self6.incarnation.send.una → i27 = seq.FAR) ∧
      (0 < u6.val ∧ self6.incarnation.send.next = self6.incarnation.send.una →
        (i27 = c.incarnation.timers.persist ∧ c.incarnation.timers.persist ≠ seq.FAR ∧ pl.text = 0#u64) ∨
        i27.val = min (now.val + TcpLayerTopTimersEmitRow.persistDelay self6) seq.FAR.val) ∧
      (tc2 = false → i27 = self6.incarnation.timers.persist ∧ tc1 = false) := by
    by_cases hclr : u6.val = 0 ∨ self6.incarnation.send.next ≠ self6.incarnation.send.una
    · have hb : ((decide (u6 = 0#u64)) || (self6.incarnation.send.next != self6.incarnation.send.una)) = true := by
        rcases hclr with h0 | hne
        · have : u6 = 0#u64 := UScalar.eq_of_val_eq h0; simp [this]
        · simp [hne]
      rw [ite_eq_left hb] at hi27
      split at hi27
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hi27)
        exact ⟨fun _ => rfl, fun h => by rcases hclr with h0 | hne <;> [omega; exact absurd h.2 hne],
          fun hc => by cases hc⟩
      · rename_i hfar_p
        have hfp : self6.incarnation.timers.persist = seq.FAR := bne_eq_false_iff_eq.mp (Bool.eq_false_iff.mpr hfar_p)
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hi27)
        exact ⟨fun _ => hfp, fun h => by rcases hclr with h0 | hne <;> [omega; exact absurd h.2 hne],
          fun ht => ⟨rfl, ht⟩⟩
    · have hpos : 0 < u6.val ∧ self6.incarnation.send.next = self6.incarnation.send.una := by
        constructor
        · by_contra hc; exact hclr (Or.inl (by omega))
        · by_contra hc; exact hclr (Or.inr hc)
      have hb : ¬ (((decide (u6 = 0#u64)) || (self6.incarnation.send.next != self6.incarnation.send.una)) = true) := by
        intro ht
        rcases Bool.or_eq_true_iff.mp ht with h1 | h2
        · have h0 : u6 = 0#u64 := of_decide_eq_true h1; rw [h0] at hpos; exact Nat.lt_irrefl 0 hpos.1
        · exact (bne_iff_ne.mp h2) hpos.2
      rw [ite_eq_right hb] at hi27
      by_cases hpf : self6.incarnation.timers.persist = seq.FAR
      · simp only [hpf, ↓reduceIte] at hi27
        obtain ⟨d, hd, htail_p⟩ := bind_ok_inv hi27
        obtain ⟨d0, hd0, hd0v⟩ := TcpLayerTopTimersEmitRow.persist_ms_spec bR bM eR eM self6
        obtain rfl := ok_inj (hd0.symm.trans hd)
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj htail_p)
        refine ⟨fun hc => absurd hc hclr, fun _ => Or.inr ?_, fun hc => by cases hc⟩
        rw [TcpLayerTopTimersTickRow.u64_sat_add_val, hd0v]
      · simp only [hpf, ↓reduceIte] at hi27
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hi27)
        refine ⟨fun hc => absurd hc hclr, fun _ => Or.inl ?_, fun ht => ⟨rfl, ht⟩⟩
        rcases hpers_in with ⟨hp_eq, ht0⟩ | hfar6
        · exact ⟨hp_eq, by rw [hp_eq] at hpf; exact hpf, ht0⟩
        · exact absurd hfar6 hpf
  obtain ⟨self7, hs7, htail⟩ := bind_ok_inv htail
  let base7 : conn.Conn B E :=
    { self6 with incarnation := { self6.incarnation with timers := { self6.incarnation.timers with persist := i27 } } }
  have hs7_f :
      self7 = { self6 with incarnation := self7.incarnation } ∧
      self7.incarnation = { self6.incarnation with
        keep_alive_at := self7.incarnation.keep_alive_at,
        user_timeout_at := self7.incarnation.user_timeout_at,
        timers := self7.incarnation.timers } ∧
      self7.incarnation.timers.retransmit = self6.incarnation.timers.retransmit ∧
      self7.incarnation.timers.persist = i27 ∧
      self7.incarnation.timers.time_wait = self6.incarnation.timers.time_wait ∧
      self7.incarnation.timers.ack = self6.incarnation.timers.ack ∧
      (c.incarnation.idle = .Off →
        self7.incarnation.keep_alive_at = self6.incarnation.keep_alive_at ∧
        self7.incarnation.user_timeout_at = self6.incarnation.user_timeout_at ∧
        self7.incarnation.timers.idle = self6.incarnation.timers.idle ∧
        self7.incarnation.timers.wake = self6.incarnation.timers.wake) ∧
      (c.incarnation.idle = .On →
        self7.incarnation.keep_alive_at.val = keepAliveDeadline base7 ∧
        self7.incarnation.user_timeout_at.val = userTimeoutDeadline base7 ∧
        self7.incarnation.timers.idle.val = min self7.incarnation.keep_alive_at.val self7.incarnation.user_timeout_at.val ∧
        self7.incarnation.timers.wake.val = min self7.incarnation.timers.retransmit.val
          (min self7.incarnation.timers.ack.val (min self7.incarnation.timers.time_wait.val
            (min self7.incarnation.timers.persist.val self7.incarnation.timers.idle.val)))) := by
    cases idle with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hs7
      obtain rfl := ok_inj hs7
      refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => ⟨rfl, rfl, rfl, rfl⟩, ?_⟩
      intro hon; rw [hon] at hidle_iff; cases hidle_iff
    | true =>
      simp only [↓reduceIte] at hs7
      obtain ⟨ka, ut, idl1, w1, harm, hidl_min, hw1, _, hka_dl, hut_dl⟩ :=
        TcpLayerTopHandshakeConnSpecs.arm_idle_spec bR bM eR eM base7
      obtain rfl := ok_inj (harm.symm.trans hs7)
      refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
      · intro hoff; rw [hoff] at hidle_iff; cases hidle_iff
      · intro _
        refine ⟨hka_dl, hut_dl (fun _ => hiss_una), hidl_min, ?_⟩
        rw [min5_perm]
        simpa [base7] using hw1
  obtain ⟨hs7_out, hs7_inc, hs7_tr, hs7_tp, hs7_ttw, hs7_ta, g_ioff, g_ion⟩ := hs7_f
  obtain ⟨self8, hs8, htail⟩ := bind_ok_inv htail
  have hs8_f :
      self8 = { self7 with incarnation := { self7.incarnation with timers := self8.incarnation.timers } } ∧
      self8.incarnation.timers.retransmit = self7.incarnation.timers.retransmit ∧
      self8.incarnation.timers.persist = self7.incarnation.timers.persist ∧
      self8.incarnation.timers.time_wait = self7.incarnation.timers.time_wait ∧
      self8.incarnation.timers.ack = self7.incarnation.timers.ack ∧
      self8.incarnation.timers.idle = self7.incarnation.timers.idle ∧
      ((c.incarnation.timers.wake.val =
          min c.incarnation.timers.retransmit.val (min c.incarnation.timers.ack.val
            (min c.incarnation.timers.time_wait.val (min c.incarnation.timers.persist.val c.incarnation.timers.idle.val)))) →
        self8.incarnation.timers.wake.val =
          min self8.incarnation.timers.retransmit.val (min self8.incarnation.timers.ack.val
            (min self8.incarnation.timers.time_wait.val (min self8.incarnation.timers.persist.val self8.incarnation.timers.idle.val)))) := by
    cases tc2 with
    | true =>
      simp only [↓reduceIte] at hs8
      obtain ⟨w, hw, hwv⟩ := TcpLayerTopHandshakeConnSpecs.timers_settle_spec self7.incarnation.timers
      obtain ⟨t1, ht1, hs8⟩ := bind_ok_inv hs8
      obtain rfl := ok_inj (hw.symm.trans ht1)
      obtain rfl := ok_inj hs8
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => by rw [min5_perm]; exact hwv⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hs8
      obtain rfl := ok_inj hs8
      have ⟨hp_eq, htc1⟩ := hi27_f.2.2 rfl
      have ⟨htm, hidle_f⟩ := htc_in htc1
      have hoff : c.incarnation.idle = .Off := by
        cases hi : c.incarnation.idle
        · rfl
        · rw [hi] at hidle_iff; rw [hidle_iff] at hidle_f; cases hidle_f
      refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun hw0 => ?_⟩
      have h7t : self7.incarnation.timers = c.incarnation.timers := by
        have hio := g_ioff hoff
        cases ht7 : self7.incarnation.timers
        cases htc : c.incarnation.timers
        simp only [ht7, htc] at hs7_tr hs7_tp hs7_ttw hs7_ta hio hp_eq htm
        rw [hs7_tr, hs7_tp, hs7_ttw, hs7_ta, hio.2.2.1, hio.2.2.2, hp_eq, htm]
      rw [h7t]; exact hw0
  obtain ⟨hs8_eq, hs8_tr, hs8_tp, hs8_ttw, hs8_ta, hs8_ti, hs8_tw⟩ := hs8_f
  obtain ⟨⟨self9, more_text⟩, hs9, htail⟩ := bind_ok_inv htail; simp only [uncurry_apply_pair] at htail
  have hs9_f : self9 = self8 ∧
      (0 < u6.val ∧ self6.incarnation.send.next = self6.incarnation.send.una → more_text = true) := by
    by_cases hu_gt : u6 > 0#u64
    · simp only [hu_gt, ↓reduceIte] at hs9
      obtain ⟨⟨n, b8⟩, hn, hs9⟩ := bind_ok_inv hs9; simp only [uncurry_apply_pair] at hs9
      have hn_eq : n = self8.settings.nagle := by
        cases hnag : self8.settings.nagle <;> rw [hnag] at hn <;> exact (Prod.mk.inj (ok_inj hn)).1.symm
      obtain ⟨b9, _, hs9⟩ := bind_ok_inv hs9
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hs9)
      have hs8_id : ({ self8 with settings := { self8.settings with nagle := n } } : conn.Conn B E) = self8 := by
        rw [hn_eq]
      refine ⟨hs8_id, fun ⟨_, hnu⟩ => ?_⟩
      have hnu8 : self8.incarnation.send.next = self8.incarnation.send.una := by
        rw [hs8_eq, hs7_inc]; exact hnu
      simp [hnu8]
    · simp only [hu_gt, ↓reduceIte] at hs9
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hs9)
      refine ⟨rfl, fun ⟨hp, _⟩ => ?_⟩
      have h0v : (0#u64).val = 0 := rfl
      have : ¬ 0 < u6.val := by simpa [TcpLayerTopTimersTickRow.uscalar_gt_iff, h0v] using hu_gt
      omega
  obtain ⟨hself9, hmt_true⟩ := hs9_f
  rw [hself9] at htail
  obtain ⟨⟨f9, b8⟩, hf9, htail⟩ := bind_ok_inv htail; simp only [uncurry_apply_pair] at htail
  have hf9_eq : f9 = self8.incarnation.send.fin ∧ (b8 = true ↔ self8.incarnation.send.fin = conn.Fin.None) := by
    cases h : self8.incarnation.send.fin <;> rw [h] at hf9 <;>
      obtain ⟨r1, r2⟩ := Prod.mk.inj (ok_inj hf9) <;> subst r1 r2 <;> simp
  obtain ⟨⟨r9, b9⟩, hr9, htail⟩ := bind_ok_inv htail; simp only [uncurry_apply_pair] at htail
  have hr9_eq : r9 = self8.incarnation.resend ∧ (b9 = true ↔ self8.incarnation.resend = conn.Resend.No) := by
    cases h : self8.incarnation.resend <;> rw [h] at hr9 <;>
      obtain ⟨r1, r2⟩ := Prod.mk.inj (ok_inj hr9) <;> subst r1 r2 <;> simp
  obtain ⟨⟨ka1, b10⟩, hka1, htail⟩ := bind_ok_inv htail; simp only [uncurry_apply_pair] at htail
  have hka1_eq : ka1 = self8.incarnation.keep_alive_owed ∧ (b10 = true ↔ self8.incarnation.keep_alive_owed = conn.KeepAlive.Owed) := by
    cases h : self8.incarnation.keep_alive_owed <;> rw [h] at hka1 <;>
      obtain ⟨r1, r2⟩ := Prod.mk.inj (ok_inj hka1) <;> subst r1 r2 <;> simp
  obtain ⟨⟨r10, b11⟩, hr10, htail⟩ := bind_ok_inv htail; simp only [uncurry_apply_pair] at htail
  have hr10_eq : r10 = self8.reset ∧ (b11 = true ↔ self8.reset = conn.Reset.None) := by
    cases h : self8.reset <;> rw [h] at hr10 <;>
      obtain ⟨r1, r2⟩ := Prod.mk.inj (ok_inj hr10) <;> subst r1 r2 <;> simp
  have hself8_id : ({ self8 with incarnation := { self8.incarnation with resend := r9, keep_alive_owed := ka1, send := { self8.incarnation.send with fin := f9 } }, reset := r10 } : conn.Conn B E) = self8 := by
    have hsnd_id : ({ self8.incarnation.send with fin := f9 } : conn.Sending) = self8.incarnation.send := by
      cases h : self8.incarnation.send; rw [h] at hf9_eq; simp only at hf9_eq; rw [hf9_eq.1]
    rw [hr9_eq.1, hka1_eq.1, hsnd_id, hr10_eq.1]
  have hc1_eq : c1 = { self8 with owes := c1.owes } ∧
      ((self8.incarnation.ack_owed = true ∨ self8.incarnation.send.fin ≠ conn.Fin.None ∨
        self8.incarnation.resend ≠ conn.Resend.No ∨ self8.incarnation.keep_alive_owed = conn.KeepAlive.Owed ∨
        self8.reset ≠ conn.Reset.None ∨ self8.incarnation.send.next = self8.incarnation.send.iss ∨
        more_text = true) → c1.owes = self8.owes) := by
    split at htail
    · rename_i hclr_ow
      obtain rfl := ok_inj htail
      have hbody : ({ self8 with incarnation := { self8.incarnation with resend := r9, keep_alive_owed := ka1, send := { self8.incarnation.send with fin := f9 } }, owes := false, reset := r10 } : conn.Conn B E) =
          { self8 with owes := false } :=
        congrArg (fun x : conn.Conn B E => { x with owes := false }) hself8_id
      refine ⟨by rw [hbody], fun hcond => ?_⟩
      exfalso
      simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne] at hclr_ow
      rcases hcond with h1 | h2 | h3 | h4 | h5 | h6 | h7
      · rw [h1] at hclr_ow; cases hclr_ow.1.1.1.1.1.1
      · exact h2 (hf9_eq.2.mp hclr_ow.1.1.1.1.2)
      · exact h3 (hr9_eq.2.mp hclr_ow.1.1.1.2)
      · exact absurd (hka1_eq.2.mpr h4) (of_decide_eq_true hclr_ow.1.1.2)
      · exact h5 (hr10_eq.2.mp hclr_ow.1.2)
      · exact hclr_ow.2 h6
      · rw [h7] at hclr_ow; cases hclr_ow.1.1.1.1.1.2
    · obtain rfl := ok_inj htail
      rw [hself8_id]
      exact ⟨rfl, fun _ => rfl⟩
  obtain ⟨hc1_s8, hc1_ow⟩ := hc1_eq
  have hc1_inc : c1.incarnation = self8.incarnation := by rw [hc1_s8]
  have hc1_outer : c1 = { self6 with incarnation := c1.incarnation, owes := c1.owes } := by
    rw [hc1_s8, hs8_eq, hs7_out]
  have hc1_inc6 : c1.incarnation = { self6.incarnation with
      keep_alive_at := c1.incarnation.keep_alive_at,
      user_timeout_at := c1.incarnation.user_timeout_at,
      timers := c1.incarnation.timers } := by
    rw [hc1_inc, hs8_eq, hs7_inc]
  have hka_eq1 : c1.incarnation.keep_alive_at = self7.incarnation.keep_alive_at := by rw [hc1_inc, hs8_eq]
  have hut_eq1 : c1.incarnation.user_timeout_at = self7.incarnation.user_timeout_at := by rw [hc1_inc, hs8_eq]
  have hti_eq1 : c1.incarnation.timers.idle = self7.incarnation.timers.idle := by rw [hc1_inc, hs8_ti]
  have htp_eq1 : c1.incarnation.timers.persist = i27 := by rw [hc1_inc, hs8_tp, hs7_tp]
  have hsb_eq1 : c1.send_buffer = self6.send_buffer := by rw [hc1_outer]
  have hsnd_eq1 : c1.incarnation.send = self6.incarnation.send := by rw [hc1_inc6]
  have hrtt_eq1 : c1.incarnation.rtt = self6.incarnation.rtt := by rw [hc1_inc6]
  refine ⟨hc1_outer, hc1_inc6,
    by rw [hc1_inc, hs8_tr, hs7_tr],
    by rw [hc1_inc, hs8_ttw, hs7_ttw],
    by rw [hc1_inc, hs8_ta, hs7_ta],
    ?_, ?_, ?_, fun hw0 => by rw [hc1_inc]; exact hs8_tw hw0, ?_⟩
  · have hu1 : c1.send_buffer.len.val - (c1.incarnation.send.next.val - c1.incarnation.send.una.val) = u6.val := by
      rw [hsb_eq1, hsnd_eq1, hu6_val]
    have hpd : TcpLayerTopTimersEmitRow.persistDelay c1 = TcpLayerTopTimersEmitRow.persistDelay self6 := by
      unfold TcpLayerTopTimersEmitRow.persistDelay; rw [hrtt_eq1, hsnd_eq1]
    rw [hu1, hsnd_eq1, htp_eq1, hpd]
    exact ⟨hi27_f.1, hi27_f.2.1⟩
  · intro hoff
    obtain ⟨o1, o2, o3, _⟩ := g_ioff hoff
    exact ⟨hka_eq1.trans o1, hut_eq1.trans o2, hti_eq1.trans o3⟩
  · intro hon
    obtain ⟨n1, n2, n3, _⟩ := g_ion hon
    have hka_dl : keepAliveDeadline base7 = keepAliveDeadline c1 := by
      unfold keepAliveDeadline conn.Conn.state conn.Conn.keep_alive_ms conn.Conn.keep_alive_owed
        conn.Conn.send conn.Conn.keep_alive_from conn.Conn.probes_unanswered conn.Conn.rtt
      rw [hc1_outer, hc1_inc6]
    have hut_dl : userTimeoutDeadline base7 = userTimeoutDeadline c1 := by
      unfold userTimeoutDeadline conn.Conn.state conn.Conn.user_timeout_ms conn.Conn.probe_answered
        conn.Conn.send conn.Conn.outstanding_since conn.Conn.keep_alive_ms conn.Conn.probes_unanswered
        conn.Conn.last_heard conn.Conn.keep_alive_from conn.Conn.rtt
      rw [hc1_outer, hc1_inc6]
    exact ⟨hka_eq1 ▸ hka_dl ▸ n1, hut_eq1 ▸ hut_dl ▸ n2, by rw [hti_eq1, hka_eq1, hut_eq1]; exact n3⟩
  · intro hcond
    have hs8_ow : self8.owes = self6.owes := by rw [hs8_eq, hs7_out]
    rw [← hs8_ow]
    apply hc1_ow
    rcases hcond with h1 | h2 | h3 | h4 | h5 | h6 | h7
    · exact Or.inl (by rw [← hc1_inc]; exact h1)
    · exact Or.inr (Or.inl (by rw [← hc1_inc]; exact h2))
    · exact Or.inr (Or.inr (Or.inl (by rw [← hc1_inc]; exact h3)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by rw [← hc1_inc]; exact h4))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [hc1_s8] at h5; exact h5)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [← hc1_inc]; exact h6))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hmt_true (by
        rw [hsb_eq1, hsnd_eq1, ← hu6_val] at h7; exact h7)))))))

private abbrev SentTup (B E : Type) : Type :=
  conn.State × Bool × conn.Idle × conn.Resend × conn.KeepAlive × U32 ×
  U8 × Bool × U16 × U64 × U64 × conn.Ends × U64 × Usize × conn.Agreed ×
  U64 × U64 × U64 × U64 × U64 × U64 × conn.Sending ×
  conn.Receiving × congestion.Congestion × fictionet_core.rtt.Tcp × fictionet_core.rtt.TcpConfig ×
  conn.Opened × conn.Isn × U8 × conn.Answered ×
  U64 × U64 × U64 × U64 × U64 × Option fictionet_interface_datagrams.IcmpMessage ×
  conn.RetransLimits × conn.KarnRtt × conn.ChallengeLimit × conn.EcnState ×
  conn.SendCold × conn.RecvCold × conn.Cc × Bool × Option conn.RecoveryExit × conn.Settings ×
  Bool × Bool × U64 × conn.Bound × conn.Reset × U64 × conn.Reports × conn.ReopenState ×
  assemble.Runs E × ring.Ring B × ring.Ring B × assemble.Runs E × Bool

private def tupToConn {B E : Type} : SentTup B E → conn.Conn B E
  | (state, ackOwed, idle, resend, keepAliveOwed, tsRecent, coldMask, hasRxAckWindow,
    lastRxAckWindow, lastAckSent, lastSend, ends, txBaseSum, txMaxLen, agreed,
    retransmit, persist, timeWait, ack, idleTimer, wake, send,
    recv, congestion, rtt, rttConfig, opened, isn, probesUnanswered, probeAnswered,
    lastHeard, keepAliveFrom, outstandingSince, keepAliveAt, userTimeoutAt, softError,
    retrans, karn, challenge, ecn, sendCold, recvCold, cc, twAtFar, recoveryExit, settings,
    owes, changed, now, bound, reset, generation, reports, reopen, sacked, sendBuffer,
    recvBuffer, early, _) =>
    { incarnation := {
        state, ack_owed := ackOwed, idle, resend, keep_alive_owed := keepAliveOwed,
        ts_recent := tsRecent, cold_mask := coldMask, has_rx_ack_window := hasRxAckWindow,
        last_rx_ack_window := lastRxAckWindow, last_ack_sent := lastAckSent, last_send := lastSend,
        ends, tx_base_sum := txBaseSum, tx_max_len := txMaxLen, agreed,
        timers := { retransmit, persist, time_wait := timeWait, ack, idle := idleTimer, wake },
        send, recv, congestion, rtt, rtt_config := rttConfig, opened, isn,
        probes_unanswered := probesUnanswered, probe_answered := probeAnswered,
        last_heard := lastHeard, keep_alive_from := keepAliveFrom, outstanding_since := outstandingSince,
        keep_alive_at := keepAliveAt, user_timeout_at := userTimeoutAt, soft_error := softError,
        retrans, karn, challenge, ecn, send_cold := sendCold, recv_cold := recvCold, cc, tw_at_far := twAtFar },
      recovery_exit := recoveryExit, settings, owes, changed, now, bound, reset, generation, reports, reopen, sacked,
      send_buffer := sendBuffer, recv_buffer := recvBuffer, early }

private def tupTc {B E : Type} : SentTup B E → Bool
  | (_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
     _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, tc) => tc

private def sentTupStep {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (self5 : conn.Conn B E) (plan : output.Plan) (end1 prev_max now : U64) (tc_in : Bool)
    (b2 : Bool) :
    Result (SentTup B E) :=
  if ((plan.text > 0#u64) || ((end1 != plan.seq) &&
    ((self5.incarnation.timers.retransmit = seq.FAR) ||
    (prev_max = self5.incarnation.send.una)))) ||
    ((((((end1 != plan.seq) && (plan.seq = self5.incarnation.send.una)) &&
    (plan.seq < prev_max)) && (self5.incarnation.send.window
    > 0#u64)) && (¬ self5.incarnation.ecn.timer_hold)) && b2)
  then do
    let rto ← conn.Conn.rto_ms iR iM eR eM self5
    let (s4, b8, i27, r9, ka1, i28, i29, b9, i30, i31, i32, e1, i33, i34, a2,
      «at», i35, i36, i37, i38, i39, s5, r10, c2, t1, tc1, o2, i40, i41,
      a3, i42, i43, i44, i45, i46, o3, rl1, kr1, cl1, es1, sc1, rc1, c3, b10, rexB,
      s6, b11, b12, i47, b13, r11, i48, r12, rs1, r13, r14, r15, r16,
      timer_changed2) ←
      if plan.text > 0#u64 then do
        let i49 ← seq.max64 self5.incarnation.send_cold.largest_flight_segment plan.text
        let self6 ←
          if (self5.incarnation.cold_mask &&& (conn.COLD_TX ||| conn.COLD_IW ||| conn.COLD_LIMITED) != 0#u8) = true then
            output.Conn.sent_cold iR iM eR eM
              { self5 with incarnation := { self5.incarnation with send_cold := { self5.incarnation.send_cold with largest_flight_segment := i49 } } }
              plan prev_max end1 now
          else
            ok { self5 with incarnation := { self5.incarnation with send_cold := { self5.incarnation.send_cold with largest_flight_segment := i49 } } }
        let (i53, b14) ←
          if self6.incarnation.timers.persist != seq.FAR then ok (seq.FAR, true)
          else ok (self6.incarnation.timers.persist, tc_in)
        ok (self6.incarnation.state, self6.incarnation.ack_owed,
          self6.incarnation.idle, self6.incarnation.resend,
          self6.incarnation.keep_alive_owed, self6.incarnation.ts_recent,
          self6.incarnation.cold_mask, self6.incarnation.has_rx_ack_window,
          self6.incarnation.last_rx_ack_window, self6.incarnation.last_ack_sent,
          now, self6.incarnation.ends, self6.incarnation.tx_base_sum,
          self6.incarnation.tx_max_len, self6.incarnation.agreed,
          self6.incarnation.timers.retransmit, i53,
          self6.incarnation.timers.time_wait, self6.incarnation.timers.ack,
          self6.incarnation.timers.idle, self6.incarnation.timers.wake,
          self6.incarnation.send, self6.incarnation.recv,
          self6.incarnation.congestion, self6.incarnation.rtt,
          self6.incarnation.rtt_config, self6.incarnation.opened,
          self6.incarnation.isn, self6.incarnation.probes_unanswered,
          self6.incarnation.probe_answered, self6.incarnation.last_heard,
          self6.incarnation.keep_alive_from, self6.incarnation.outstanding_since,
          self6.incarnation.keep_alive_at, self6.incarnation.user_timeout_at,
          self6.incarnation.soft_error, self6.incarnation.retrans,
          self6.incarnation.karn, self6.incarnation.challenge,
          self6.incarnation.ecn, self6.incarnation.send_cold,
          self6.incarnation.recv_cold, self6.incarnation.cc,
          self6.incarnation.tw_at_far, self6.recovery_exit, self6.settings, self6.owes,
          self6.changed, self6.now, self6.bound, self6.reset,
          self6.generation, self6.reports, self6.reopen, self6.sacked,
          self6.send_buffer, self6.recv_buffer, self6.early, b14)
      else
        ok (self5.incarnation.state, self5.incarnation.ack_owed,
          self5.incarnation.idle, self5.incarnation.resend,
          self5.incarnation.keep_alive_owed, self5.incarnation.ts_recent,
          self5.incarnation.cold_mask, self5.incarnation.has_rx_ack_window,
          self5.incarnation.last_rx_ack_window, self5.incarnation.last_ack_sent,
          self5.incarnation.last_send, self5.incarnation.ends,
          self5.incarnation.tx_base_sum, self5.incarnation.tx_max_len,
          self5.incarnation.agreed, self5.incarnation.timers.retransmit,
          self5.incarnation.timers.persist, self5.incarnation.timers.time_wait,
          self5.incarnation.timers.ack, self5.incarnation.timers.idle,
          self5.incarnation.timers.wake, self5.incarnation.send,
          self5.incarnation.recv, self5.incarnation.congestion,
          self5.incarnation.rtt, self5.incarnation.rtt_config,
          self5.incarnation.opened, self5.incarnation.isn,
          self5.incarnation.probes_unanswered, self5.incarnation.probe_answered,
          self5.incarnation.last_heard, self5.incarnation.keep_alive_from,
          self5.incarnation.outstanding_since, self5.incarnation.keep_alive_at,
          self5.incarnation.user_timeout_at, self5.incarnation.soft_error,
          self5.incarnation.retrans, self5.incarnation.karn,
          self5.incarnation.challenge, self5.incarnation.ecn,
          self5.incarnation.send_cold, self5.incarnation.recv_cold,
          self5.incarnation.cc, self5.incarnation.tw_at_far, self5.recovery_exit, self5.settings,
          self5.owes, self5.changed, self5.now, self5.bound, self5.reset,
          self5.generation, self5.reports, self5.reopen, self5.sacked,
          self5.send_buffer, self5.recv_buffer, self5.early, tc_in)
    let (i49, rl2, es2, b14) ←
      if (end1 != plan.seq) && ((self5.incarnation.timers.retransmit = seq.FAR) ||
        (prev_max = self5.incarnation.send.una))
      then do
        let (fh, first_deferred) ← match rl1.first_handoff with
          | conn.FirstHandoff.None => ok (conn.FirstHandoff.None, false)
          | conn.FirstHandoff.Deferred => ok (conn.FirstHandoff.Deferred, true)
        let (i50, i51, fh1, b15, es3) ←
          if first_deferred then do
            let fh2 ← if end1 > prev_max then ok conn.FirstHandoff.None else ok fh
            ok (rl1.una_since, rl1.retransmissions, fh2, rl1.r1_advised, es1)
          else do
            let (i52, i53, b16) ←
              if («at» = seq.FAR) || es1.timer_hold then ok (now, 0#u8, false)
              else ok (rl1.una_since, rl1.retransmissions, rl1.r1_advised)
            ok (i52, i53, fh, b16, es1)
        let (es4, at1) ←
          if first_deferred then do
            let i52 ← if es3.timer_hold then ok «at» else ok (core.num.U64.saturating_add now rto)
            ok (es3, i52)
          else
            ok (es3, core.num.U64.saturating_add now rto)
        let (i52, b16) ←
          if ((«at» = seq.FAR) && (¬ es4.timer_hold)) || (at1 > «at») then ok (at1, true)
          else ok («at», timer_changed2)
        ok (i52, { rl1 with una_since := i50, retransmissions := i51, first_handoff := fh1, r1_advised := b15 }, es4, b16)
      else do
        let (i50, b15) ←
          if (((((end1 != plan.seq) && (plan.seq = self5.incarnation.send.una)) &&
            (plan.seq < prev_max)) && (self5.incarnation.send.window > 0#u64)) &&
            (¬ self5.incarnation.ecn.timer_hold)) && b2
          then
            if core.num.U64.saturating_add now rto > «at»
            then ok (core.num.U64.saturating_add now rto, true)
            else ok («at», timer_changed2)
          else ok («at», timer_changed2)
        ok (i50, rl1, es1, b15)
    ok (s4, b8, i27, r9, ka1, i28, i29, b9, i30, i31, i32, e1, i33, i34, a2,
      i49, i35, i36, i37, i38, i39, s5, r10, c2, t1, tc1, o2, i40, i41, a3,
      i42, i43, i44, i45, i46, o3, rl2, kr1, cl1, es2, sc1, rc1, c3, b10, rexB, s6,
      b11, b12, i47, b13, r11, i48, r12, rs1, r13, r14, r15, r16, b14)
  else
    ok (self5.incarnation.state, self5.incarnation.ack_owed,
      self5.incarnation.idle, self5.incarnation.resend,
      self5.incarnation.keep_alive_owed, self5.incarnation.ts_recent,
      self5.incarnation.cold_mask, self5.incarnation.has_rx_ack_window,
      self5.incarnation.last_rx_ack_window, self5.incarnation.last_ack_sent,
      self5.incarnation.last_send, self5.incarnation.ends,
      self5.incarnation.tx_base_sum, self5.incarnation.tx_max_len,
      self5.incarnation.agreed, self5.incarnation.timers.retransmit,
      self5.incarnation.timers.persist, self5.incarnation.timers.time_wait,
      self5.incarnation.timers.ack, self5.incarnation.timers.idle,
      self5.incarnation.timers.wake, self5.incarnation.send,
      self5.incarnation.recv, self5.incarnation.congestion,
      self5.incarnation.rtt, self5.incarnation.rtt_config,
      self5.incarnation.opened, self5.incarnation.isn,
      self5.incarnation.probes_unanswered, self5.incarnation.probe_answered,
      self5.incarnation.last_heard, self5.incarnation.keep_alive_from,
      self5.incarnation.outstanding_since, self5.incarnation.keep_alive_at,
      self5.incarnation.user_timeout_at, self5.incarnation.soft_error,
      self5.incarnation.retrans, self5.incarnation.karn,
      self5.incarnation.challenge, self5.incarnation.ecn,
      self5.incarnation.send_cold, self5.incarnation.recv_cold,
      self5.incarnation.cc, self5.incarnation.tw_at_far, self5.recovery_exit, self5.settings,
      self5.owes, self5.changed, self5.now, self5.bound, self5.reset,
      self5.generation, self5.reports, self5.reopen, self5.sacked,
      self5.send_buffer, self5.recv_buffer, self5.early, tc_in)

private theorem sentTupStep_preserves {B E : Type} {b2 : Bool}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (self5 : conn.Conn B E) (pl : output.Plan) (end1 prev_max now : U64) (tc0 : Bool)
    (hcms5 : ColdMaskSound self5)
    (tup : SentTup B E)
    (htup : sentTupStep iR iM eR eM self5 pl end1 prev_max now tc0 b2 = ok tup) :
    let cp := tupToConn tup
    let tc_out := tupTc tup
    ColdMaskSound cp ∧
    SentMidPres pl prev_max end1 now self5 cp ∧
    (tc_out = false → cp.incarnation.timers = self5.incarnation.timers ∧ tc0 = false) ∧
    (cp.incarnation.timers.persist = self5.incarnation.timers.persist ∧ pl.text = 0#u64 ∨
      cp.incarnation.timers.persist = seq.FAR) ∧
    (end1 = pl.seq → cp.incarnation.timers.retransmit = self5.incarnation.timers.retransmit) := by
  unfold sentTupStep at htup
  split at htup
  · obtain ⟨rto, _, htup⟩ := bind_ok_inv htup
    obtain ⟨t1, ht1, htup⟩ := bind_ok_inv htup
    have ht1_f :
        let s1 := tupToConn t1
        let tc1 := tupTc t1
        ColdMaskSound s1 ∧
        SentMidPres pl prev_max end1 now self5 s1 ∧
        (tc1 = false → s1.incarnation.timers = self5.incarnation.timers ∧ tc0 = false) ∧
        (s1.incarnation.timers.persist = self5.incarnation.timers.persist ∧ pl.text = 0#u64 ∨
          s1.incarnation.timers.persist = seq.FAR) ∧
        (end1 = pl.seq → s1.incarnation.timers.retransmit = self5.incarnation.timers.retransmit) := by
      split at ht1
      · obtain ⟨lfs, _, ht1⟩ := bind_ok_inv ht1
        obtain ⟨self6_t, hs6_t, ht1⟩ := bind_ok_inv ht1
        have cwrAfter := sent_text_cwr iR iM eR eM self5 self6_t pl prev_max end1 now lfs hcms5 hs6_t
        obtain ⟨⟨i53, b14_t⟩, hi53, ht1⟩ := bind_ok_inv ht1; simp only [uncurry_apply_pair] at ht1
        obtain rfl := ok_inj ht1
        have hi53_f : i53 = seq.FAR ∧ (b14_t = false → self6_t.incarnation.timers.persist = seq.FAR ∧ tc0 = false) := by
          split at hi53
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hi53); exact ⟨rfl, fun h => by cases h⟩
          · rename_i hf_p
            have hfp : self6_t.incarnation.timers.persist = seq.FAR := bne_eq_false_iff_eq.mp (Bool.eq_false_iff.mpr hf_p)
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hi53); exact ⟨hfp, fun h => ⟨hfp, h⟩⟩
        let self5_lfs : conn.Conn B E :=
          { self5 with incarnation := { self5.incarnation with send_cold := { self5.incarnation.send_cold with largest_flight_segment := lfs } } }
        have hcms5_lfs : ColdMaskSound self5_lfs := hcms5
        have hs6_f : SentColdPres now self5 self6_t := by
          split at hs6_t
          · exact sent_cold_preserves iR iM eR eM self5_lfs self6_t pl prev_max end1 now hcms5_lfs hs6_t
          · obtain rfl := ok_inj hs6_t
            exact ⟨hcms5, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
              rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, id, id, rfl⟩
        obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14, k15, k16, k17, k18,
          k19, k20, k21, k22, k23, k24, k25, k26, k27, k28, k29, k30, k31, k32, k33, coldHandoff⟩ := hs6_f
        dsimp only [tupToConn, tupTc, SentMidPres]
        refine ⟨k1,
          ⟨k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, fun ht => k12 ▸ ht, k12,
            congrArg conn.Timers.ack k13, congrArg conn.Timers.time_wait k13,
            congrArg conn.Timers.idle k13, congrArg conn.Timers.wake k13,
            k14, k16, k17, k18, k19, k20, k21, k22, k23, k24, k25, k26, k27, k28, k29, k30, k31,
            fun hu => by rw [k15]; exact hu, k32, k33, Or.inr coldHandoff, cwrAfter⟩,
          fun hb => ⟨by
            have ⟨hfp, _⟩ := hi53_f.2 hb
            change { self6_t.incarnation.timers with persist := i53 } = self5.incarnation.timers
            rw [hi53_f.1, ← hfp]; exact k13, (hi53_f.2 hb).2⟩,
          Or.inr hi53_f.1,
          fun _ => congrArg conn.Timers.retransmit k13⟩
      · rename_i htxt_ng
        obtain rfl := ok_inj ht1
        have h0v : (0#u64).val = 0 := rfl
        have htxt0 : pl.text = 0#u64 := UScalar.eq_of_val_eq (by
          have : ¬ 0 < pl.text.val := by simpa [TcpLayerTopTimersTickRow.uscalar_gt_iff, h0v] using htxt_ng
          rw [h0v]; omega)
        dsimp only [tupToConn, tupTc, SentMidPres]
        exact ⟨hcms5,
          ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, id, rfl,
            rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
            rfl, rfl, rfl, rfl, rfl, rfl, id, id, id, Or.inr rfl, by simp [sentCwrAfter, htxt0]⟩,
          fun hb => ⟨rfl, hb⟩, Or.inl ⟨rfl, htxt0⟩, fun _ => rfl⟩
    rcases t1 with ⟨s4, b8, i27, r9, ka1, i28, i29, b9, i30, i31, i32, e1, i33, i34, a2,
      at0, i35, i36, i37, i38, i39, s5, r10, c2, t1_, tc1, o2, i40, i41,
      a3, i42, i43, i44, i45, i46, o3, rl1, kr1, cl1, es1, sc1, rc1, c3, b10, rexB,
      s6, b11, b12, i47, b13, r11, i48, r12, rs1, r13, r14, r15, r16, timer_changed2⟩
    obtain ⟨hcms_1, hs_1, htc_1, hpers_1, hret_1⟩ := ht1_f
    obtain ⟨⟨i49, rl2, es2, b14⟩, hquad, htup⟩ := bind_ok_inv htup
    simp only [uncurry_apply_pair] at htup
    obtain rfl := ok_inj htup
    have hqf : es2 = es1 ∧
        rl2.r2_syn_ms = rl1.r2_syn_ms ∧
        rl2.probe_since = rl1.probe_since ∧
        (rl2.r1_advised = true → rl1.r1_advised = true) ∧
        (b14 = false → i49 = at0 ∧ timer_changed2 = false) ∧
        (rl1.una_since.val ≤ now.val → rl2.una_since.val ≤ now.val) ∧
        (end1 = pl.seq → i49 = at0) ∧
        (rl2.first_handoff = .None ∨ rl2.first_handoff = rl1.first_handoff) := by
      split at hquad
      · rename_i hcond_q
        obtain ⟨⟨fh, fd⟩, hhandoff, hquad⟩ := bind_ok_inv hquad
        simp only [uncurry_apply_pair] at hquad
        have fh_eq : fh = rl1.first_handoff := by
          cases old : rl1.first_handoff <;> rw [old] at hhandoff <;>
            exact (Prod.mk.inj (ok_inj hhandoff)).1.symm
        obtain ⟨⟨i50, i51, fh1, b15, es3⟩, h50, hquad⟩ := bind_ok_inv hquad; simp only [uncurry_apply_pair] at hquad
        have h50_f : es3 = es1 ∧ (b15 = true → rl1.r1_advised = true) ∧
            (rl1.una_since.val ≤ now.val → i50.val ≤ now.val) ∧
            (fh1 = .None ∨ fh1 = rl1.first_handoff) := by
          split at h50
          · obtain ⟨handoff, hnew, h50⟩ := bind_ok_inv h50
            have nextHandoff : handoff = .None ∨ handoff = rl1.first_handoff := by
              split at hnew
              · exact Or.inl (ok_inj hnew).symm
              · exact Or.inr ((ok_inj hnew).symm.trans fh_eq)
            obtain ⟨rfl, hp⟩ := Prod.mk.inj (ok_inj h50)
            obtain ⟨_, hp⟩ := Prod.mk.inj hp
            obtain ⟨component, hp⟩ := Prod.mk.inj hp
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
            exact ⟨rfl, id, id, component ▸ nextHandoff⟩
          · obtain ⟨⟨i52, i53, b16⟩, h52, h50⟩ := bind_ok_inv h50; simp only [uncurry_apply_pair] at h50
            obtain ⟨rfl, hp⟩ := Prod.mk.inj (ok_inj h50)
            obtain ⟨_, hp⟩ := Prod.mk.inj hp
            obtain ⟨component, hp⟩ := Prod.mk.inj hp
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
            have kept : fh1 = rl1.first_handoff := component.symm.trans fh_eq
            split at h52
            · obtain ⟨rfl, hp2⟩ := Prod.mk.inj (ok_inj h52); obtain ⟨_, rfl⟩ := Prod.mk.inj hp2
              exact ⟨rfl, (fun h => by cases h), fun _ => le_refl _, Or.inr kept⟩
            · obtain ⟨rfl, hp2⟩ := Prod.mk.inj (ok_inj h52); obtain ⟨_, rfl⟩ := Prod.mk.inj hp2
              exact ⟨rfl, id, id, Or.inr kept⟩
        obtain ⟨⟨es4, at1⟩, hat1, hquad⟩ := bind_ok_inv hquad; simp only [uncurry_apply_pair] at hquad
        have hes4 : es4 = es3 := by
          split at hat1
          · obtain ⟨_, _, hat1⟩ := bind_ok_inv hat1; exact (Prod.mk.inj (ok_inj hat1)).1.symm
          · exact (Prod.mk.inj (ok_inj hat1)).1.symm
        obtain ⟨⟨i52, b16⟩, hi52, hquad⟩ := bind_ok_inv hquad; simp only [uncurry_apply_pair] at hquad
        obtain ⟨rfl, hp⟩ := Prod.mk.inj (ok_inj hquad)
        obtain ⟨hrl2, hp⟩ := Prod.mk.inj hp; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
        rw [← hrl2]
        have hi52_f : b16 = false → i52 = at0 ∧ timer_changed2 = false := by
          split at hi52
          · obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj hi52); intro hc; cases hc
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hi52); intro h; exact ⟨rfl, h⟩
        exact ⟨hes4.trans h50_f.1, rfl, rfl, h50_f.2.1, hi52_f, h50_f.2.2.1,
          (fun he => by simp [he] at hcond_q), h50_f.2.2.2⟩
      · -- no first rearm: the fast-retransmit rearm (N14) or the old deadline
        obtain ⟨⟨i50, b15⟩, hfast, hquad⟩ := bind_ok_inv hquad
        simp only [uncurry_apply_pair] at hquad
        obtain ⟨hi49, hp⟩ := Prod.mk.inj (ok_inj hquad)
        obtain ⟨hrl2, hp⟩ := Prod.mk.inj hp
        obtain ⟨hes2, hb14⟩ := Prod.mk.inj hp
        subst hi49 hb14
        have hfast_f : (b15 = false → i50 = at0 ∧ timer_changed2 = false) ∧ (end1 = pl.seq → i50 = at0) := by
          split at hfast
          · rename_i hcond_f
            refine ⟨?_, fun he => by simp [he] at hcond_f⟩
            split at hfast
            · obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj hfast); intro hc; cases hc
            · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hfast); intro h; exact ⟨rfl, h⟩
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hfast)
            exact ⟨fun h => ⟨rfl, h⟩, fun _ => rfl⟩
        exact ⟨hes2.symm, congrArg conn.RetransLimits.r2_syn_ms hrl2.symm,
          congrArg conn.RetransLimits.probe_since hrl2.symm,
          fun h => by rw [← hrl2] at h; exact h,
          hfast_f.1,
          fun h => by rw [← hrl2]; exact h,
          hfast_f.2, Or.inr (congrArg conn.RetransLimits.first_handoff hrl2.symm)⟩
    obtain ⟨hes2, hr2s, hps, hr1_imp, hb14, huna_le, hret_emp, rearmHandoff⟩ := hqf
    dsimp only [tupToConn, tupTc, SentMidPres] at hcms_1 hs_1 htc_1 hpers_1 hret_1 ⊢
    rcases hs_1 with ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11_le, g11_kp, g12, g13, g14, g15, g16,
      g17, g18, g19, g20, g21, g22, g23, g24, g25, g26, g27, g28, g29, g30, g31, g32, g33, g34, g35, midHandoff, midCwr⟩
    refine ⟨?_,
      ⟨g1, g2, g3, g4, g5, g6, g7, g8, by rw [hes2]; exact g9, by rw [hes2]; exact g10,
        fun ht => g11_le (by rw [← hes2]; exact ht), by rw [hes2]; exact g11_kp,
        g12, g13, g14, g15, hr2s.trans g16,
        g17, g18, g19, g20, g21, g22, g23, g24, g25, g26, g27, g28, g29, g30, g31, g32,
        fun hu => huna_le (g33 hu), fun hp => by rw [hps]; exact g34 hp, g35,
        by
          rcases rearmHandoff with cleared | kept
          · exact Or.inl cleared
          · rw [kept]
            exact midHandoff,
        by rw [hes2]; exact midCwr⟩,
      fun h => ⟨by
        have ⟨hre, htb⟩ := hb14 h
        have ht0 := (htc_1 htb).1
        rw [hre]; exact ht0, (htc_1 (hb14 h).2).2⟩,
      hpers_1,
      fun he => (hret_emp he).trans (hret_1 he)⟩
    refine ⟨fun hct => hcms_1.1 ?_, fun hcr => hcms_1.2 ?_⟩
    · unfold coldTx at hct ⊢
      dsimp only [conn.Conn.send_cold, conn.Conn.congestion, conn.Conn.retrans,
        conn.Conn.ecn, conn.Conn.agreed, conn.Conn.recv_cold] at hct ⊢
      rw [← hes2]; exact hct
    · unfold coldRx at hcr ⊢
      dsimp only [conn.Conn.send_cold, conn.Conn.congestion, conn.Conn.retrans,
        conn.Conn.ecn, conn.Conn.agreed, conn.Conn.recv_cold] at hcr ⊢
      rw [hes2] at hcr
      cases hr1 : rl2.r1_advised with
      | true => rw [hr1_imp hr1]; simp only [Bool.true_or, Bool.or_true]
      | false =>
        rw [hr1] at hcr
        cases hr10 : rl1.r1_advised
        · simpa only [Bool.false_or, Bool.or_false] using hcr
        · simp only [Bool.true_or, Bool.or_true]
  · rename_i hno_arm
    obtain rfl := ok_inj htup
    have h0v : (0#u64).val = 0 := rfl
    have htxt0 : pl.text = 0#u64 := UScalar.eq_of_val_eq (by
      have h1 : ¬ (pl.text > 0#u64) := fun hg => hno_arm (by simp [hg])
      have : ¬ 0 < pl.text.val := by simpa [TcpLayerTopTimersTickRow.uscalar_gt_iff, h0v] using h1
      rw [h0v]; omega)
    dsimp only [tupToConn, tupTc, SentMidPres]
    exact ⟨hcms5,
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, id, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, id, id, id, Or.inr rfl, by simp [sentCwrAfter, htxt0]⟩,
      fun hb => ⟨rfl, hb⟩, Or.inl ⟨rfl, htxt0⟩, fun _ => rfl⟩

/-- **Complete post-state readback of `output.Conn.sent`** on a prepared row. -/
theorem sent_post_spec {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful bR bM) (_lwE : PoolProofs.Lawful eR eM)
    (c c1 : conn.Conn B E) (b : output.Built) (len : Usize) (now : U64)
    (ready : PreparedRowReady bR bM eR eM c b len)
    (hcms : ColdMaskSound c)
    (hwf_rb : RingWf lwB c.recv_buffer)
    (hrx_sh : c.incarnation.agreed.receive_shift.val ≤ 14)
    (hedge_room : c.incarnation.recv.edge.val - c.incarnation.recv.next.val ≤
      (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (hedge_1g : c.incarnation.recv.edge.val - c.incarnation.recv.next.val ≤ 1073741824)
    (hedge_sh : c.incarnation.recv.edge.val - c.incarnation.recv.next.val ≤
      65535 * 2 ^ c.incarnation.agreed.receive_shift.val)
    (hnxt_le : c.incarnation.recv.next.val ≤ c.incarnation.recv.edge.val)
    (hedge_lt : c.incarnation.recv.edge.val < seq.LIMIT.val - 1)
    (hka_off : c.settings.keep_alive_ms = seq.FAR → c.incarnation.keep_alive_owed = conn.KeepAlive.No)
    (hspan_txt : TcpLayerSegmentFin.PlanTextSpan c b.plan)
    (hrun : output.Conn.sent bR bM eR eM c b now = ok c1) :
    ∃ end1 : U64, SentCursor c b.plan c1 end1 ∧ SentPost lwB c c1 b now end1 := by
  obtain ⟨end0, hcur⟩ := sent_cursor bR bM eR eM now c c1 b hrun
  refine ⟨end0, hcur, ?_⟩
  -- Walk `output.Conn.sent` cleanly once, tracking every field in `SentPost`.
  have hlim_val : seq.LIMIT.val = 4611686018427387904 := by unfold seq.LIMIT; rfl
  have hu64_max : U64.max = 18446744073709551615 := by simp [U64.max, UScalar.max, U64.numBits]
  have hfar_val : seq.FAR.val = 18446744073709551615 := TcpLayerTopTimersTickRow.seq_FAR_nat
  obtain ⟨_, htot_le, hmax_le, _, _⟩ :=
    build_header_and_len bR bM eR eM c b.plan b ready.cold_tx_sound ready.tx_ok ready.built_ok
  have htxt65 : b.plan.text.val ≤ 65535 := by
    by_cases h0 : b.plan.text.val = 0
    · omega
    · have hp := Nat.pos_of_ne_zero h0
      have htv : (UScalar.cast .Usize b.plan.text).val = b.plan.text.val := by
        rw [UScalar.cast_val_eq]
        have h1 := (hspan_txt hp).1
        have h2 := (hspan_txt hp).2.1
        have h3 := c.send_buffer.len.hBounds
        exact Nat.mod_eq_of_lt (by omega)
      omega
  have hseq_le : b.plan.seq.val ≤ c.incarnation.send.max.val := ready.plan_facts.seq_le_max
  have hmax_lt : c.incarnation.send.max.val < seq.LIMIT.val := ready.max_lt
  have h := hrun
  unfold output.Conn.sent at h
  -- Step 1: resent / resend_waits
  obtain ⟨⟨r0, b0⟩, hr0, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
  have hr0_eq : r0 = c.incarnation.resend := by
    cases hres : c.incarnation.resend <;> simp only [hres] at hr0 <;>
      exact (Prod.mk.inj (ok_inj hr0)).1.symm
  obtain ⟨⟨self1, plan1⟩, hs1, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
  have hs1_f : plan1 = b.plan ∧ ColdMaskSound self1 ∧
      self1.incarnation.state = c.incarnation.state ∧
      self1.incarnation.send = c.incarnation.send ∧
      self1.incarnation.recv = c.incarnation.recv ∧
      self1.incarnation.agreed = c.incarnation.agreed ∧
      self1.incarnation.congestion = c.incarnation.congestion ∧
      self1.incarnation.cc = c.incarnation.cc ∧
      self1.incarnation.ecn = c.incarnation.ecn ∧
      self1.incarnation.rtt = c.incarnation.rtt ∧
      self1.incarnation.timers = c.incarnation.timers ∧
      self1.incarnation.retrans = c.incarnation.retrans ∧
      self1.incarnation.idle = c.incarnation.idle ∧
      self1.incarnation.ack_owed = c.incarnation.ack_owed ∧
      self1.incarnation.last_ack_sent = c.incarnation.last_ack_sent ∧
      self1.incarnation.keep_alive_owed = c.incarnation.keep_alive_owed ∧
      self1.incarnation.probes_unanswered = c.incarnation.probes_unanswered ∧
      self1.incarnation.probe_answered = c.incarnation.probe_answered ∧
      self1.incarnation.keep_alive_from = c.incarnation.keep_alive_from ∧
      self1.incarnation.outstanding_since = c.incarnation.outstanding_since ∧
      self1.incarnation.keep_alive_at = c.incarnation.keep_alive_at ∧
      self1.incarnation.user_timeout_at = c.incarnation.user_timeout_at ∧
      self1.incarnation.send_cold.ts_offset = c.incarnation.send_cold.ts_offset ∧
      self1.incarnation.send_cold.path_mss = c.incarnation.send_cold.path_mss ∧
      self1.settings = c.settings ∧
      self1.owes = c.owes ∧
      self1.reset = c.reset ∧
      self1.reopen = c.reopen ∧
      self1.send_buffer = c.send_buffer ∧
      self1.recv_buffer = c.recv_buffer := by
    have hcr : ({ c with incarnation := { c.incarnation with resend := r0 } } : conn.Conn B E) = c := by
      subst hr0_eq; rfl
    have hres_f : ∀ c0, output.Conn.resent bR bM eR eM c b.plan.seq b.plan.text c.incarnation.send.max = ok c0 →
        ColdMaskSound c0 ∧ c0.incarnation.state = c.incarnation.state ∧ c0.incarnation.send = c.incarnation.send ∧
        c0.incarnation.recv = c.incarnation.recv ∧ c0.incarnation.agreed = c.incarnation.agreed ∧
        c0.incarnation.congestion = c.incarnation.congestion ∧ c0.incarnation.cc = c.incarnation.cc ∧
        c0.incarnation.ecn = c.incarnation.ecn ∧ c0.incarnation.rtt = c.incarnation.rtt ∧
        c0.incarnation.timers = c.incarnation.timers ∧ c0.incarnation.retrans = c.incarnation.retrans ∧
        c0.incarnation.idle = c.incarnation.idle ∧ c0.incarnation.ack_owed = c.incarnation.ack_owed ∧
        c0.incarnation.last_ack_sent = c.incarnation.last_ack_sent ∧
        c0.incarnation.keep_alive_owed = c.incarnation.keep_alive_owed ∧
        c0.incarnation.probes_unanswered = c.incarnation.probes_unanswered ∧
        c0.incarnation.probe_answered = c.incarnation.probe_answered ∧
        c0.incarnation.keep_alive_from = c.incarnation.keep_alive_from ∧
        c0.incarnation.outstanding_since = c.incarnation.outstanding_since ∧
        c0.incarnation.keep_alive_at = c.incarnation.keep_alive_at ∧
        c0.incarnation.user_timeout_at = c.incarnation.user_timeout_at ∧
        c0.incarnation.send_cold.ts_offset = c.incarnation.send_cold.ts_offset ∧
        c0.incarnation.send_cold.path_mss = c.incarnation.send_cold.path_mss ∧
        c0.settings = c.settings ∧ c0.owes = c.owes ∧ c0.reset = c.reset ∧
        c0.reopen = c.reopen ∧ c0.send_buffer = c.send_buffer ∧ c0.recv_buffer = c.recv_buffer := by
      intro c0 hc0
      obtain ⟨c0', hc0', h1, h2⟩ := TcpLayerTopTimersEmitSent.resent_spec bR bM eR eM c
        b.plan.seq b.plan.text c.incarnation.send.max (fun _ _ => by omega)
      obtain rfl := ok_inj (hc0'.symm.trans hc0)
      by_cases hsk : c.incarnation.send.max.val ≤ b.plan.seq.val ∨ b.plan.text = 0#u64
      · rw [h1 hsk]; exact ⟨hcms, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · have hnsk : b.plan.seq.val < c.incarnation.send.max.val ∧ b.plan.text ≠ 0#u64 :=
          ⟨by omega, fun he => hsk (Or.inr he)⟩
        obtain ⟨_, _, _, _, hrf, hrnf⟩ := h2 hnsk
        by_cases hf : c.incarnation.resend = .First
        · rw [hrf hf]; exact ⟨hcms, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
            rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        · rw [hrnf hf]; exact ⟨hcms, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
            rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    rw [hcr] at hs1
    split at hs1
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hs1)
      exact ⟨rfl, hcms, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · obtain ⟨c0, hc0, hs1⟩ := bind_ok_inv hs1
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hs1)
      split at hc0
      · exact ⟨rfl, hres_f c0 hc0⟩
      · obtain ⟨w, _, hc0⟩ := bind_ok_inv hc0
        split at hc0
        · obtain rfl := ok_inj hc0
          exact ⟨rfl, hcms, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
            rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        · exact ⟨rfl, hres_f c0 hc0⟩
  obtain ⟨rfl, hcms1, hs1_st, hs1_snd, hs1_rcv, hs1_ag, hs1_cg, hs1_cc, hs1_ecn, hs1_rtt,
    hs1_tm, hs1_ret, hs1_idl, hs1_ao, hs1_las, hs1_kao, hs1_pu, hs1_pa, hs1_kaf, hs1_os,
    hs1_kaa, hs1_uta, hs1_tso, hs1_pm, hs1_set, hs1_ow, hs1_rst, hs1_reop, hs1_sb, hs1_rb⟩ := hs1_f
  simp only [lift, bind_ok] at h
  -- Step 2: idle_on + idle_sent
  obtain ⟨idle, hidle_on, h⟩ := bind_ok_inv h
  have hidle_iff : idle = (match c.incarnation.idle with | .On => true | .Off => false) := by
    unfold alive.Conn.idle_on at hidle_on
    rw [hs1_idl] at hidle_on
    cases hi : c.incarnation.idle <;> rw [hi] at hidle_on <;> exact (ok_inj hidle_on).symm
  obtain ⟨self2, hs2, h⟩ := bind_ok_inv h
  have hs2_f : ColdMaskSound self2 ∧
      self2.incarnation.state = c.incarnation.state ∧
      self2.incarnation.send = c.incarnation.send ∧
      self2.incarnation.recv = c.incarnation.recv ∧
      self2.incarnation.agreed = c.incarnation.agreed ∧
      self2.incarnation.congestion = c.incarnation.congestion ∧
      self2.incarnation.cc = c.incarnation.cc ∧
      self2.incarnation.ecn = c.incarnation.ecn ∧
      self2.incarnation.rtt = c.incarnation.rtt ∧
      self2.incarnation.timers = c.incarnation.timers ∧
      self2.incarnation.retrans = c.incarnation.retrans ∧
      self2.incarnation.idle = c.incarnation.idle ∧
      self2.incarnation.ack_owed = c.incarnation.ack_owed ∧
      self2.incarnation.last_ack_sent = c.incarnation.last_ack_sent ∧
      self2.incarnation.probe_answered = c.incarnation.probe_answered ∧
      self2.incarnation.keep_alive_at = c.incarnation.keep_alive_at ∧
      self2.incarnation.user_timeout_at = c.incarnation.user_timeout_at ∧
      self2.incarnation.send_cold.ts_offset = c.incarnation.send_cold.ts_offset ∧
      self2.incarnation.send_cold.path_mss = c.incarnation.send_cold.path_mss ∧
      self2.settings = c.settings ∧
      self2.owes = c.owes ∧
      self2.reset = c.reset ∧
      self2.reopen = c.reopen ∧
      self2.send_buffer = c.send_buffer ∧
      self2.recv_buffer = c.recv_buffer ∧
      (c.incarnation.idle = .Off →
        self2.incarnation.keep_alive_owed = c.incarnation.keep_alive_owed ∧
        self2.incarnation.keep_alive_from = c.incarnation.keep_alive_from ∧
        self2.incarnation.outstanding_since = c.incarnation.outstanding_since) ∧
      (self2.incarnation.keep_alive_from = c.incarnation.keep_alive_from ∨ self2.incarnation.keep_alive_from = now) ∧
      (self2.incarnation.outstanding_since = c.incarnation.outstanding_since ∨ self2.incarnation.outstanding_since = now) ∧
      (c.settings.keep_alive_ms = seq.FAR → self2.incarnation.keep_alive_owed = conn.KeepAlive.No) ∧
      (c.incarnation.keep_alive_owed = conn.KeepAlive.No → self2.incarnation.keep_alive_owed = conn.KeepAlive.No) ∧
      (self2.incarnation.probes_unanswered =
        match c.incarnation.idle with
        | .On =>
          if b.plan.seq.val < c.incarnation.send.next.val ∧ b.plan.text = 0#u64 ∧
              (b.plan.flags &&& arrive.FIN) = 0#u8 then
            core.num.U8.saturating_add c.incarnation.probes_unanswered 1#u8
          else c.incarnation.probes_unanswered
        | .Off => c.incarnation.probes_unanswered) ∧
      self2.incarnation.keep_alive_from =
        match c.incarnation.idle with
        | .On =>
          if b.plan.seq.val < c.incarnation.send.next.val ∧ b.plan.text = 0#u64 ∧
              (b.plan.flags &&& arrive.FIN) = 0#u8 then now
          else c.incarnation.keep_alive_from
        | .Off => c.incarnation.keep_alive_from := by
    cases idle with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hs2
      obtain rfl := ok_inj hs2
      refine ⟨hcms1, hs1_st, hs1_snd, hs1_rcv, hs1_ag, hs1_cg, hs1_cc, hs1_ecn, hs1_rtt, hs1_tm,
        hs1_ret, hs1_idl, hs1_ao, hs1_las, hs1_pa, hs1_kaa, hs1_uta, hs1_tso, hs1_pm, hs1_set,
        hs1_ow, hs1_rst, hs1_reop, hs1_sb, hs1_rb,
        fun _ => ⟨hs1_kao, hs1_kaf, hs1_os⟩,
        Or.inl hs1_kaf, Or.inl hs1_os, fun hfar => hs1_kao.trans (hka_off hfar), fun hno => hs1_kao.trans hno, ?_⟩
      have off : c.incarnation.idle = .Off := by
        cases mode : c.incarnation.idle
        · rfl
        · rw [mode] at hidle_iff
          cases hidle_iff
      exact ⟨by rwa [off], by rw [off]; exact hs1_kaf⟩
    | true =>
      simp only [↓reduceIte, TcpLayerTopTimersEmitSent.idle_sent_spec] at hs2
      obtain rfl := ok_inj hs2
      refine ⟨⟨fun hct => hcms1.1 hct, fun hcr => hcms1.2 hcr⟩, hs1_st, hs1_snd, hs1_rcv, hs1_ag,
        hs1_cg, hs1_cc, hs1_ecn, hs1_rtt, hs1_tm, hs1_ret, hs1_idl, hs1_ao, hs1_las, hs1_pa,
        hs1_kaa, hs1_uta, hs1_tso, hs1_pm, hs1_set, hs1_ow, hs1_rst, hs1_reop, hs1_sb, hs1_rb,
        (fun hoff => by rw [hoff] at hidle_iff; cases hidle_iff), ?_, ?_, ?_, ?_, ?_⟩
      · dsimp only; split; exact Or.inr rfl; exact Or.inl hs1_kaf
      · dsimp only; split; exact Or.inr rfl; exact Or.inl hs1_os
      · intro hfar; dsimp only; split; rfl; exact hs1_kao.trans (hka_off hfar)
      · intro hno; dsimp only; split; rfl; exact hs1_kao.trans hno
      · have on : c.incarnation.idle = .On := by
          cases mode : c.incarnation.idle
          · rw [mode] at hidle_iff
            cases hidle_iff
          · rfl
        refine ⟨?_, ?_⟩
        · dsimp only
          simp only [on, hs1_snd, hs1_pu, decide_eq_true_eq]
        · dsimp only
          simp only [on, hs1_snd, hs1_kaf, decide_eq_true_eq]
  obtain ⟨hcms2, hs2_st, hs2_snd, hs2_rcv, hs2_ag, hs2_cg, hs2_cc, hs2_ecn, hs2_rtt, hs2_tm,
    hs2_ret, hs2_idl, hs2_ao, hs2_las, hs2_pa, hs2_kaa, hs2_uta, hs2_tso, hs2_pm, hs2_set,
    hs2_ow, hs2_rst, hs2_reop, hs2_sb, hs2_rb, hs2_ioff, hs2_kaf, hs2_os, hs2_ka_far, hs2_ka_no, hs2_pu, hs2_kafe⟩ := hs2_f
  -- Step 3: end1 + after_fin_sent
  set syn_fin : U8 := b.plan.flags &&& (arrive.SYN ||| arrive.FIN)
  obtain ⟨⟨self3, end1⟩, hs3, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
  have hend1_eq : end1 = end0 := by
    apply UScalar.eq_of_val_eq
    rw [hcur.end_val]
    have hfb : ∀ b : Bool, (core.convert.num.FromU64Bool.from b).val = if b = true then 1 else 0 := by
      intro b; cases b <;> rfl
    split at hs3
    · rename_i hsf0
      obtain ⟨e, he, hs3⟩ := bind_ok_inv hs3
      obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj hs3)
      have hv := add_ok b.plan.seq b.plan.text e he
      have hs0 : ((syn_fin &&& arrive.SYN) != 0#u8) = false := by rw [hsf0]; unfold arrive.SYN; decide
      have hf0 : ((syn_fin &&& arrive.FIN) != 0#u8) = false := by rw [hsf0]; unfold arrive.FIN; decide
      change e.val = b.plan.seq.val + b.plan.text.val +
        (if ((syn_fin &&& arrive.SYN) != 0#u8) = true then 1 else 0) +
        (if ((syn_fin &&& arrive.FIN) != 0#u8) = true then 1 else 0)
      rw [hs0, hf0, hv]; simp
    · obtain ⟨_, _, hs3⟩ := bind_ok_inv hs3
      obtain ⟨e1, he1, hs3⟩ := bind_ok_inv hs3
      obtain ⟨e2, he2, hs3⟩ := bind_ok_inv hs3
      obtain ⟨e3, he3, hs3⟩ := bind_ok_inv hs3
      obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj hs3)
      have hv1 := add_ok b.plan.seq b.plan.text e1 he1
      have hv2 := add_ok e1 _ e2 he2
      have hv3 := add_ok e2 _ e3 he3
      rw [hv3, hv2, hv1, hfb, hfb]
  have hs3_f : ColdMaskSound self3 ∧
      self3.incarnation.send.fin =
        (if ((syn_fin &&& arrive.FIN) != 0#u8) then
          conn.Fin.Sent (UScalar.mk (BitVec.ofNat 64 (b.plan.seq.val + b.plan.text.val)))
        else c.incarnation.send.fin) ∧
      self3.incarnation.state =
        (if ((syn_fin &&& arrive.FIN) != 0#u8) then
          match c.incarnation.state with
          | .SynReceived | .Established => .FinWait1
          | .CloseWait => .LastAck
          | s => s
        else c.incarnation.state) ∧
      self3.reopen =
        (if ((syn_fin &&& arrive.FIN) != 0#u8) then
          match c.incarnation.state with
          | .SynReceived => if c.reopen.from_tw then { c.reopen with saved := none, from_tw := false } else c.reopen
          | _ => c.reopen
        else c.reopen) ∧
      self3.incarnation.send.iss = c.incarnation.send.iss ∧
      self3.incarnation.send.una = c.incarnation.send.una ∧
      self3.incarnation.send.next = c.incarnation.send.next ∧
      self3.incarnation.send.max = c.incarnation.send.max ∧
      self3.incarnation.send.window = c.incarnation.send.window ∧
      self3.incarnation.recv = c.incarnation.recv ∧
      self3.incarnation.agreed = c.incarnation.agreed ∧
      self3.incarnation.congestion = c.incarnation.congestion ∧
      self3.incarnation.cc = c.incarnation.cc ∧
      self3.incarnation.ecn = c.incarnation.ecn ∧
      self3.incarnation.rtt = c.incarnation.rtt ∧
      self3.incarnation.timers = c.incarnation.timers ∧
      self3.incarnation.retrans = c.incarnation.retrans ∧
      self3.incarnation.idle = c.incarnation.idle ∧
      self3.incarnation.ack_owed = c.incarnation.ack_owed ∧
      self3.incarnation.last_ack_sent = c.incarnation.last_ack_sent ∧
      self3.incarnation.probe_answered = c.incarnation.probe_answered ∧
      self3.incarnation.keep_alive_owed = self2.incarnation.keep_alive_owed ∧
      self3.incarnation.probes_unanswered = self2.incarnation.probes_unanswered ∧
      self3.incarnation.keep_alive_from = self2.incarnation.keep_alive_from ∧
      self3.incarnation.outstanding_since = self2.incarnation.outstanding_since ∧
      self3.incarnation.keep_alive_at = c.incarnation.keep_alive_at ∧
      self3.incarnation.user_timeout_at = c.incarnation.user_timeout_at ∧
      self3.incarnation.send_cold.ts_offset = c.incarnation.send_cold.ts_offset ∧
      self3.incarnation.send_cold.path_mss = c.incarnation.send_cold.path_mss ∧
      self3.settings = c.settings ∧
      self3.owes = c.owes ∧
      self3.reset = c.reset ∧
      self3.send_buffer = c.send_buffer ∧
      self3.recv_buffer = c.recv_buffer := by
    split at hs3
    · rename_i hsf0
      obtain ⟨_, _, hs3⟩ := bind_ok_inv hs3
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hs3)
      have hfb : ((syn_fin &&& arrive.FIN) != 0#u8) = false := by
        rw [hsf0]; unfold arrive.FIN; decide
      simp only [hfb, Bool.false_eq_true, ↓reduceIte]
      exact ⟨hcms2, by rw [hs2_snd], hs2_st, hs2_reop, by rw [hs2_snd], by rw [hs2_snd],
        by rw [hs2_snd], by rw [hs2_snd], by rw [hs2_snd], hs2_rcv, hs2_ag, hs2_cg, hs2_cc,
        hs2_ecn, hs2_rtt, hs2_tm, hs2_ret, hs2_idl, hs2_ao, hs2_las, hs2_pa, trivial, trivial, trivial, trivial,
        hs2_kaa, hs2_uta, hs2_tso, hs2_pm, hs2_set, hs2_ow, hs2_rst, hs2_sb, hs2_rb⟩
    · obtain ⟨self4, hs4, hs3⟩ := bind_ok_inv hs3
      obtain ⟨_, _, hs3⟩ := bind_ok_inv hs3
      obtain ⟨_, _, hs3⟩ := bind_ok_inv hs3
      obtain ⟨_, _, hs3⟩ := bind_ok_inv hs3
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hs3)
      by_cases hfin : ((syn_fin &&& arrive.FIN) != 0#u8) = true
      · have hfu : (core.convert.num.FromU64Bool.from ((syn_fin &&& arrive.FIN) != 0#u8) != 0#u64) = true := by
          rw [hfin]; decide
        simp only [hfin, hfu, ↓reduceIte] at hs4 ⊢
        obtain ⟨i3, hi3, hs4⟩ := bind_ok_inv hs4
        have hi3_eq : i3 = UScalar.mk (ty := .U64) (BitVec.ofNat 64 (b.plan.seq.val + b.plan.text.val)) := by
          apply UScalar.eq_of_val_eq
          have hv : i3.val = b.plan.seq.val + b.plan.text.val := add_ok b.plan.seq b.plan.text i3 hi3
          have hlt : b.plan.seq.val + b.plan.text.val < 2 ^ 64 := by
            have := i3.hBounds; simp [UScalarTy.numBits] at this; omega
          change i3.val = (BitVec.ofNat 64 (b.plan.seq.val + b.plan.text.val)).toNat
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
          exact hv
        rw [TcpLayerTopTimersEmitSent.after_fin_sent_spec] at hs4
        obtain rfl := ok_inj hs4
        refine ⟨?_, by dsimp only; rw [hi3_eq],
          by dsimp only; rw [hs2_st]; cases c.incarnation.state <;> rfl,
          by dsimp only; rw [hs2_st, hs2_reop]; cases c.incarnation.state <;> rfl,
          by dsimp only; rw [hs2_snd], by dsimp only; rw [hs2_snd], by dsimp only; rw [hs2_snd],
          by dsimp only; rw [hs2_snd], by dsimp only; rw [hs2_snd], hs2_rcv, hs2_ag, hs2_cg, hs2_cc,
          hs2_ecn, hs2_rtt, hs2_tm, hs2_ret, hs2_idl, hs2_ao, hs2_las, hs2_pa, rfl, rfl, rfl, rfl,
          hs2_kaa, hs2_uta, hs2_tso, hs2_pm, hs2_set, hs2_ow, hs2_rst, hs2_sb, hs2_rb⟩
        constructor
        · intro hct; apply hcms2.1
          unfold coldTx conn.Conn.state at hct ⊢
          dsimp only at hct ⊢
          cases hst : self2.incarnation.state <;> simp only [hst] at hct ⊢ <;> exact hct
        · intro hcr; apply hcms2.2
          cases htw : self2.reopen.from_tw
          · unfold coldRx at hcr ⊢; dsimp only at hcr ⊢
            cases hst : self2.incarnation.state <;> simp only [hst, htw, Bool.false_eq_true, ↓reduceIte] at hcr ⊢ <;> exact hcr
          · unfold coldRx; simp [htw]
      · have hff : ((syn_fin &&& arrive.FIN) != 0#u8) = false := Bool.eq_false_iff.mpr hfin
        have hfu : (core.convert.num.FromU64Bool.from ((syn_fin &&& arrive.FIN) != 0#u8) != 0#u64) = false := by
          rw [hff]; decide
        simp only [hff, hfu, Bool.false_eq_true, ↓reduceIte] at hs4 ⊢
        obtain rfl := ok_inj hs4
        exact ⟨hcms2, by rw [hs2_snd], hs2_st, hs2_reop, by rw [hs2_snd], by rw [hs2_snd],
          by rw [hs2_snd], by rw [hs2_snd], by rw [hs2_snd], hs2_rcv, hs2_ag, hs2_cg, hs2_cc,
          hs2_ecn, hs2_rtt, hs2_tm, hs2_ret, hs2_idl, hs2_ao, hs2_las, hs2_pa, rfl, rfl, rfl, rfl,
          hs2_kaa, hs2_uta, hs2_tso, hs2_pm, hs2_set, hs2_ow, hs2_rst, hs2_sb, hs2_rb⟩
  obtain ⟨hcms3, hs3_fin, hs3_st, hs3_reop, hs3_iss, hs3_una, hs3_nxt, hs3_max, hs3_win,
    hs3_rcv, hs3_ag, hs3_cg, hs3_cc, hs3_ecn, hs3_rtt, hs3_tm, hs3_ret, hs3_idl, hs3_ao, hs3_las,
    hs3_pa, hs3_kao, hs3_pu, hs3_kaf, hs3_os, hs3_kaa, hs3_uta, hs3_tso, hs3_pm, hs3_set,
    hs3_ow, hs3_rst, hs3_sb, hs3_rb⟩ := hs3_f
  -- Step 4: sent_karn
  obtain ⟨⟨s_st, b1_st⟩, hsb1, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
  have hs_st_eq : s_st = self3.incarnation.agreed.stamps := by
    cases hst : self3.incarnation.agreed.stamps <;> simp only [hst] at hsb1 <;>
      exact (Prod.mk.inj (ok_inj hsb1)).1.symm
  obtain ⟨self4, hs4, h⟩ := bind_ok_inv h
  have hs4_ag_id : ({ self3 with incarnation := { self3.incarnation with agreed := { self3.incarnation.agreed with stamps := s_st } } } : conn.Conn B E) = self3 := by
    rw [hs_st_eq]
  rw [hs4_ag_id] at hs4
  have hs4_f : ColdMaskSound self4 ∧
      self4.incarnation.send = self3.incarnation.send ∧
      self4.incarnation.state = self3.incarnation.state ∧
      self4.reopen = self3.reopen ∧
      self4.incarnation.recv = self3.incarnation.recv ∧
      self4.incarnation.agreed = self3.incarnation.agreed ∧
      self4.incarnation.congestion = self3.incarnation.congestion ∧
      self4.incarnation.cc = self3.incarnation.cc ∧
      self4.incarnation.ecn = self3.incarnation.ecn ∧
      self4.incarnation.rtt = self3.incarnation.rtt ∧
      self4.incarnation.timers = self3.incarnation.timers ∧
      self4.incarnation.retrans = self3.incarnation.retrans ∧
      self4.incarnation.idle = self3.incarnation.idle ∧
      self4.incarnation.ack_owed = self3.incarnation.ack_owed ∧
      self4.incarnation.last_ack_sent = self3.incarnation.last_ack_sent ∧
      self4.incarnation.probe_answered = self3.incarnation.probe_answered ∧
      self4.incarnation.keep_alive_owed = self3.incarnation.keep_alive_owed ∧
      self4.incarnation.probes_unanswered = self3.incarnation.probes_unanswered ∧
      self4.incarnation.keep_alive_from = self3.incarnation.keep_alive_from ∧
      self4.incarnation.outstanding_since = self3.incarnation.outstanding_since ∧
      self4.incarnation.keep_alive_at = self3.incarnation.keep_alive_at ∧
      self4.incarnation.user_timeout_at = self3.incarnation.user_timeout_at ∧
      self4.incarnation.send_cold = self3.incarnation.send_cold ∧
      self4.settings = self3.settings ∧
      self4.owes = self3.owes ∧
      self4.reset = self3.reset ∧
      self4.send_buffer = self3.send_buffer ∧
      self4.recv_buffer = self3.recv_buffer := by
    split at hs4
    · rw [TcpLayerTopTimersEmitSent.sent_karn_spec] at hs4
      obtain rfl := ok_inj hs4
      split
      · exact ⟨hcms3, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · split <;> exact ⟨hcms3, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · obtain rfl := ok_inj hs4
      exact ⟨hcms3, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨hcms4, hs4_snd, hs4_st, hs4_reop, hs4_rcv, hs4_ag, hs4_cg, hs4_cc, hs4_ecn, hs4_rtt,
    hs4_tm, hs4_ret, hs4_idl, hs4_ao, hs4_las, hs4_pa, hs4_kao, hs4_pu, hs4_kaf, hs4_os,
    hs4_kaa, hs4_uta, hs4_sc, hs4_set, hs4_ow, hs4_rst, hs4_sb, hs4_rb⟩ := hs4_f
  -- Step 5: next1, max1, ACK/offered/offer_window
  obtain ⟨next1, _, h⟩ := bind_ok_inv h
  obtain ⟨max1, _, h⟩ := bind_ok_inv h
  obtain ⟨⟨self5, tc0⟩, hs5, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
  have hs5_f : ColdMaskSound self5 ∧
      self5.incarnation.state = self4.incarnation.state ∧
      self5.reopen = self4.reopen ∧
      self5.incarnation.send.fin = self4.incarnation.send.fin ∧
      self5.incarnation.send.iss = self4.incarnation.send.iss ∧
      self5.incarnation.send.una = self4.incarnation.send.una ∧
      self5.incarnation.send.next = next1 ∧
      self5.incarnation.send.max = max1 ∧
      self5.incarnation.send.window = self4.incarnation.send.window ∧
      self5.incarnation.agreed = self4.incarnation.agreed ∧
      self5.incarnation.congestion = self4.incarnation.congestion ∧
      self5.incarnation.cc = self4.incarnation.cc ∧
      self5.incarnation.ecn = self4.incarnation.ecn ∧
      self5.incarnation.rtt = self4.incarnation.rtt ∧
      self5.incarnation.timers.retransmit = self4.incarnation.timers.retransmit ∧
      self5.incarnation.timers.persist = self4.incarnation.timers.persist ∧
      self5.incarnation.timers.time_wait = self4.incarnation.timers.time_wait ∧
      self5.incarnation.timers.idle = self4.incarnation.timers.idle ∧
      self5.incarnation.timers.wake = self4.incarnation.timers.wake ∧
      self5.incarnation.retrans = self4.incarnation.retrans ∧
      self5.incarnation.idle = self4.incarnation.idle ∧
      self5.incarnation.probe_answered = self4.incarnation.probe_answered ∧
      self5.incarnation.keep_alive_owed = self4.incarnation.keep_alive_owed ∧
      self5.incarnation.probes_unanswered = self4.incarnation.probes_unanswered ∧
      self5.incarnation.keep_alive_from = self4.incarnation.keep_alive_from ∧
      self5.incarnation.outstanding_since = self4.incarnation.outstanding_since ∧
      self5.incarnation.keep_alive_at = self4.incarnation.keep_alive_at ∧
      self5.incarnation.user_timeout_at = self4.incarnation.user_timeout_at ∧
      self5.incarnation.send_cold = self4.incarnation.send_cold ∧
      self5.settings = self4.settings ∧
      self5.owes = self4.owes ∧
      self5.reset = self4.reset ∧
      self5.send_buffer = self4.send_buffer ∧
      self5.recv_buffer = self4.recv_buffer ∧
      (tc0 = false → self5.incarnation.timers = self4.incarnation.timers ∧ idle = false) ∧
      ((b.plan.flags &&& arrive.ACK) ≠ 0#u8 →
        self5.incarnation.ack_owed = false ∧
        self5.incarnation.last_ack_sent = c.incarnation.recv.next ∧
        self5.incarnation.timers.ack = seq.FAR ∧
        self5.incarnation.recv.unacknowledged = 0#u8 ∧
        c.incarnation.recv.edge.val ≤ self5.incarnation.recv.edge.val ∧
        self5.incarnation.recv.edge.val - c.incarnation.recv.next.val ≤
          ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val) ∧
        self5.incarnation.recv.edge.val - c.incarnation.recv.next.val ≤ 1073741824 ∧
        self5.incarnation.recv.edge.val - c.incarnation.recv.next.val ≤ 65535 * 2 ^ c.incarnation.agreed.receive_shift.val ∧
        self5.incarnation.recv.edge.val < seq.LIMIT.val - 1 ∧
        ((syn_fin &&& arrive.SYN) = 0#u8 →
          self5.incarnation.recv.edge.val =
            max c.incarnation.recv.edge.val
              (c.incarnation.recv.next.val + b.window.val * 2 ^ c.incarnation.agreed.receive_shift.val))) ∧
      ((b.plan.flags &&& arrive.ACK) = 0#u8 →
        self5.incarnation.ack_owed = c.incarnation.ack_owed ∧
        self5.incarnation.last_ack_sent = c.incarnation.last_ack_sent ∧
        self5.incarnation.timers.ack = c.incarnation.timers.ack ∧
        self5.incarnation.recv.unacknowledged = c.incarnation.recv.unacknowledged ∧
        self5.incarnation.recv.edge = c.incarnation.recv.edge) := by
    by_cases hack : (b.plan.flags &&& arrive.ACK) ≠ 0#u8
    · have hkb : ((b.plan.flags &&& arrive.ACK) != 0#u8) = true := bne_iff_ne.mpr hack
      simp only [hkb, ↓reduceIte] at hs5
      obtain ⟨⟨i4, tc1⟩, hi4, hs5⟩ := bind_ok_inv hs5; simp only [uncurry_apply_pair, lift, bind_ok] at hs5
      have hi4_f : i4 = seq.FAR ∧ (tc1 = false → self4.incarnation.timers.ack = seq.FAR ∧ idle = false) := by
        split at hi4
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hi4); exact ⟨rfl, fun h => by cases h⟩
        · rename_i hfar_a
          have hfa : self4.incarnation.timers.ack = seq.FAR := bne_eq_false_iff_eq.mp (Bool.eq_false_iff.mpr hfar_a)
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hi4); exact ⟨hfa, fun hi => ⟨hfa, hi⟩⟩
      obtain ⟨c0, hc0, hs5⟩ := bind_ok_inv hs5
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hs5)
      let base5 : conn.Conn B E :=
        { self4 with incarnation := { self4.incarnation with
            ack_owed := false,
            last_ack_sent := self4.incarnation.recv.next,
            timers := { self4.incarnation.timers with ack := i4 },
            send := { self4.incarnation.send with next := next1, max := max1 },
            recv := { self4.incarnation.recv with unacknowledged := 0#u8 } } }
      by_cases hsyn : (syn_fin &&& arrive.SYN) ≠ 0#u8
      · have hsb : ((syn_fin &&& arrive.SYN) != 0#u8) = true := bne_iff_ne.mpr hsyn
        simp only [hsb, ↓reduceIte] at hc0
        obtain ⟨edge', how, he_ge, he_rm, he_1g, he_sh, he_lt⟩ := offer_window_full_bounds bR bM eR eM lwB base5
          (by change self4.recv_buffer.len.val ≤ _; rw [hs4_rb, hs3_rb]; exact hwf_rb.2.1)
          (by change self4.incarnation.agreed.receive_shift.val ≤ 14; rw [hs4_ag, hs3_ag]; exact hrx_sh)
          (by change self4.incarnation.recv.edge.val - self4.incarnation.recv.next.val ≤ _;
              rw [hs4_rcv, hs3_rcv, hs4_rb, hs3_rb]; exact hedge_room)
          (by change self4.incarnation.recv.edge.val - self4.incarnation.recv.next.val ≤ _;
              rw [hs4_rcv, hs3_rcv]; exact hedge_1g)
          (by change self4.incarnation.recv.edge.val - self4.incarnation.recv.next.val ≤ _;
              rw [hs4_rcv, hs3_rcv, hs4_ag, hs3_ag]; exact hedge_sh)
          (by change self4.incarnation.recv.next.val ≤ self4.incarnation.recv.edge.val; rw [hs4_rcv, hs3_rcv]; exact hnxt_le)
          (by change self4.incarnation.recv.edge.val < _; rw [hs4_rcv, hs3_rcv]; exact hedge_lt)
        obtain rfl := ok_inj (how.symm.trans hc0)
        refine ⟨hcms4, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          fun htc => ⟨by
            have ⟨ha, _⟩ := hi4_f.2 htc
            change { self4.incarnation.timers with ack := i4 } = self4.incarnation.timers
            rw [hi4_f.1, ← ha], (hi4_f.2 htc).2⟩,
          fun _ => ⟨rfl, by change self4.incarnation.recv.next = _; rw [hs4_rcv, hs3_rcv], hi4_f.1, rfl,
            by simpa [base5, hs4_rcv, hs3_rcv] using he_ge,
            by simpa [base5, hs4_rcv, hs3_rcv, hs4_rb, hs3_rb] using he_rm,
            by simpa [base5, hs4_rcv, hs3_rcv] using he_1g,
            by simpa [base5, hs4_rcv, hs3_rcv, hs4_ag, hs3_ag] using he_sh,
            by simpa [base5] using he_lt,
            fun h0 => absurd h0 hsyn⟩,
          fun h0 => absurd h0 hack⟩
      · have hsf : (syn_fin &&& arrive.SYN) = 0#u8 := Classical.not_not.mp hsyn
        have hsb : ((syn_fin &&& arrive.SYN) != 0#u8) = false := by rw [hsf]; decide
        simp only [hsb, Bool.false_eq_true, ↓reduceIte] at hc0
        obtain ⟨edge', hof, hedge'⟩ := TcpLayerTopTimersEmitSent.offered_spec bR bM eR eM base5 b.window
          (by change self4.incarnation.agreed.receive_shift.val ≤ 14; rw [hs4_ag, hs3_ag]; exact hrx_sh)
          (by change self4.incarnation.recv.next.val < _; rw [hs4_rcv, hs3_rcv]; omega)
        obtain rfl := ok_inj (hof.symm.trans hc0)
        have hnosyn_pl : (b.plan.flags &&& arrive.SYN) = 0#u8 := (syn_fin_syn_eq b.plan.flags).mp hsf
        obtain ⟨hbw_rm, hbw_1g, hbw_sh, hbw_lim⟩ := build_nonSyn_window_bounds lwB c b.plan b hnosyn_pl
          hwf_rb hrx_sh hedge_1g hedge_room hnxt_le hedge_lt ready.built_ok
        have hedge'_v : edge'.val = max c.incarnation.recv.edge.val
            (c.incarnation.recv.next.val + b.window.val * 2 ^ c.incarnation.agreed.receive_shift.val) := by
          simpa [base5, hs4_rcv, hs3_rcv, hs4_ag, hs3_ag] using hedge'
        refine ⟨hcms4, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          fun htc => ⟨by
            have ⟨ha, _⟩ := hi4_f.2 htc
            change { self4.incarnation.timers with ack := i4 } = self4.incarnation.timers
            rw [hi4_f.1, ← ha], (hi4_f.2 htc).2⟩,
          fun _ => ⟨rfl, by change self4.incarnation.recv.next = _; rw [hs4_rcv, hs3_rcv], hi4_f.1, rfl,
            by rw [hedge'_v]; exact Nat.le_max_left _ _,
            by rw [hedge'_v]; omega,
            by rw [hedge'_v]; omega,
            by rw [hedge'_v]; omega,
            by rw [hedge'_v]; omega,
            fun _ => hedge'_v⟩,
          fun h0 => absurd h0 hack⟩
    · have ha0 : (b.plan.flags &&& arrive.ACK) = 0#u8 := Classical.not_not.mp hack
      have hkb : ((b.plan.flags &&& arrive.ACK) != 0#u8) = false := by rw [ha0]; decide
      simp only [hkb, Bool.false_eq_true, ↓reduceIte] at hs5
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hs5)
      exact ⟨hcms4, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        fun htc => ⟨rfl, htc⟩,
        fun hne => absurd ha0 hne,
        fun _ => ⟨hs4_ao.trans hs3_ao, hs4_las.trans hs3_las, by rw [hs4_tm, hs3_tm],
          by rw [hs4_rcv, hs3_rcv], by rw [hs4_rcv, hs3_rcv]⟩⟩
  obtain ⟨hcms5, hs5_st, hs5_reop, hs5_fin, hs5_iss, hs5_una, hs5_nxt, hs5_max, hs5_win,
    hs5_ag, hs5_cg, hs5_cc, hs5_ecn, hs5_rtt, hs5_tm_r, hs5_tm_p, hs5_tm_tw, hs5_tm_i, hs5_tm_w,
    hs5_ret, hs5_idl, hs5_pa, hs5_kao, hs5_pu, hs5_kaf, hs5_os, hs5_kaa, hs5_uta, hs5_sc,
    hs5_set, hs5_ow, hs5_rst, hs5_sb, hs5_rb, hs5_tc0, hs5_ack_set, hs5_ack_clr⟩ := hs5_f
  -- Now walk Steps 6-9 using the exact tuple unpack of `output.Conn.sent`!
  -- To avoid 57-tuple explosion, introduce `self6` directly by bundling the 57-tuple into `conn.Conn`!
  obtain ⟨⟨rec0, fast0⟩, hrec0, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  have hrec0_eq : rec0 = self5.incarnation.congestion.recovery := by
    cases hr : self5.incarnation.congestion.recovery <;> rw [hr] at hrec0 <;>
      exact (Prod.mk.inj (ok_inj hrec0)).1.symm
  subst hrec0_eq
  obtain ⟨tup, htup, h⟩ := bind_ok_inv h
  have htup_f := sentTupStep_preserves (b2 := fast0) bR bM eR eM self5 b.plan end1 c.incarnation.send.max now tc0 hcms5 tup htup
  rcases tup with ⟨s1, b2, i4, r1, ka, i5, i6, b3, i7, i8, i9, e, i10, i11, a, i12, i13,
    i14, i15, i16, i17, s2, r2, c0, t, tc, o, i18, i19, a1, i20, i21, i22, i23,
    i24, o1, rl, kr, cl, es, sc, rc, c2, b4, rexA, s3, b5, b6, i25, b7, r3, i26, r4,
    rs, r5, r6, r7, r8, timer_changed1⟩
  have hmid_spec := sent_post_finish bR bM eR eM self5 c1 _ b.plan c.incarnation.send.max end1 now syn_fin tc0 idle timer_changed1
    htup_f.1 htup_f.2.2.2.1 htup_f.2.2.1 htup_f.2.2.2.2 htup_f.2.1 h
  obtain ⟨self6, tc1, htail, hcms6,
    ⟨hs6_st, hs6_reop, hs6_snd, hs6_rcv, hs6_ag, hs6_cg, hs6_cc,
     hs6_rtt, hs6_ece, hs6_red, hs6_hold_le, hs6_hold_kp, hs6_tm_a, hs6_tm_tw, hs6_tm_i, hs6_tm_w, hs6_r2s,
     hs6_idl, hs6_ao, hs6_las, hs6_kao, hs6_pu, hs6_kaf, hs6_os, hs6_kaa, hs6_uta, hs6_tso, hs6_pm,
     hs6_set, hs6_ow, hs6_rst, hs6_sb, hs6_rb, hs6_us, hs6_ps, hs6_pa, hs6_handoff, hs6_cwr⟩,
    hs6_tc1, hs6_pers, hs6_ret_emp⟩ := hmid_spec
  have hiss6 : self6.incarnation.send.iss.val ≤ self6.incarnation.send.una.val := by
    rw [hs6_snd, hs5_iss, hs5_una, hs4_snd, hs3_iss, hs3_una]
    exact ready.iss_una
  have hpers6 : self6.incarnation.timers.persist = c.incarnation.timers.persist ∧ b.plan.text = 0#u64 ∨
      self6.incarnation.timers.persist = seq.FAR := by
    rcases hs6_pers with ⟨hp, ht0⟩ | hfar
    · exact Or.inl ⟨hp.trans (hs5_tm_p.trans (by rw [hs4_tm, hs3_tm])), ht0⟩
    · exact Or.inr hfar
  have htc6 : tc1 = false → self6.incarnation.timers = c.incarnation.timers ∧ idle = false := by
    intro htc
    have ⟨ht6, htc0⟩ := hs6_tc1 htc
    have ⟨ht5, hid⟩ := hs5_tc0 htc0
    exact ⟨ht6.trans (ht5.trans (hs4_tm.trans hs3_tm)), hid⟩
  obtain ⟨hc1_outer, hc1_inc6, hc1_tr, hc1_ttw, hc1_ta, hpers_out, hioff_out, hion_out, hwake_out, howes_out⟩ :=
    sent_tail_preserves bR bM eR eM c self6 c1 b.plan now tc1 idle hiss6 hidle_iff hpers6 htc6 htail
  have hc1_st : c1.incarnation.state = self6.incarnation.state := by rw [hc1_inc6]
  have hc1_reop : c1.reopen = self6.reopen := by rw [hc1_outer]
  have hc1_snd : c1.incarnation.send = self6.incarnation.send := by rw [hc1_inc6]
  have hc1_rcv : c1.incarnation.recv = self6.incarnation.recv := by rw [hc1_inc6]
  have hc1_cg : c1.incarnation.congestion = self6.incarnation.congestion := by rw [hc1_inc6]
  have hc1_cc : c1.incarnation.cc = self6.incarnation.cc := by rw [hc1_inc6]
  have hc1_ecn : c1.incarnation.ecn = self6.incarnation.ecn := by rw [hc1_inc6]
  have hc1_ret : c1.incarnation.retrans = self6.incarnation.retrans := by rw [hc1_inc6]
  have hc1_ao : c1.incarnation.ack_owed = self6.incarnation.ack_owed := by rw [hc1_inc6]
  have hc1_las : c1.incarnation.last_ack_sent = self6.incarnation.last_ack_sent := by rw [hc1_inc6]
  have hc1_kao : c1.incarnation.keep_alive_owed = self6.incarnation.keep_alive_owed := by rw [hc1_inc6]
  have hc1_pu : c1.incarnation.probes_unanswered = self6.incarnation.probes_unanswered := by rw [hc1_inc6]
  have hc1_kaf : c1.incarnation.keep_alive_from = self6.incarnation.keep_alive_from := by rw [hc1_inc6]
  have hc1_os : c1.incarnation.outstanding_since = self6.incarnation.outstanding_since := by rw [hc1_inc6]
  have hc1_pa : c1.incarnation.probe_answered = self6.incarnation.probe_answered := by rw [hc1_inc6]
  have hc1_sc : c1.incarnation.send_cold = self6.incarnation.send_cold := by rw [hc1_inc6]
  refine
    { cold_mask_sound := by
        have hcm : c1.cold_mask = self6.cold_mask := by unfold conn.Conn.cold_mask; rw [hc1_inc6]
        constructor
        · intro hct; rw [hcm]; apply hcms6.1; unfold coldTx conn.Conn.state at hct ⊢
          rw [hc1_outer, hc1_inc6] at hct; exact hct
        · intro hcr; rw [hcm]; apply hcms6.2
          unfold coldRx at hcr ⊢
          dsimp only [conn.Conn.send_cold, conn.Conn.congestion, conn.Conn.retrans,
            conn.Conn.ecn, conn.Conn.agreed, conn.Conn.recv_cold] at hcr ⊢
          rw [hc1_outer, hc1_inc6] at hcr; exact hcr
      congestion_eq := hc1_cg.trans (hs6_cg.trans (hs5_cg.trans (hs4_cg.trans hs3_cg)))
      cc_eq := hc1_cc.trans (hs6_cc.trans (hs5_cc.trans (hs4_cc.trans hs3_cc)))
      ts_offset_eq := (congrArg conn.SendCold.ts_offset hc1_sc).trans (hs6_tso.trans ((congrArg conn.SendCold.ts_offset hs5_sc).trans ((congrArg conn.SendCold.ts_offset hs4_sc).trans hs3_tso)))
      path_mss_eq := (congrArg conn.SendCold.path_mss hc1_sc).trans (hs6_pm.trans ((congrArg conn.SendCold.path_mss hs5_sc).trans ((congrArg conn.SendCold.path_mss hs4_sc).trans hs3_pm)))
      r2_syn_ms_eq := (congrArg conn.RetransLimits.r2_syn_ms hc1_ret).trans (hs6_r2s.trans (congrArg conn.RetransLimits.r2_syn_ms (hs5_ret.trans (hs4_ret.trans hs3_ret))))
      ecn_cwr_eq := by
        rw [hc1_ecn, hs6_cwr]
        unfold sentCwrAfter
        rw [hs5_ecn, hs4_ecn, hs3_ecn, hs5_ag, hs4_ag, hs3_ag, hs5_win, hs4_snd, hs3_win]
      ecn_ece_eq := (congrArg conn.EcnState.ece_owed hc1_ecn).trans (hs6_ece.trans (congrArg conn.EcnState.ece_owed (hs5_ecn.trans (hs4_ecn.trans hs3_ecn))))
      ecn_reduced_eq := (congrArg conn.EcnState.reduced_until hc1_ecn).trans (hs6_red.trans (congrArg conn.EcnState.reduced_until (hs5_ecn.trans (hs4_ecn.trans hs3_ecn))))
      ecn_hold_le := fun ht => by
        have h1 := hs6_hold_le (by rw [← hc1_ecn]; exact ht)
        rwa [hs5_ecn, hs4_ecn, hs3_ecn] at h1
      ecn_hold_kept := (congrArg conn.EcnState.timer_hold hc1_ecn).trans
        (hs6_hold_kp.trans (congrArg conn.EcnState.timer_hold (hs5_ecn.trans (hs4_ecn.trans hs3_ecn))))
      fin_eq := (congrArg conn.Sending.fin hc1_snd).trans ((congrArg conn.Sending.fin hs6_snd).trans (hs5_fin.trans ((congrArg conn.Sending.fin hs4_snd).trans hs3_fin)))
      state_eq := hc1_st.trans (hs6_st.trans (hs5_st.trans (hs4_st.trans hs3_st)))
      reopen_eq := hc1_reop.trans (hs6_reop.trans (hs5_reop.trans (hs4_reop.trans hs3_reop)))
      ack_set := fun ha => by
        obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := hs5_ack_set ha
        refine ⟨hc1_ao.trans (hs6_ao.trans a1), hc1_las.trans (hs6_las.trans a2),
          hc1_ta.trans (hs6_tm_a.trans a3), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hc1_rcv, hs6_rcv]; exact a4
        · rw [hc1_rcv, hs6_rcv]; exact a5
        · rw [hc1_rcv, hs6_rcv]; exact a6
        · rw [hc1_rcv, hs6_rcv]; exact a7
        · rw [hc1_rcv, hs6_rcv]; exact a8
        · rw [hc1_rcv, hs6_rcv]; exact a9
        · intro hs; rw [hc1_rcv, hs6_rcv]; exact a10 hs
      ack_clear := fun ha => by
        obtain ⟨a1, a2, a3, a4, a5⟩ := hs5_ack_clr ha
        exact ⟨hc1_ao.trans (hs6_ao.trans a1), hc1_las.trans (hs6_las.trans a2),
          hc1_ta.trans (hs6_tm_a.trans a3), by rw [hc1_rcv, hs6_rcv]; exact a4,
          by rw [hc1_rcv, hs6_rcv]; exact a5⟩
      persist_eq := hpers_out
      idle_off := fun hoff => by
        obtain ⟨o1, o2, o3⟩ := hioff_out hoff
        obtain ⟨i1, i3, i4⟩ := hs2_ioff hoff
        exact ⟨o1.trans (hs6_kaa.trans (hs5_kaa.trans (hs4_kaa.trans hs3_kaa))),
          o2.trans (hs6_uta.trans (hs5_uta.trans (hs4_uta.trans hs3_uta))),
          o3.trans (hs6_tm_i.trans (hs5_tm_i.trans (by rw [hs4_tm, hs3_tm]))),
          hc1_kao.trans (hs6_kao.trans (hs5_kao.trans (hs4_kao.trans (hs3_kao.trans i1)))),
          by
            rw [hc1_pu, hs6_pu, hs5_pu, hs4_pu, hs3_pu, hs2_pu, hoff],
          hc1_kaf.trans (hs6_kaf.trans (hs5_kaf.trans (hs4_kaf.trans (hs3_kaf.trans i3)))),
          hc1_os.trans (hs6_os.trans (hs5_os.trans (hs4_os.trans (hs3_os.trans i4))))⟩
      idle_on := fun hon => by
        obtain ⟨n1, n2, n3⟩ := hion_out hon
        exact ⟨n1, n2, n3,
          by rw [hc1_kaf, hs6_kaf, hs5_kaf, hs4_kaf, hs3_kaf]; exact hs2_kaf,
          by rw [hc1_os, hs6_os, hs5_os, hs4_os, hs3_os]; exact hs2_os,
          fun hfar => by rw [hc1_kao, hs6_kao, hs5_kao, hs4_kao, hs3_kao]; exact hs2_ka_far hfar⟩
      probes_unanswered_eq := by rw [hc1_pu, hs6_pu, hs5_pu, hs4_pu, hs3_pu, hs2_pu]
      keep_alive_from_eq := by rw [hc1_kaf, hs6_kaf, hs5_kaf, hs4_kaf, hs3_kaf]; exact hs2_kafe
      first_handoff_cleared_or_kept := by
        rw [hc1_ret]
        rcases hs6_handoff with cleared | kept
        · exact Or.inl cleared
        · exact Or.inr (kept.trans (congrArg conn.RetransLimits.first_handoff (hs5_ret.trans (hs4_ret.trans hs3_ret))))
      una_since_le := fun hle => by
        rw [hc1_ret]; exact hs6_us (by rw [hs5_ret, hs4_ret, hs3_ret]; exact hle)
      probe_since_ok := fun hp => by
        rw [hc1_ret]; exact hs6_ps (by rw [hs5_ret, hs4_ret, hs3_ret]; exact hp)
      probe_answered_le := fun hp => by
        rw [hc1_pa] at hp
        have := hs6_pa hp
        rw [hs5_pa, hs4_pa, hs3_pa] at this; exact this
      keep_alive_owed_no := fun hno => by
        rw [hc1_kao, hs6_kao, hs5_kao, hs4_kao, hs3_kao]; exact hs2_ka_no hno
      wake_eq := hwake_out
      owes_kept := fun hcond =>
        (howes_out hcond).trans (hs6_ow.trans (hs5_ow.trans (hs4_ow.trans hs3_ow)))
      retransmit_kept_empty := fun he =>
        hc1_tr.trans ((hs6_ret_emp (hend1_eq.trans he)).trans (hs5_tm_r.trans (by rw [hs4_tm, hs3_tm]))) }

end SentPostSpec

/-! ## Section 3: Unconditional `post_slot` Discharge (`ChangedRows`, `ChangedNotBefore`, `ChangedDue`) -/

section PostSlot

/-- **100% unconditional `ChangedRows` discharge** across `Layer.emit`. -/
theorem changedRows_after_emit {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s' s'' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {at_ : Usize}
    {row row' : conn.Conn Bf Rn} {init : List (Inc Msg)} {inc : Inc Msg}
    {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
    {tx : Tx} {more : SendMore} {end1 : U64}
    (hRows : RowsInv mem laws config key s' cs l)
    (hslot : SlotSome mem s' at_ row)
    (hslot'' : SlotSome mem s'' at_ row')
    (ready : PreparedRowReady mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row s'.built hd.len)
    (hfinOk : TcpLayerSegmentFin.FinOk row s'.built.plan)
    (hspan : TcpLayerSegmentFin.PlanTextSpan row s'.built.plan)
    (hnow : row.now = s'.clock)
    (hsent : output.Conn.sent mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row s'.built s'.clock = ok row')
    (hcore : SentCorePreserved row row')
    (hcur : SentCursor row s'.built.plan row' end1)
    (hpost : SentPost (bufLaw laws) row row' s'.built s'.clock end1)
    (hff : PlanFlagFacts row s'.built.plan)
    (hcs_nm : cs (slotRecordId at_ row) = init ++ [inc])
    (hrm0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    (hrm' : RowMatchesInc (bufLaw laws) (runsLaw laws)
      (l ++ emitCallsEvs (slotRecordId at_ row) inc.pair s'.clock.val tx more emitAuxNil)
      (slotRecordId at_ row) row' (Inc.appendOwn inc [.entry (.sent tx more)]))
    (hmax_bound : row.send.max.val < end1.val →
      end1.val < seq.LIMIT.val ∧ end1.val - row.send.una.val ≤ 1073741826)
    (h_closing_no_queued : row.state = .Closing → row.send.una = row.send.iss →
      row.send.fin ≠ conn.Fin.Queued) :
    let nm := slotRecordId at_ row
    let evs := emitCallsEvs nm inc.pair s'.clock.val tx more emitAuxNil
    let sfx : List (Ev Msg) := [.entry (.sent tx more)]
    let inc2 := Inc.appendOwn inc sfx
    let cs' := TcpLayerTopTimersTickReads.csAppend cs nm init inc sfx
    ChangedRows mem laws config key s'' cs' (l ++ evs) at_ row' inc2 := by
  intro nm evs sfx inc2 cs'
  have hft : HasFourTuple row.state := ready.live
  have hft' : HasFourTuple row'.state := hcore.hasFourTuple_iff.mpr hft
  have ⟨hnc', hnl'⟩ := hcore.ne_closed_listen hft
  have hnc : row.state ≠ .Closed := fun hc => by rw [hc] at hft; exact hft
  have hwf0 := hRows.slot_wf at_ row hslot
  obtain ⟨w_rb, w_sb, w_rc, w_sc, w_er, w_sr, w_sack, w_early, w_ackd, w_chal,
    w_ka, w_ut, w_idl, _, _, w_ft0⟩ := hwf0
  obtain ⟨f_iss_cy, f_iss_una, f_una_nxt, f_nxt_max, f_max_lim, f_max_span,
    f_wnd, f_mwnd, f_ssh, f_rsh, f_irs_cy, f_irs_nxt, f_nxt_ed, f_ed_1g, f_ed_sh, f_ed_lim,
    f_rtt_cfg, f_rtt_b, f_rto_lo, f_rto_hi, f_kaf, f_us, f_os, f_lh, f_tx, f_cong,
    f_fin_slot, f_ed_rm, f_ps, inc0, hlast0, _, f_gen⟩ := w_ft0 hft
  have hid : slotRecordId at_ row' = nm := by
    unfold slotRecordId; rw [hcore.generation_eq]; rfl
  have hlast_nm : (cs' (slotRecordId at_ row')).getLast? = some inc2 := by
    rw [hid]
    simp [cs', TcpLayerTopTimersTickReads.csAppend, TcpLayerTopTimersTickReads.extendMany,
      Inc.appendOwn, inc2, List.getLast?_concat]
  have hproto' : inc2.proto = inc.proto ++ [.sent tx] := by rw [appendOwn_proto]; rfl
  have hbit0_of_fin : (((s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = true →
      s'.built.plan.flags.val.testBit 0 = true := by
    intro hfin_b
    have hne0 : (s'.built.plan.flags &&& arrive.FIN) ≠ 0#u8 := by
      intro h0; exact (bne_iff_ne.mp hfin_b) ((syn_fin_fin_eq _).mpr h0)
    have hv : (s'.built.plan.flags &&& arrive.FIN).val ≠ 0 := fun h0 => hne0 (UScalar.eq_of_val_eq h0)
    rw [UScalar.val_and] at hv
    have hf1 : arrive.FIN.val = 2 ^ 0 := by unfold arrive.FIN; decide
    rw [hf1, Nat.and_two_pow] at hv
    cases hb : s'.built.plan.flags.val.testBit 0 <;> simp [hb] at hv; rfl
  have hbit1_of_syn : (((s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8) = true →
      s'.built.plan.flags.val.testBit 1 = true := by
    intro hsyn_b
    have hne1 : (s'.built.plan.flags &&& arrive.SYN) ≠ 0#u8 := by
      intro h0; exact (bne_iff_ne.mp hsyn_b) ((syn_fin_syn_eq _).mpr h0)
    have hv : (s'.built.plan.flags &&& arrive.SYN).val ≠ 0 := fun h0 => hne1 (UScalar.eq_of_val_eq h0)
    rw [UScalar.val_and] at hv
    have hs2 : arrive.SYN.val = 2 ^ 1 := by unfold arrive.SYN; decide
    rw [hs2, Nat.and_two_pow] at hv
    cases hb : s'.built.plan.flags.val.testBit 1 <;> simp [hb] at hv; rfl
  have htxt65 : s'.built.plan.text.val ≤ 65535 := by
    by_cases h0 : s'.built.plan.text.val = 0
    · omega
    · obtain ⟨_, htot, hmax, _, _⟩ := build_header_and_len _ _ _ _ row s'.built.plan s'.built
        ready.cold_tx_sound ready.tx_ok ready.built_ok
      have h1 := (hspan (Nat.pos_of_ne_zero h0)).1
      have h2 := (hspan (Nat.pos_of_ne_zero h0)).2.1
      have h3 := row.send_buffer.len.hBounds
      have htv : (UScalar.cast .Usize s'.built.plan.text).val = s'.built.plan.text.val := by
        rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by omega)
      omega
  have hlim_val : seq.LIMIT.val = 4611686018427387904 := by unfold seq.LIMIT; rfl
  have hlt64_st : s'.built.plan.seq.val + s'.built.plan.text.val < 2 ^ 64 := by
    have hsq := ready.plan_facts.seq_le_max
    have hml := ready.max_lt
    change row.incarnation.send.max.val < seq.LIMIT.val at hml
    omega
  have hat_mk_val : (UScalar.mk (BitVec.ofNat 64 (s'.built.plan.seq.val + s'.built.plan.text.val)) : U64).val =
      s'.built.plan.seq.val + s'.built.plan.text.val := by
    change (BitVec.ofNat 64 (s'.built.plan.seq.val + s'.built.plan.text.val)).toNat = _
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt hlt64_st
  have hts_eq : textStart row' = textStart row := by
    unfold textStart conn.Conn.send; rw [hcore.send_una_eq, hcore.send_iss_eq]
  have hfin_slot' : ∀ at' : U64, row'.send.fin = conn.Fin.Sent at' →
      (row'.send.una.val ≤ at'.val → at'.val = textStart row' + row'.send_buffer.len.val) ∧
      (at'.val < row'.send.una.val → row'.send_buffer.len.val = 0) := by
    intro at' hfs
    by_cases hfin_b : (((s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = true
    · have hbit0 := hbit0_of_fin hfin_b
      obtain ⟨howed, _, huna_le, hend_ge, hfit⟩ := hfinOk hbit0
      have hfs_eq : row'.send.fin = conn.Fin.Sent (UScalar.mk (BitVec.ofNat 64 (s'.built.plan.seq.val + s'.built.plan.text.val))) := by
        change row'.incarnation.send.fin = _; rw [hpost.fin_eq, hfin_b]; rfl
      obtain rfl := conn.Fin.Sent.inj (hfs_eq.symm.trans hfs)
      dsimp only [conn.Conn.send]
      rw [hts_eq, hcore.send_buffer_eq, hcore.send_una_eq, hat_mk_val]
      refine ⟨fun _ => ?_, fun hlt => by omega⟩
      have hsq : s'.built.plan.seq.val ≤ row.incarnation.send.max.val := ready.plan_facts.seq_le_max
      have hspan_v : row.incarnation.send.max.val - row.incarnation.send.una.val ≤ 1073741826 := f_max_span
      have hiss_una : row.incarnation.send.iss.val ≤ row.incarnation.send.una.val := f_iss_una
      have huna_nxt : row.incarnation.send.una.val ≤ row.incarnation.send.next.val := f_una_nxt
      by_cases h0 : s'.built.plan.text.val = 0
      · have hmax0 := hRows.send_max_le_buf at_ row hslot hft
        cases hf0 : row.incarnation.send.fin with
        | None => exact absurd hf0 howed
        | Queued =>
          have hmax0' : row.incarnation.send.max.val ≤ textStart row + row.send_buffer.len.val := by
            change row.incarnation.send.max.val ≤ _ at hmax0
            simpa [conn.Conn.send, hf0] using hmax0
          obtain ⟨hseq_nxt, hnxt_ne⟩ := hff.fin_queued_at_next hbit0 hf0
          have hts_def : textStart row = max row.incarnation.send.una.val (row.incarnation.send.iss.val + 1) := rfl
          by_cases hiss_lt : row.incarnation.send.iss.val < row.incarnation.send.una.val
          · omega
          · have hui : row.incarnation.send.una = row.incarnation.send.iss := UScalar.eq_of_val_eq (by omega)
            have hst_in : row.incarnation.state = .SynSent ∨ row.incarnation.state = .SynReceived ∨
                row.incarnation.state = .FinWait1 ∨ row.incarnation.state = .Closing :=
              (hRows.syn_una_iss_sync at_ row hslot hft).2 hui
            have hbuf0 : row.send_buffer.len.val = 0 := by
              rcases hst_in with hss | hsr | hfw1 | hcl
              · have := (hff.synSent_only hss).2.1; rw [this] at hbit0; cases hbit0
              · have hfw1' : row'.state = .FinWait1 := by
                  change row'.incarnation.state = _; rw [hpost.state_eq, hfin_b]; simp [hsr]
                have := hrm'.syn_unacked_no_text hft' (by dsimp only [conn.Conn.send]; rw [hcore.send_una_eq, hcore.send_iss_eq]; exact hui) hfw1'
                rw [hcore.send_buffer_eq] at this; rw [this]; rfl
              · have hfw1' : row'.state = .FinWait1 := by
                  change row'.incarnation.state = _; rw [hpost.state_eq, hfin_b]; simp [hfw1]
                have := hrm'.syn_unacked_no_text hft' (by dsimp only [conn.Conn.send]; rw [hcore.send_una_eq, hcore.send_iss_eq]; exact hui) hfw1'
                rw [hcore.send_buffer_eq] at this; rw [this]; rfl
              · exact absurd hf0 (h_closing_no_queued hcl hui)
            have hnxt_gt : row.incarnation.send.iss.val < row.incarnation.send.next.val := by
              have hne_v : row.incarnation.send.next.val ≠ row.incarnation.send.iss.val :=
                fun heq => hnxt_ne (UScalar.eq_of_val_eq heq)
              omega
            have hseq_v : s'.built.plan.seq.val = row.incarnation.send.next.val := congrArg UScalar.val hseq_nxt
            omega
        | Sent at0 =>
          by_cases hu0 : row.incarnation.send.una.val ≤ at0.val
          · have hat0 : at0.val = textStart row + row.send_buffer.len.val := (f_fin_slot at0 hf0).1 hu0
            have hfin0 := (hrm0.fin_sent_iff hft).1 at0 hf0
            have hfin' := (hrm'.fin_sent_iff hft').1 _ hfs_eq
            rw [hproto', TcpLayerTopTimersSendRfc.ourFinSeq_snoc_sent, hfin0] at hfin'
            simp only [Option.some_or, Option.some.injEq] at hfin'
            rw [hat_mk_val, h0, Nat.add_zero] at hfin'
            have hmod : s'.built.plan.seq.val % 2 ^ 32 = at0.val % 2 ^ 32 := by
              have := congrArg UInt32.toNat hfin'.symm
              simpa [UInt32.toNat_ofNat'] using this
            have hmax0' : row.incarnation.send.max.val ≤ textStart row + row.send_buffer.len.val + 1 := by
              change row.incarnation.send.max.val ≤ _ at hmax0
              simpa [conn.Conn.send, hf0, hu0] using hmax0
            have hts_ge : row.incarnation.send.una.val ≤ textStart row := Nat.le_max_left _ _
            have hbuf_lt : row.send_buffer.len.val < 2 ^ 32 := by
              have := hrm0.send_buf_bytes hft
              have h1 := w_sb.2.1; have h2 := row.send_buffer.len.hBounds
              -- Actually `at0 - una ≤ max - una ≤ 1073741826`! Wait: `at0 ≤ max`?
              -- Check: `at0 = textStart + buf`, and `fin` was sent at `at0` so `at0 < row.send.max`?
              -- Wait: `at0` could be `textStart + buf`, and `row.send.max` is `≥ at0 + 1`?
              -- Let's check: from `hmax0'` we have `max ≤ at0 + 1`, and from `hrm0.snd_sync` / `f_max_span`:
              -- If `at0 ≤ row.send.max`: then `at0 - una ≤ 1073741826 < 2^32`!
              -- Wait: `hend_ge` says `una + buf ≤ seq ≤ max`, so `buf ≤ max - una ≤ 1073741826`, and `textStart ≤ una + 1`, so `at0 ≤ una + 1 + 1073741826 < una + 2^32`!!
              omega
            have hts_le : textStart row ≤ row.incarnation.send.una.val + 1 := by
              unfold textStart conn.Conn.send; omega
            omega
          · exfalso
            have hge := hff.fin_sent_at_ge hbit0 at0 hf0
            omega
      · have hfit' := hfit (Nat.pos_of_ne_zero h0)
        have hts_def : textStart row = max row.incarnation.send.una.val (row.incarnation.send.iss.val + 1) := rfl
        by_cases hiss_lt : row.incarnation.send.iss.val < row.incarnation.send.una.val
        · omega
        · -- `0 < text` and `una = iss`: impossible because `row'.state = .FinWait1` has `send_buffer.len = 0` (`syn_unacked_no_text`) and `hfit'` gives `una + text ≤ una + 0`!
          have hui : row.incarnation.send.una = row.incarnation.send.iss := UScalar.eq_of_val_eq (by omega)
          have hst_in := (hRows.syn_una_iss_sync at_ row hslot hft).2 hui
          have hbuf0 : row.send_buffer.len.val = 0 := by
            rcases hst_in with hss | hsr | hfw1 | hcl
            · have := (hff.synSent_only hss).2.1; rw [this] at hbit0; cases hbit0
            · have hfw1' : row'.state = .FinWait1 := by
                change row'.incarnation.state = _; rw [hpost.state_eq, hfin_b]; simp [hsr]
              have := hrm'.syn_unacked_no_text hft' (by dsimp only [conn.Conn.send]; rw [hcore.send_una_eq, hcore.send_iss_eq]; exact hui) hfw1'
              rw [hcore.send_buffer_eq] at this; rw [this]; rfl
            · have hfw1' : row'.state = .FinWait1 := by
                change row'.incarnation.state = _; rw [hpost.state_eq, hfin_b]; simp [hfw1]
              have := hrm'.syn_unacked_no_text hft' (by dsimp only [conn.Conn.send]; rw [hcore.send_una_eq, hcore.send_iss_eq]; exact hui) hfw1'
              rw [hcore.send_buffer_eq] at this; rw [this]; rfl
            · -- `Closing` with `una = iss`: `send_buffer.len = 0`? Wait: if `Closing`, `fin` is `Sent at0`, and `hfit'` says `seq + text ≤ una + buf`, wait `0 < text` and `una = iss`!
              -- Even simpler: `Closing` with `una = iss` has `row'.state = .Closing`, and `plan` only sends `0 < text` when `textStart = una`? Wait no, `Closing` already sent FIN (`f_fin_slot`), so `at0 = iss + 1 + buf`, and `fin` is retransmitted only with `seq + text = at0`, contradicting `hfit' : seq + text ≤ una + buf < iss + 1 + buf`!
              cases hf0 : row.incarnation.send.fin with
              | None => exact absurd hf0 howed
              | Queued => exact absurd hf0 (h_closing_no_queued hcl hui)
              | Sent at0 =>
                by_cases hu0 : row.incarnation.send.una.val ≤ at0.val
                · have hat0 := (f_fin_slot at0 hf0).1 hu0
                  have hfin0 := (hrm0.fin_sent_iff hft).1 at0 hf0
                  have hfin' := (hrm'.fin_sent_iff hft').1 _ hfs_eq
                  rw [hproto', TcpLayerTopTimersSendRfc.ourFinSeq_snoc_sent, hfin0] at hfin'
                  simp only [Option.some_or, Option.some.injEq] at hfin'
                  rw [hat_mk_val] at hfin'
                  have hmod : (s'.built.plan.seq.val + s'.built.plan.text.val) % 2 ^ 32 = at0.val % 2 ^ 32 := by
                    have := congrArg UInt32.toNat hfin'.symm
                    simpa [UInt32.toNat_ofNat'] using this
                  have hts_val : textStart row = row.incarnation.send.una.val + 1 := by
                    unfold textStart conn.Conn.send; omega
                  rw [hts_val] at hat0
                  omega
                · exfalso
                  have hge := hff.fin_sent_at_ge hbit0 at0 hf0
                  omega
          omega
    · have hfin_f : (((s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = false :=
        Bool.eq_false_iff.mpr hfin_b
      have hfs0 : row.send.fin = conn.Fin.Sent at' := by
        change row'.incarnation.send.fin = _ at hfs
        rw [hpost.fin_eq, hfin_f] at hfs; exact hfs
      dsimp only [conn.Conn.send]
      rw [hts_eq, hcore.send_buffer_eq, hcore.send_una_eq]
      exact f_fin_slot at' hfs0
  have hsend_max_buf' : row'.send.max.val ≤ textStart row' + row'.send_buffer.len.val +
      (match row'.send.fin with | .Sent at' => if row'.send.una.val ≤ at'.val then 1 else 0 | _ => 0) := by
    have hmax0 := hRows.send_max_le_buf at_ row hslot hft
    dsimp only [conn.Conn.send] at hmax0 ⊢
    rw [hcur.max_val, hts_eq, hcore.send_buffer_eq]
    apply Nat.max_le.mpr
    constructor
    · rw [hcur.end_val]
      by_cases hfin_b : (((s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = true
      · have hbit0 := hbit0_of_fin hfin_b
        obtain ⟨_, hbit1, huna_le, _, _⟩ := hfinOk hbit0
        have hsyn_f : (((s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8) = false := by
          have hs0 : (s'.built.plan.flags &&& arrive.SYN) = 0#u8 := by
            apply UScalar.eq_of_val_eq; rw [UScalar.val_and]
            have hs2 : arrive.SYN.val = 2 ^ 1 := by unfold arrive.SYN; decide
            rw [hs2, Nat.and_two_pow, hbit1]; rfl
          rw [(syn_fin_syn_eq _).mpr hs0]; decide
        have hfs_eq : row'.incarnation.send.fin = conn.Fin.Sent (UScalar.mk (BitVec.ofNat 64 (s'.built.plan.seq.val + s'.built.plan.text.val))) := by
          rw [hpost.fin_eq, hfin_b]; rfl
        have hat_eq := (hfin_slot' _ hfs_eq).1 (by dsimp only [conn.Conn.send]; rw [hcore.send_una_eq, hat_mk_val]; omega)
        rw [hts_eq, hcore.send_buffer_eq, hat_mk_val] at hat_eq
        rw [hfs_eq, hsyn_f, hfin_b, hcore.send_una_eq]
        simp only [Bool.false_eq_true, ↓reduceIte, hat_mk_val,
          show row.incarnation.send.una.val ≤ s'.built.plan.seq.val + s'.built.plan.text.val by omega]
        omega
      · have hfin_f : (((s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = false :=
          Bool.eq_false_iff.mpr hfin_b
        have hfin_kept : row'.incarnation.send.fin = row.incarnation.send.fin := by
          rw [hpost.fin_eq, hfin_f]; rfl
        rw [hfin_f, hfin_kept, hcore.send_una_eq]
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        by_cases hsyn_b : (((s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8) = true
        · rw [hsyn_b]; simp only [↓reduceIte]
          obtain ⟨hseq_iss, htxt0, _⟩ := hff.syn_at_iss (hbit1_of_syn hsyn_b)
          have hts_iss : row.incarnation.send.iss.val + 1 ≤ textStart row := Nat.le_max_right _ _
          have h0v : (0#u64 : U64).val = 0 := rfl
          rw [hseq_iss, htxt0, h0v]; omega
        · have hsyn_f : (((s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8) = false :=
            Bool.eq_false_iff.mpr hsyn_b
          rw [hsyn_f]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
          by_cases h0 : s'.built.plan.text.val = 0
          · rw [h0, Nat.add_zero]
            exact le_trans ready.plan_facts.seq_le_max hmax0
          · have h2 := (hspan (Nat.pos_of_ne_zero h0)).2.1
            have hts_ge : row.incarnation.send.una.val ≤ textStart row := Nat.le_max_left _ _
            cases row.incarnation.send.fin <;> dsimp only <;> (try split) <;> omega
    · cases hf0 : row.incarnation.send.fin with
      | None | Queued =>
        rw [hf0] at hmax0; simp only at hmax0
        cases hfs' : row'.incarnation.send.fin <;> dsimp only <;> (try split) <;> omega
      | Sent at0 =>
        rw [hf0] at hmax0; simp only at hmax0
        by_cases hfin_b : (((s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = true
        · have hbit0 := hbit0_of_fin hfin_b
          obtain ⟨_, _, huna_le, _, _⟩ := hfinOk hbit0
          have hfs_eq : row'.incarnation.send.fin = conn.Fin.Sent (UScalar.mk (BitVec.ofNat 64 (s'.built.plan.seq.val + s'.built.plan.text.val))) := by
            rw [hpost.fin_eq, hfin_b]; rfl
          rw [hfs_eq, hcore.send_una_eq]
          simp only [hat_mk_val, show row.incarnation.send.una.val ≤ s'.built.plan.seq.val + s'.built.plan.text.val by omega, ↓reduceIte]
          split at hmax0 <;> omega
        · have hfin_f : (((s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = false :=
            Bool.eq_false_iff.mpr hfin_b
          have hfin_kept : row'.incarnation.send.fin = conn.Fin.Sent at0 := by
            rw [hpost.fin_eq, hfin_f]; exact hf0
          rw [hfin_kept, hcore.send_una_eq]; exact hmax0
  -- Receive-edge bounds for `row'` (combining `ack_set` and `ack_clear`).
  have hedge_bounds' :
      row.incarnation.recv.edge.val ≤ row'.incarnation.recv.edge.val ∧
      row'.incarnation.recv.edge.val - row'.incarnation.recv.next.val ≤
        ((bufLaw laws).view row'.recv_buffer.storage).length - row'.recv_buffer.len.val ∧
      row'.incarnation.recv.edge.val - row'.incarnation.recv.next.val ≤ 1073741824 ∧
      row'.incarnation.recv.edge.val - row'.incarnation.recv.next.val ≤
        65535 * 2 ^ row'.incarnation.agreed.receive_shift.val ∧
      row'.incarnation.recv.edge.val < seq.LIMIT.val - 1 := by
    rw [hcore.recv_next_eq, hcore.recv_buffer_eq, hcore.agreed_eq]
    by_cases ha : (s'.built.plan.flags &&& arrive.ACK) ≠ 0#u8
    · obtain ⟨_, _, _, _, e1, e2, e3, e4, e5, _⟩ := hpost.ack_set ha
      exact ⟨e1, e2, e3, e4, e5⟩
    · have ha0 : (s'.built.plan.flags &&& arrive.ACK) = 0#u8 := Classical.not_not.mp ha
      obtain ⟨_, _, _, _, he⟩ := hpost.ack_clear ha0
      rw [he]; exact ⟨le_refl _, f_ed_rm, f_ed_1g, f_ed_sh, f_ed_lim⟩
  -- `row'.send.max - row'.send.una ≤ 1073741826` and `row'.send.max < LIMIT`.
  have hmax_span' : row'.send.max.val - row'.send.una.val ≤ 1073741826 ∧
      row'.send.max.val < seq.LIMIT.val := by
    dsimp only [conn.Conn.send]
    rw [hcur.max_val, hcore.send_una_eq]
    have hml : row.incarnation.send.max.val < seq.LIMIT.val := f_max_lim
    have hsp : row.incarnation.send.max.val - row.incarnation.send.una.val ≤ 1073741826 := f_max_span
    by_cases hgt : row.incarnation.send.max.val < end1.val
    · obtain ⟨hlim1, hsp1⟩ := hmax_bound hgt
      change end1.val - row.incarnation.send.una.val ≤ 1073741826 at hsp1
      exact ⟨by omega, by omega⟩
    · exact ⟨by omega, by omega⟩
  refine
    { cold_mask_sound := hpost.cold_mask_sound
      live_no_reset := fun _ => hcore.reset_eq.trans (hRows.live_no_reset at_ row hslot hnc)
      live_no_close_report := fun _ => by
        rw [hcore.reports_eq]; exact hRows.live_no_close_report at_ row hslot hnc
      est_fin_none := fun hest' => by
        obtain ⟨hest, hfeq⟩ := sent_established_fin_frame _ _ _ _ s'.clock row row' s'.built hsent ready.rto_ge hest'
        dsimp only [conn.Conn.send]; rw [hfeq]; exact hRows.est_fin_none at_ row hslot hest
      est_recv_fin := fun hest' => by
        obtain ⟨hest, hfeq⟩ := sent_established_fin_frame _ _ _ _ s'.clock row row' s'.built hsent ready.rto_ge hest'
        dsimp only [conn.Conn.recv]; rw [hcore.recv_fin_eq]; exact hRows.est_recv_fin at_ row hslot hest
      rx_shift_eq := by rw [hcore.recv_buffer_eq]; exact hRows.rx_shift_eq at_ row hslot
      retrans_limits_wf := hpost.r2_syn_ms_eq.trans (hRows.retrans_limits_wf at_ row hslot)
      syn_una_iss_sync := fun _ => by
        obtain ⟨h1, h2⟩ := hRows.syn_una_iss_sync at_ row hslot hft
        dsimp only [conn.Conn.send, conn.Conn.state] at h1 h2 ⊢
        rw [hcore.send_una_eq, hcore.send_iss_eq]
        constructor
        · intro hst'
          apply h1
          rcases hcore.state_step with e | ⟨_, e2⟩ | ⟨_, e2⟩ | ⟨_, e2⟩
          · rcases hst' with h | h <;> [exact Or.inl (e.symm.trans h); exact Or.inr (e.symm.trans h)]
          · rcases hst' with h | h <;> (rw [e2] at h; cases h)
          · rcases hst' with h | h <;> (rw [e2] at h; cases h)
          · rcases hst' with h | h <;> (rw [e2] at h; cases h)
        · intro hu
          have hst := h2 hu
          rcases hcore.state_step with e | ⟨_, e2⟩ | ⟨_, e2⟩ | ⟨e1, _⟩
          · rwa [e]
          · exact Or.inr (Or.inr (Or.inl e2))
          · exact Or.inr (Or.inr (Or.inl e2))
          · rcases hst with h | h | h | h <;> (rw [e1] at h; cases h)
      ts_offset_sync := fun _ => by
        dsimp only [conn.Conn.send_cold, conn.Conn.ends]
        rw [hpost.ts_offset_eq, hcore.ends_eq]
        exact hRows.ts_offset_sync at_ row hslot hft
      receive_shift_sync := fun _ => by
        have hss_iff : row'.incarnation.state = .SynSent ↔ row.incarnation.state = .SynSent := by
          rcases hcore.state_step with e | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩
          · rw [e]
          · constructor <;> intro h <;> [rw [e2] at h; rw [e1] at h] <;> cases h
          · constructor <;> intro h <;> [rw [e2] at h; rw [e1] at h] <;> cases h
          · constructor <;> intro h <;> [rw [e2] at h; rw [e1] at h] <;> cases h
        have h0 := hRows.receive_shift_sync at_ row hslot hft
        dsimp only [conn.Conn.agreed, conn.Conn.state] at h0 ⊢
        rw [hcore.agreed_eq]
        cases hsc : row.incarnation.agreed.scaling with
        | On =>
          rw [hsc] at h0
          have hr1 : (match row'.incarnation.state, conn.Scaling.On with | .SynSent, _ => tcpShiftFor config.receive_bytes.val | _, .On => tcpShiftFor config.receive_bytes.val | _, .Off => 0) = tcpShiftFor config.receive_bytes.val := by
            cases row'.incarnation.state <;> rfl
          have hr2 : (match row.incarnation.state, conn.Scaling.On with | .SynSent, _ => tcpShiftFor config.receive_bytes.val | _, .On => tcpShiftFor config.receive_bytes.val | _, .Off => 0) = tcpShiftFor config.receive_bytes.val := by
            cases row.incarnation.state <;> rfl
          exact h0.trans (hr2.trans hr1.symm)
        | Off =>
          rw [hsc] at h0
          by_cases h1 : row'.incarnation.state = .SynSent
          · rw [h1]; have h2 := hss_iff.mp h1; rw [h2] at h0; exact h0
          · have h2 : row.incarnation.state ≠ .SynSent := fun h => h1 (hss_iff.mpr h)
            have hr1 : (match row'.incarnation.state, conn.Scaling.Off with | .SynSent, _ => tcpShiftFor config.receive_bytes.val | _, .On => tcpShiftFor config.receive_bytes.val | _, .Off => 0) = 0 := by
              cases hs' : row'.incarnation.state <;> first | rfl | exact absurd hs' h1
            have hr2 : (match row.incarnation.state, conn.Scaling.Off with | .SynSent, _ => tcpShiftFor config.receive_bytes.val | _, .On => tcpShiftFor config.receive_bytes.val | _, .Off => 0) = 0 := by
              cases hs : row.incarnation.state <;> first | rfl | exact absurd hs h2
            exact h0.trans (hr2.trans hr1.symm)
      pre_sync_clean := by
        refine ⟨fun hc => absurd hc hnc', fun hl => absurd hl hnl', fun hss' => ?_⟩
        have hss : row.incarnation.state = .SynSent := by
          change row'.incarnation.state = .SynSent at hss'
          rcases hcore.state_step with e | ⟨_, e2⟩ | ⟨_, e2⟩ | ⟨_, e2⟩
          · exact e.symm.trans hss'
          · rw [e2] at hss'; cases hss'
          · rw [e2] at hss'; cases hss'
          · rw [e2] at hss'; cases hss'
        obtain ⟨p1, p2, p3, p4, p5⟩ := (hRows.pre_sync_clean at_ row hslot).2.2 hss
        dsimp only [conn.Conn.recv, conn.Conn.send, conn.Conn.agreed] at p1 p3 p4 ⊢
        refine ⟨hcore.recv_fin_eq.trans p1, by rw [hcore.recv_buffer_eq]; exact p2, ?_,
          by rw [hcore.agreed_eq]; exact p4, by rw [hcore.early_eq]; exact p5⟩
        rw [hcur.max_val, hcore.send_iss_eq]
        apply Nat.max_le.mpr
        refine ⟨?_, p3⟩
        rw [hcur.end_val]
        by_cases hsyn_b : (((s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8) = true
        · obtain ⟨hseq_i, htxt0, hfin0⟩ := hff.syn_at_iss (hbit1_of_syn hsyn_b)
          have hfin_f : (((s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = false := by
            have hf0 : (s'.built.plan.flags &&& arrive.FIN) = 0#u8 := by
              apply UScalar.eq_of_val_eq; rw [UScalar.val_and]
              have hf1 : arrive.FIN.val = 2 ^ 0 := by unfold arrive.FIN; decide
              rw [hf1, Nat.and_two_pow, hfin0]; rfl
            rw [(syn_fin_fin_eq _).mpr hf0]; decide
          rw [hsyn_b, hfin_f, hseq_i, htxt0]; simp
        · have hsyn_f : (((s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8) = false :=
            Bool.eq_false_iff.mpr hsyn_b
          by_cases hfin_b : (((s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = true
          · exfalso
            have hbit0 := hbit0_of_fin hfin_b
            have hbit0_f := (hff.synSent_only hss).2.1
            rw [hbit0_f] at hbit0; cases hbit0
          · have hfin_f : (((s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = false :=
              Bool.eq_false_iff.mpr hfin_b
            have htxt0 : s'.built.plan.text.val = 0 := by rw [(hff.synSent_only hss).1]; rfl
            rw [hsyn_f, hfin_f, htxt0]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
            exact le_trans ready.plan_facts.seq_le_max p3
      send_max_le_buf := fun _ => hsend_max_buf'
      reopen_no_syn_data := fun y m h =>
        hRows.reopen_no_syn_data nm hrm0.in_names inc (by rw [hcs_nm]; simp) y m h
      listen_start_clean := fun hls => absurd hls (nextStart_ne_listen inc2 hrm'.not_ended)
      all_syns_ws := fun hncr => by
        refine ⟨hrm'.our_syns_ws hncr, ?_⟩
        rw [hproto', TcpLayerTopTimersSendRfc.peerSyns_snoc_sent]
        have hncr0 : crossingSyns inc.proto = false := by
          cases hc : crossingSyns inc.proto with
          | false => rfl
          | true =>
            exfalso
            unfold crossingSyns at hc hncr
            rw [hproto', TcpLayerTopTimersSendRfc.rxs_snoc_sent, TcpLayerTopTimersSendRfc.ourSyns_snoc_sent] at hncr
            simp only [Bool.and_eq_true] at hc
            cases hsyn : tx.seg.isSyn <;> simp [hsyn, hc.1, hc.2] at hncr
        exact (hRows.all_syns_ws nm hrm0.in_names inc (by rw [hcs_nm]; simp) hncr0).2
      slot_wf := by
        refine ⟨by rw [hcore.recv_buffer_eq]; exact w_rb,
          by rw [hcore.send_buffer_eq]; exact w_sb,
          by rw [hcore.recv_buffer_eq]; exact w_rc,
          by rw [hcore.send_buffer_eq]; exact w_sc,
          by rw [hcore.early_eq]; exact w_er,
          by rw [hcore.sacked_eq]; exact w_sr,
          ?_, ?_,
          by dsimp only [conn.Conn.ack_delay_ms]; rw [hcore.settings_eq]; exact w_ackd,
          by dsimp only [conn.Conn.challenge]; rw [hcore.challenge_eq, hcore.settings_eq]; exact w_chal,
          by dsimp only [conn.Conn.keep_alive_ms]; rw [hcore.settings_eq]; exact w_ka,
          by dsimp only [conn.Conn.user_timeout_ms]; rw [hcore.settings_eq]; exact w_ut,
          by dsimp only [conn.Conn.idle, conn.Conn.keep_alive_ms, conn.Conn.user_timeout_ms]; rw [hcore.idle_eq, hcore.settings_eq]; exact w_idl,
          fun hc => absurd hc hnc',
          fun hl => absurd hl hnl',
          fun _ => ?_⟩
        · -- `SackBoardInv`
          obtain ⟨sb1, sb2, sb3⟩ := w_sack
          refine ⟨by rw [hcore.sacked_eq]; exact sb1, by rw [hcore.sacked_eq]; exact sb2, fun r hr => ?_⟩
          rw [hcore.sacked_eq] at hr
          obtain ⟨r1, r2⟩ := sb3 r hr
          rw [hcore.send_una_eq, hcur.max_val]
          exact ⟨r1, le_trans r2 (Nat.le_max_right _ _)⟩
        · -- `RunsInv` (receive window `edge` only grows!)
          obtain ⟨rn1, rn2, rn3⟩ := w_early
          refine ⟨by rw [hcore.early_eq]; exact rn1, by rw [hcore.early_eq]; exact rn2, fun r hr => ?_⟩
          rw [hcore.early_eq] at hr
          obtain ⟨r1, r2⟩ := rn3 r hr
          dsimp only [conn.Conn.recv] at r1 r2 ⊢
          rw [hcore.recv_next_eq, hcore.recv_buffer_eq]
          have hedge_le := hedge_bounds'.1
          exact ⟨r1, by omega⟩
        · -- `HasFourTuple` 30-tuple
          dsimp only [conn.Conn.send, conn.Conn.recv, conn.Conn.agreed, conn.Conn.rtt,
            conn.Conn.rtt_config, conn.Conn.keep_alive_from, conn.Conn.retrans,
            conn.Conn.outstanding_since, conn.Conn.last_heard, conn.Conn.congestion, conn.Conn.cc]
          refine ⟨by rw [hcore.send_iss_eq]; exact f_iss_cy,
            by rw [hcore.send_iss_eq, hcore.send_una_eq]; exact f_iss_una,
            by rw [hcore.send_una_eq, hcur.next_val]; split; exact f_una_nxt; exact le_trans f_una_nxt (Nat.le_max_right _ _),
            by rw [hcur.next_val, hcur.max_val]; have : row.incarnation.send.next.val ≤ row.incarnation.send.max.val := f_nxt_max; split <;> omega,
            hmax_span'.2, hmax_span'.1,
            by rw [hcore.send_window_eq]; exact f_wnd,
            by rw [hcore.send_max_window_eq]; exact f_mwnd,
            by rw [hcore.agreed_eq]; exact f_ssh,
            by rw [hcore.agreed_eq]; exact f_rsh,
            by rw [hcore.recv_irs_eq]; exact f_irs_cy,
            by rw [hcore.recv_irs_eq, hcore.recv_next_eq]; exact f_irs_nxt,
            by rw [hcore.recv_next_eq]; exact le_trans f_nxt_ed hedge_bounds'.1,
            hedge_bounds'.2.2.1, hedge_bounds'.2.2.2.1, hedge_bounds'.2.2.2.2,
            by rw [hcore.rtt_config_eq]; exact f_rtt_cfg,
            by rw [hcore.rtt_eq]; exact f_rtt_b,
            by rw [hcore.rtt_eq]; exact f_rto_lo,
            by rw [hcore.rtt_eq]; exact f_rto_hi,
            ?_, ?_, ?_,
            by rw [hcore.last_heard_eq, hcore.now_eq]; exact f_lh,
            by refine ⟨?_, ?_⟩
               · dsimp only [conn.Conn.ends, conn.Conn.tx_base_sum]; rw [hcore.ends_eq, hcore.tx_base_sum_eq]; exact f_tx.1
               · dsimp only [conn.Conn.ends, conn.Conn.tx_max_len]; rw [hcore.ends_eq, hcore.tx_max_len_eq]; exact f_tx.2,
            by rw [hpost.congestion_eq, hpost.cc_eq]; exact f_cong,
            hfin_slot',
            hedge_bounds'.2.1,
            by rw [hcore.now_eq, hnow]; exact hpost.probe_since_ok (by rw [← hnow]; exact f_ps),
            inc2, hlast_nm, by rw [hid]; exact hrm', by rw [hcore.generation_eq]; exact f_gen⟩
          · -- `keep_alive_from ≤ now`
            rw [hcore.now_eq]
            cases hi : row.incarnation.idle
            · rw [(hpost.idle_off hi).2.2.2.2.2.1]; exact f_kaf
            · rcases (hpost.idle_on hi).2.2.2.1 with h1 | h2
              · rw [h1]; exact f_kaf
              · rw [h2, hnow]
          · -- `una_since ≤ now`
            rw [hcore.now_eq, hnow]; exact hpost.una_since_le (by rw [← hnow]; exact f_us)
          · -- `outstanding_since ≤ now`
            rw [hcore.now_eq]
            cases hi : row.incarnation.idle
            · rw [(hpost.idle_off hi).2.2.2.2.2.2]; exact f_os
            · rcases (hpost.idle_on hi).2.2.2.2.1 with h1 | h2
              · rw [h1]; exact f_os
              · rw [h2, hnow]
      closed_inc_ended := fun hnot_own => by
        exfalso
        exact hnot_own ⟨at_, row', hslot'', hnc', rfl, by rw [hid]; exact hrm'⟩
      reopen_saved_sync := fun _ hftw' => by
        have hact0 : ActiveRowInc mem laws s' cs l at_ row inc :=
          ⟨hslot, hnc, by rw [hcs_nm]; simp, hrm0⟩
        have hsr' : row'.state = .SynReceived := by
          by_cases hfin_b : (((s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = true
          · rw [hpost.reopen_eq, hfin_b] at hftw'
            simp only [↓reduceIte] at hftw'
            cases hst0 : row.incarnation.state <;> simp only [hst0] at hftw'
            case SynReceived =>
              split at hftw' <;> simp_all
            all_goals
              have hsr0 := (hRows.reopen_saved_sync at_ row inc hact0 hftw').1
              change row.incarnation.state = .SynReceived at hsr0
              rw [hst0] at hsr0; cases hsr0
          · have hfin_f : (((s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = false :=
              Bool.eq_false_iff.mpr hfin_b
            have hre_eq : row'.reopen = row.reopen := by rw [hpost.reopen_eq, hfin_f]; rfl
            have hst_eq : row'.state = row.state := by change row'.incarnation.state = _; rw [hpost.state_eq, hfin_f]; rfl
            rw [hre_eq] at hftw'
            rw [hst_eq]
            exact (hRows.reopen_saved_sync at_ row inc hact0 hftw').1
        have hsr0 : row.state = .SynReceived := by
          change row'.incarnation.state = .SynReceived at hsr'
          change row.incarnation.state = .SynReceived
          rcases hcore.state_step with e | ⟨_, e2⟩ | ⟨_, e2⟩ | ⟨_, e2⟩
          · exact e.symm.trans hsr'
          · rw [e2] at hsr'; cases hsr'
          · rw [e2] at hsr'; cases hsr'
          · rw [e2] at hsr'; cases hsr'
        have hfin_f : (((s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = false := by
          cases hf : (((s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8)
          · rfl
          · have := hpost.state_eq; rw [hf] at this; simp only [↓reduceIte, show row.incarnation.state = .SynReceived from hsr0] at this
            change row'.incarnation.state = .SynReceived at hsr'; rw [this] at hsr'; cases hsr'
        have hre_eq : row'.reopen = row.reopen := by rw [hpost.reopen_eq, hfin_f]; rfl
        have hftw0 : row.reopen.from_tw = true := hre_eq ▸ hftw'
        obtain ⟨_, hst_reop, saved, pre, prev, hsaved, hcs_split, hbody, hbodySeat⟩ :=
          hRows.reopen_saved_sync at_ row inc hact0 hftw0
        have hinit_eq : init = pre ++ [prev] := by
          have h1 : init ++ [inc] = (pre ++ [prev]) ++ [inc] := by
            simpa [List.append_assoc] using hcs_nm.symm.trans hcs_split
          exact List.append_inj_left' h1 rfl
        have hseat' : TcpLayerTopInv.ReopenSeatIss row' := by
          unfold TcpLayerTopInv.ReopenSeatIss at hbodySeat ⊢
          rcases hbodySeat with ⟨hdue, hmx⟩ | hlt
          · exact (ready.syn_seated ⟨hdue, Or.inr hsr0, hmx⟩).elim
          · refine Or.inr ?_
            rw [show row'.send.iss = row.send.iss from hcore.send_iss_eq,
              show row'.reopen.prev_max = row.reopen.prev_max by rw [hre_eq]]
            exact hlt
        refine ⟨hsr', hst_reop, saved, pre, prev, hre_eq.symm ▸ hsaved, ?_, ?_, hseat'⟩
        · rw [hid]
          simp [cs', TcpLayerTopTimersTickReads.csAppend, TcpLayerTopTimersTickReads.extendMany,
            Inc.appendOwn, inc2, hinit_eq, List.append_assoc]
        · dsimp only [TcpLayerTopTimersTickSlot.ReopenBody, conn.Conn.ends, inc2] at hbody ⊢
          have hlc : ∀ {α : Type} (f : UserCall → Option α),
              lastCall (entries inc.log ++ [.sent tx more]) f = lastCall (entries inc.log) f :=
            fun f => TcpLayerTopHandshakeSynRecvRstObsEnd.lastCall_snoc_sent (entries inc.log) tx more f
          have hset : ∀ defaults,
              Settings.read defaults (entries inc.log ++ [.sent tx more]) = Settings.read defaults (entries inc.log) :=
            fun d => by simp only [Settings.read, hlc]
          have hent_inc2 : entries (Inc.appendOwn inc [.entry (.sent tx more)]).log =
              entries inc.log ++ [.sent tx more] := by
            rw [appendOwn_entries]; rfl
          rw [hre_eq, hcore.settings_eq, hcore.ends_eq, hcore.recv_buffer_eq, hcore.now_eq,
            TcpLayerTopFrame.appendOwn_pair, hent_inc2]
          simp only [nagleOn, settingsNow, cubicOn, r2Now, userTimeoutNow, keepAliveNow,
            reportsOn, diffservNow, ttlNow, hlc, hset] at hbody ⊢
          exact hbody }

/-- `twAnchor` is unchanged by appending a `.sent` event once already in `TIME-WAIT`. -/
private theorem twAnchor_snoc_sent_in_tw (a : Agreed) (p : List Event) (tx : Tx)
    (htw : timeWait a p = true) :
    twAnchor a (p ++ [.sent tx]) = twAnchor a p := by
  unfold twAnchor
  rw [TcpLayerTopHandshakeReclaim.withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  dsimp only
  split <;> simp [htw]

/-- `keepAliveDeadline` strictly below `seq.FAR` implies full eligibility and strict progress. -/
private theorem keepAliveDeadline_lt_far {B E : Type} (row' : conn.Conn B E)
    (hlt : keepAliveDeadline row' < seq.FAR.val)
    (hka_pos : row'.keep_alive_ms ≠ seq.FAR → 1 ≤ row'.keep_alive_ms.val) :
    row'.keep_alive_ms ≠ seq.FAR ∧
    row'.keep_alive_owed = conn.KeepAlive.No ∧
    (row'.state = .Established ∨ row'.state = .CloseWait ∨ row'.state = .FinWait2) ∧
    row'.send.max = row'.send.una ∧
    row'.keep_alive_from.val < keepAliveDeadline row' := by
  unfold keepAliveDeadline at hlt ⊢
  dsimp only at hlt ⊢
  split_ifs at hlt ⊢ with hcond hpr
  · exact absurd hlt (Nat.lt_irrefl _)
  · have hka_ne : row'.keep_alive_ms ≠ seq.FAR := fun h => hcond (Or.inl h)
    have helig : row'.state = .Established ∨ row'.state = .CloseWait ∨ row'.state = .FinWait2 := by
      cases hs : row'.state <;> simp [hs] at hcond ⊢
    have hmu : row'.send.max = row'.send.una :=
      Classical.not_not.mp (fun h => hcond (Or.inr (Or.inr (Or.inl h))))
    have howed : row'.keep_alive_owed = conn.KeepAlive.No := by
      cases ho : row'.keep_alive_owed <;> simp [ho] at hcond ⊢
    have h1 := hka_pos hka_ne
    exact ⟨hka_ne, howed, helig, hmu, by omega⟩
  · have hka_ne : row'.keep_alive_ms ≠ seq.FAR := fun h => hcond (Or.inl h)
    have helig : row'.state = .Established ∨ row'.state = .CloseWait ∨ row'.state = .FinWait2 := by
      cases hs : row'.state <;> simp [hs] at hcond ⊢
    have hmu : row'.send.max = row'.send.una :=
      Classical.not_not.mp (fun h => hcond (Or.inr (Or.inr (Or.inl h))))
    have howed : row'.keep_alive_owed = conn.KeepAlive.No := by
      cases ho : row'.keep_alive_owed <;> simp [ho] at hcond ⊢
    have h1 := hka_pos hka_ne
    exact ⟨hka_ne, howed, helig, hmu, by omega⟩

/-- `userTimeoutDeadline` strictly below `seq.FAR` implies full activity and strict progress. -/
private theorem userTimeoutDeadline_lt_far {B E : Type} (row' : conn.Conn B E)
    (hlt : userTimeoutDeadline row' < seq.FAR.val)
    (hft' : HasFourTuple row'.state)
    (hut_pos : row'.user_timeout_ms ≠ seq.FAR → 1 ≤ row'.user_timeout_ms.val) :
    row'.user_timeout_ms ≠ seq.FAR ∧
    HasFourTuple row'.state ∧
    ¬ (row'.send.window = 0#u64 ∧ row'.probe_answered = conn.Answered.Yes ∧
       row'.send.una ≠ row'.send.iss) ∧
    (row'.send.una.val < row'.send.max.val ∨
     (row'.keep_alive_ms ≠ seq.FAR ∧ 2 ≤ row'.probes_unanswered.val)) ∧
    min row'.outstanding_since.val row'.last_heard.val < userTimeoutDeadline row' := by
  unfold userTimeoutDeadline at hlt ⊢
  dsimp only at hlt ⊢
  split_ifs at hlt ⊢ with hc1 hc2 hc3 hc4
  · exact absurd hlt (Nat.lt_irrefl _)
  · exact absurd hlt (Nat.lt_irrefl _)
  · have hut_ne : row'.user_timeout_ms ≠ seq.FAR := fun h => hc1 (Or.inl h)
    have h1 := hut_pos hut_ne
    have hnot_zwp : ¬ (row'.send.window = 0#u64 ∧ row'.probe_answered = conn.Answered.Yes ∧
        row'.send.una ≠ row'.send.iss) := by
      rintro ⟨hw0, hpa, hne_ui⟩
      exact hc2 ⟨hw0, by rw [hpa], beq_false_of_ne hne_ui⟩
    exact ⟨hut_ne, hft', hnot_zwp, Or.inl hc3, by omega⟩
  · have hut_ne : row'.user_timeout_ms ≠ seq.FAR := fun h => hc1 (Or.inl h)
    have h1 := hut_pos hut_ne
    have hnot_zwp : ¬ (row'.send.window = 0#u64 ∧ row'.probe_answered = conn.Answered.Yes ∧
        row'.send.una ≠ row'.send.iss) := by
      rintro ⟨hw0, hpa, hne_ui⟩
      exact hc2 ⟨hw0, by rw [hpa], beq_false_of_ne hne_ui⟩
    exact ⟨hut_ne, hft', hnot_zwp, Or.inr hc4, by omega⟩
  · exact absurd hlt (Nat.lt_irrefl _)

/-- **100% unconditional `ChangedNotBefore` discharge** across `Layer.emit`. -/
theorem changedNotBefore_after_emit {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s' s'' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {at_ : Usize}
    {row row' : conn.Conn Bf Rn} {init : List (Inc Msg)} {inc : Inc Msg}
    {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
    {tx : Tx} {more : SendMore} {end1 : U64}
    (hRows : RowsInv mem laws config key s' cs l)
    (hNB : NotBeforeInv mem laws s' cs l)
    (hslot : SlotSome mem s' at_ row)
    (_hclk : s''.clock = s'.clock)
    (ready : PreparedRowReady mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row s'.built hd.len)
    (hnow : row.now = s'.clock)
    (hsent : output.Conn.sent mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row s'.built s'.clock = ok row')
    (hcore : SentCorePreserved row row')
    (hcur : SentCursor row s'.built.plan row' end1)
    (hpost : SentPost (bufLaw laws) row row' s'.built s'.clock end1)
    (hcs_nm : cs (slotRecordId at_ row) = init ++ [inc])
    (hrm0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    (_hrm' : RowMatchesInc (bufLaw laws) (runsLaw laws)
      (l ++ emitCallsEvs (slotRecordId at_ row) inc.pair s'.clock.val tx more emitAuxNil)
      (slotRecordId at_ row) row' (Inc.appendOwn inc [.entry (.sent tx more)])) :
    let nm := slotRecordId at_ row
    let evs := emitCallsEvs nm inc.pair s'.clock.val tx more emitAuxNil
    let sfx : List (Ev Msg) := [.entry (.sent tx more)]
    let inc2 := Inc.appendOwn inc sfx
    let cs' := TcpLayerTopTimersTickReads.csAppend cs nm init inc sfx
    ChangedNotBefore mem laws s'' cs' (l ++ evs) at_ row' inc2 := by
  intro nm evs sfx inc2 cs'
  have hft : HasFourTuple row.state := ready.live
  have hft' : HasFourTuple row'.state := hcore.hasFourTuple_iff.mpr hft
  have hnc : row.state ≠ .Closed := fun hc => by rw [hc] at hft; exact hft
  have hact0 : ActiveRowInc mem laws s' cs l at_ row inc :=
    ⟨hslot, hnc, by rw [hcs_nm]; simp, hrm0⟩
  have hwf0 := hRows.slot_wf at_ row hslot
  obtain ⟨_, _, _, _, _, _, _, _, _, _, w_ka, w_ut, w_idl, _, _, w_ft0⟩ := hwf0
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, f_rto_lo, f_rto_hi,
    f_kaf, _, f_os, f_lh, _, _, _, _, _, _, _, _, _⟩ := w_ft0 hft
  have hfar_val : seq.FAR.val = 18446744073709551615 := TcpLayerTopTimersTickRow.seq_FAR_nat
  have hu64_max : U64.max = 18446744073709551615 := by simp [U64.max, UScalar.max, U64.numBits]
  have htw_iff : row'.state = .TimeWait ↔ row.state = .TimeWait := by
    rcases hcore.state_step with e | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩
    · dsimp only [conn.Conn.state]; rw [e]
    · constructor <;> intro h <;> [change row'.incarnation.state = .TimeWait at h; change row.incarnation.state = .TimeWait at h] <;>
        [rw [e2] at h; rw [e1] at h] <;> cases h
    · constructor <;> intro h <;> [change row'.incarnation.state = .TimeWait at h; change row.incarnation.state = .TimeWait at h] <;>
        [rw [e2] at h; rw [e1] at h] <;> cases h
    · constructor <;> intro h <;> [change row'.incarnation.state = .TimeWait at h; change row.incarnation.state = .TimeWait at h] <;>
        [rw [e2] at h; rw [e1] at h] <;> cases h
  have hproto' : inc2.proto = inc.proto ++ [.sent tx] := by rw [appendOwn_proto]; rfl
  have hag' : inc2.agreed = inc.agreed := TcpLayerTopFrame.appendOwn_agreed _ _
  have hidle_kaf' : row'.keep_alive_from.val ≤ row'.now.val := by
    dsimp only [conn.Conn.keep_alive_from]
    rw [hcore.now_eq]
    cases hi : row.incarnation.idle
    · rw [(hpost.idle_off hi).2.2.2.2.2.1]; exact f_kaf
    · rcases (hpost.idle_on hi).2.2.2.1 with h1 | h2
      · rw [h1]; exact f_kaf
      · rw [h2, hnow]
  have hidle_os' : row'.outstanding_since.val ≤ row'.now.val := by
    dsimp only [conn.Conn.outstanding_since]
    rw [hcore.now_eq]
    cases hi : row.incarnation.idle
    · rw [(hpost.idle_off hi).2.2.2.2.2.2]; exact f_os
    · rcases (hpost.idle_on hi).2.2.2.2.1 with h1 | h2
      · rw [h1]; exact f_os
      · rw [h2, hnow]
  have hidle_lh' : row'.last_heard.val ≤ row'.now.val := by
    dsimp only [conn.Conn.last_heard]
    rw [hcore.last_heard_eq, hcore.now_eq]; exact f_lh
  refine
    { rto_floor := fun _ hne => ?_
      persist_floor := fun _ hne => ?_
      persist_at_una := fun _ hne => ?_
      time_wait_exact := fun _ htw' => ?_
      time_wait_only := fun hntw' => ?_
      user_timeout_valid := fun hut => ?_
      idle_positive_and_eligible := fun hid => ?_
      idle_deadlines_exact := ?_
      rtt_min_floor := by
        dsimp only [conn.Conn.rtt_config]; rw [hcore.rtt_config_eq]; exact hNB.rtt_min_floor at_ row hslot
      timers_wake_eq := hpost.wake_eq (hNB.timers_wake_eq at_ row hslot) }
  · -- `rto_floor`
    obtain ⟨_, _, hret, _, _⟩ := sent_retransmit_timer _ _ _ _ s'.clock row row' s'.built ready.rto_ge hsent
    dsimp only [conn.Conn.timers, conn.Conn.rtt] at hne ⊢
    rcases hret with hkept | halloc
    · rw [hcore.now_eq, hcore.rtt_eq, hkept]
      exact hNB.rto_floor at_ row inc hact0 (by dsimp only [conn.Conn.timers]; rwa [← hkept])
    · refine ⟨s'.clock.val, by rw [hcore.now_eq, hnow], ?_⟩
      have hrto : 1000 ≤ row.incarnation.rtt.rto.val := ready.rto_ge
      have hne_v : row'.incarnation.timers.retransmit.val ≠ seq.FAR.val :=
        fun h => hne (UScalar.eq_of_val_eq h)
      rw [halloc, hu64_max, hfar_val] at hne_v ⊢
      rw [hcore.rtt_eq]
      omega
  · -- `persist_floor`
    have hp := hpost.persist_eq
    dsimp only at hp
    dsimp only [conn.Conn.timers] at hne ⊢
    by_cases hclr : (row'.send_buffer.len.val - (row'.incarnation.send.next.val - row'.incarnation.send.una.val) = 0 ∨
        row'.incarnation.send.next ≠ row'.incarnation.send.una)
    · exact absurd (hp.1 hclr) hne
    · have hpos : 0 < row'.send_buffer.len.val - (row'.incarnation.send.next.val - row'.incarnation.send.una.val) ∧
          row'.incarnation.send.next = row'.incarnation.send.una := by
        refine ⟨?_, Classical.not_not.mp (fun hne_nu => hclr (Or.inr hne_nu))⟩
        have hnz : row'.send_buffer.len.val - (row'.incarnation.send.next.val - row'.incarnation.send.una.val) ≠ 0 :=
          fun h0 => hclr (Or.inl h0)
        omega
      rcases hp.2 hpos with ⟨hkept, hne0, _⟩ | harm
      · rw [hcore.now_eq, hkept]
        exact hNB.persist_floor at_ row inc hact0 hne0
      · refine ⟨s'.clock.val, by rw [hcore.now_eq, hnow], ?_⟩
        have hne_v : row'.incarnation.timers.persist.val ≠ seq.FAR.val :=
          fun h => hne (UScalar.eq_of_val_eq h)
        have hpd_ge : 1 ≤ TcpLayerTopTimersEmitRow.persistDelay row' := by
          unfold TcpLayerTopTimersEmitRow.persistDelay
          rw [hcore.rtt_eq]
          have hsws : output.SWS_OVERRIDE_MS.val = 1000 := by unfold output.SWS_OVERRIDE_MS; decide
          have hrto : 1000 ≤ row.incarnation.rtt.rto.val := ready.rto_ge
          split <;> omega
        rw [harm]
        exact Nat.le_min.mpr ⟨(Nat.min_le_left _ _).trans (Nat.add_le_add_left hpd_ge _), Nat.min_le_right _ _⟩
  · -- `persist_at_una`
    have hp := hpost.persist_eq
    dsimp only at hp
    dsimp only [conn.Conn.timers, conn.Conn.send] at hne ⊢
    left
    by_contra hne_nu
    exact hne (hp.1 (Or.inr hne_nu))
  · -- `time_wait_exact`
    have htw : row.state = .TimeWait := htw_iff.mp htw'
    have htw_proto : timeWait inc.agreed inc.proto = true := by
      have hst0 := hrm0.state_sync hft
      rw [htw] at hst0
      exact (by simpa using hst0 : timeWait inc.agreed inc.proto = true ∧ _).1
    dsimp only [conn.Conn.timers, conn.Conn.tw_at_far]
    rw [hag', hproto', twAnchor_snoc_sent_in_tw _ _ _ htw_proto,
      hcore.time_wait_eq, hcore.tw_at_far_eq]
    exact hNB.time_wait_exact at_ row inc hact0 htw
  · -- `time_wait_only`
    dsimp only [conn.Conn.timers, conn.Conn.tw_at_far]
    rw [hcore.time_wait_eq, hcore.tw_at_far_eq]
    exact hNB.time_wait_only at_ row hslot (fun htw => hntw' (htw_iff.mpr htw))
  · -- `user_timeout_valid`
    dsimp only [conn.Conn.user_timeout_at, conn.Conn.user_timeout_ms, conn.Conn.keep_alive_ms,
      conn.Conn.send, conn.Conn.probes_unanswered] at hut ⊢
    cases hi : row.incarnation.idle with
    | Off =>
      obtain ⟨_, hut_eq, _, _, hpr_eq, _, _⟩ := hpost.idle_off hi
      rw [hut_eq] at hut
      obtain ⟨h1, _, h3⟩ := hNB.user_timeout_valid at_ row hslot hut
      refine ⟨by rw [hcore.settings_eq]; exact h1, hft', ?_⟩
      rcases h3 with hlt | ⟨hka, hpr⟩
      · left; dsimp only [conn.Conn.send] at hlt; rw [hcore.send_una_eq, hcur.max_val]; omega
      · right; rw [hcore.settings_eq, hpr_eq]; exact ⟨hka, hpr⟩
    | On =>
      have hut_val := (hpost.idle_on hi).2.1
      have hlt_far : row'.incarnation.user_timeout_at.val < seq.FAR.val := by
        have hle : row'.incarnation.user_timeout_at.val ≤ seq.FAR.val := by
          have := row'.incarnation.user_timeout_at.hBounds; rw [hfar_val]; simp [UScalarTy.numBits] at this; omega
        have hne_v : row'.incarnation.user_timeout_at.val ≠ seq.FAR.val := fun h => hut (UScalar.eq_of_val_eq h)
        omega
      rw [hut_val] at hlt_far
      have hut_pos : row'.user_timeout_ms ≠ seq.FAR → 1 ≤ row'.user_timeout_ms.val := by
        dsimp only [conn.Conn.user_timeout_ms]
        rw [hcore.settings_eq]; intro h; rcases w_ut with h0 | ⟨h1, _⟩; exact absurd h0 h; exact h1
      obtain ⟨hut_ne, _, _, hdisj, _⟩ := userTimeoutDeadline_lt_far row' hlt_far hft' hut_pos
      exact ⟨hut_ne, hft', hdisj⟩
  · -- `idle_positive_and_eligible`
    cases hi : row.incarnation.idle with
    | Off =>
      have hi_eq := (hpost.idle_off hi).2.2.1
      dsimp only [conn.Conn.timers] at hid
      rw [hi_eq] at hid
      obtain ⟨h1, _, h3, _⟩ := hNB.idle_deadlines_exact at_ row hslot
      obtain ⟨hka_f, hut_f, _⟩ := h3 hi
      exfalso; apply hid; apply UScalar.eq_of_val_eq
      dsimp only [conn.Conn.timers, conn.Conn.keep_alive_at, conn.Conn.user_timeout_at] at h1 hka_f hut_f
      rw [h1, hka_f, hut_f, Nat.min_self]
    | On =>
      obtain ⟨hka_dl, hut_dl, hid_min, _, _, _⟩ := hpost.idle_on hi
      have hlt_far : row'.incarnation.timers.idle.val < seq.FAR.val := by
        dsimp only [conn.Conn.timers] at hid
        have hle : row'.incarnation.timers.idle.val ≤ seq.FAR.val := by
          have := row'.incarnation.timers.idle.hBounds; rw [hfar_val]; simp [UScalarTy.numBits] at this; omega
        have hne_v : row'.incarnation.timers.idle.val ≠ seq.FAR.val := fun h => hid (UScalar.eq_of_val_eq h)
        omega
      rw [hid_min] at hlt_far
      have hka_pos : row'.keep_alive_ms ≠ seq.FAR → 1 ≤ row'.keep_alive_ms.val := by
        dsimp only [conn.Conn.keep_alive_ms]
        rw [hcore.settings_eq]; intro h; rcases w_ka with h0 | ⟨h1, _⟩; exact absurd h0 h; exact h1
      have hut_pos : row'.user_timeout_ms ≠ seq.FAR → 1 ≤ row'.user_timeout_ms.val := by
        dsimp only [conn.Conn.user_timeout_ms]
        rw [hcore.settings_eq]; intro h; rcases w_ut with h0 | ⟨h1, _⟩; exact absurd h0 h; exact h1
      have hka_arm : row'.incarnation.keep_alive_at.val < seq.FAR.val →
          (row'.keep_alive_at ≠ seq.FAR ∧ row'.keep_alive_ms ≠ seq.FAR ∧
           row'.keep_alive_owed = conn.KeepAlive.No ∧
           (row'.state = .Established ∨ row'.state = .CloseWait ∨ row'.state = .FinWait2) ∧
           row'.send.max = row'.send.una) ∧
          row'.keep_alive_from.val < row'.incarnation.keep_alive_at.val := by
        intro hlt
        obtain ⟨hka_ne, howed, helig, hmu, hprog⟩ :=
          keepAliveDeadline_lt_far row' (hka_dl ▸ hlt) hka_pos
        exact ⟨⟨fun h => by dsimp only [conn.Conn.keep_alive_at] at h; rw [h] at hlt; exact absurd hlt (Nat.lt_irrefl _),
          hka_ne, howed, helig, hmu⟩, hka_dl.symm ▸ hprog⟩
      have hut_arm : row'.incarnation.user_timeout_at.val < seq.FAR.val →
          (row'.user_timeout_at ≠ seq.FAR ∧ row'.user_timeout_ms ≠ seq.FAR ∧
           HasFourTuple row'.state ∧
           ¬ (row'.send.window = 0#u64 ∧ row'.probe_answered = conn.Answered.Yes ∧
              row'.send.una ≠ row'.send.iss) ∧
           (row'.send.una.val < row'.send.max.val ∨
            (row'.keep_alive_ms ≠ seq.FAR ∧ 2 ≤ row'.probes_unanswered.val))) ∧
          min row'.outstanding_since.val row'.last_heard.val < row'.incarnation.user_timeout_at.val := by
        intro hlt
        obtain ⟨hut_ne, _, hnz, hdisj, hprog⟩ :=
          userTimeoutDeadline_lt_far row' (hut_dl ▸ hlt) hft' hut_pos
        exact ⟨⟨fun h => by dsimp only [conn.Conn.user_timeout_at] at h; rw [h] at hlt; exact absurd hlt (Nat.lt_irrefl _),
          hut_ne, hft', hnz, hdisj⟩, hut_dl.symm ▸ hprog⟩
      have h_elig : IdleEligibleOrUserTimeoutActive row' := by
        refine ⟨by dsimp only [conn.Conn.idle]; rw [hcore.idle_eq]; exact hi, ?_⟩
        by_cases hka_lt : row'.incarnation.keep_alive_at.val < seq.FAR.val
        · exact Or.inl (hka_arm hka_lt).1
        · exact Or.inr (hut_arm (by omega)).1
      refine ⟨h_elig, min row'.keep_alive_from.val (min row'.outstanding_since.val row'.last_heard.val),
        by omega, ?_⟩
      dsimp only [conn.Conn.timers]
      rw [hid_min]
      apply Nat.lt_min.mpr
      constructor
      · by_cases hka_lt : row'.incarnation.keep_alive_at.val < seq.FAR.val
        · have := (hka_arm hka_lt).2; omega
        · have := (hut_arm (by omega)).2; omega
      · by_cases hut_lt : row'.incarnation.user_timeout_at.val < seq.FAR.val
        · have := (hut_arm hut_lt).2; omega
        · have := (hka_arm (by omega)).2; omega
  · -- `idle_deadlines_exact`
    dsimp only [conn.Conn.timers, conn.Conn.keep_alive_at, conn.Conn.user_timeout_at,
      conn.Conn.keep_alive_ms, conn.Conn.keep_alive_owed, conn.Conn.idle]
    cases hi : row.incarnation.idle with
    | Off =>
      obtain ⟨h1, h2, h3, h4, _, _, _⟩ := hpost.idle_off hi
      obtain ⟨d1, d2, d3, _⟩ := hNB.idle_deadlines_exact at_ row hslot
      dsimp only [conn.Conn.timers, conn.Conn.keep_alive_at, conn.Conn.user_timeout_at,
        conn.Conn.keep_alive_ms, conn.Conn.keep_alive_owed, conn.Conn.idle] at d1 d2 d3
      refine ⟨by rw [h1, h2, h3]; exact d1,
        (fun hk => by rw [hcore.settings_eq] at hk; rw [h4]; exact d2 hk),
        (fun _ => by rw [h1, h2, h4]; exact d3 hi),
        (fun hon => by rw [hcore.idle_eq, hi] at hon; cases hon)⟩
    | On =>
      obtain ⟨h1, h2, h3, _, _, h4⟩ := hpost.idle_on hi
      refine ⟨h3,
        (fun hk => by rw [hcore.settings_eq] at hk; exact h4 hk),
        (fun hoff => by rw [hcore.idle_eq, hi] at hoff; cases hoff),
        (fun _ => ⟨h1, h2⟩)⟩

private theorem sndState_iss_none_of_ourSyns_nil (a : Agreed) (p : List Event)
    (h : ourSyns p = []) : (sndState a p).iss = none ∧ (sndState a p).synAcked = false := by
  induction p using List.reverseRecOn with
  | nil => exact ⟨rfl, rfl⟩
  | append_singleton init e ih =>
    unfold sndState
    rw [TcpLayerTopHandshakeReclaim.withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hinit : ourSyns init = [] := by
      cases e with
      | sent t =>
        rw [TcpLayerTopTimersSendRfc.ourSyns_snoc_sent] at h
        cases hsyn : t.seg.isSyn <;> simp [hsyn] at h; exact h
      | _ =>
        simp only [ourSyns, txs, List.filterMap_append, List.filterMap_cons, List.filterMap_nil,
          Event.tx?, List.append_nil] at h
        exact h
    obtain ⟨hi, hsa⟩ := ih hinit
    change (sndStep a (sndState a init) (init, e)).iss = none ∧
      (sndStep a (sndState a init) (init, e)).synAcked = false
    cases e with
    | sent t =>
      have hnsyn : t.seg.isSyn = false := by
        rw [TcpLayerTopTimersSendRfc.ourSyns_snoc_sent] at h
        cases hsyn : t.seg.isSyn <;> simp [hsyn] at h; rfl
      unfold sndStep
      dsimp only
      split
      · exact ⟨hi, hsa⟩
      · simp [hi, hnsyn, hsa]
    | received r =>
      unfold sndStep
      dsimp only
      simp [hi, hsa]
    | closed _ _ | cwndReduced _ | pathMtuReduced _ _ | pathMtuConfirmed _ _
    | pathProbeRequested _ _ _ | closeRequested _ =>
      exact ⟨hi, hsa⟩

/-- `owedStep` on `.sent` never creates an owed reply from an empty list. -/
private theorem owedReplies_ne_nil_of_snoc_sent (a : Agreed) (p : List Event) (tx : Tx)
    (hne : owedReplies a (p ++ [.sent tx]) ≠ []) :
    owedReplies a p ≠ [] := by
  rw [TcpLayerTopTimersSendRfc.owedReplies_snoc_sent] at hne
  intro h0
  rw [h0] at hne
  unfold TcpProtoSpec.owedStep at hne
  dsimp only at hne
  split at hne <;> simp [removeAnsweredRst] at hne

/-- **Discharge of `ChangedDue`** across `Layer.emit`:
* `owed_conn_replies`, `active_open_syn_due`, `fin_queued_progress`, `fin_queued_ready`,
  `unsent_progress`, `pending_reset_tracked`, all `ACK`-clear `ack_deadline_armed`,
  all occupying-send `unacked_rto_armed` / `zwp_armed`, and all `una = next` `zwp_armed`
  are **100% unconditional**;
* one side condition remains: `h_unacked_rx_le` (unacked `rx` stays within
  `le32` of `row.recv.next` when `ACK` is set); a non-occupying segment keeps the
  pre-emit `DueInv.unacked_retransmit_armed` clause. -/
theorem changedDue_after_emit {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s' s'' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {at_ : Usize}
    {row row' : conn.Conn Bf Rn} {init : List (Inc Msg)} {inc : Inc Msg}
    {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
    {tx : Tx} {more : SendMore} {end1 : U64}
    (hRows : RowsInv mem laws config key s' cs l)
    (hDue : DueInv mem laws s' cs l)
    (hslot : SlotSome mem s' at_ row)
    (hclk : s''.clock = s'.clock)
    (holdClock : EcnHoldClock row s'.clock)
    (ready : PreparedRowReady mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row s'.built hd.len)
    (hsent : output.Conn.sent mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row s'.built s'.clock = ok row')
    (hcore : SentCorePreserved row row')
    (hcur : SentCursor row s'.built.plan row' end1)
    (hpost : SentPost (bufLaw laws) row row' s'.built s'.clock end1)
    (hcs_nm : cs (slotRecordId at_ row) = init ++ [inc])
    (hrm0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    (hrm' : RowMatchesInc (bufLaw laws) (runsLaw laws)
      (l ++ emitCallsEvs (slotRecordId at_ row) inc.pair s'.clock.val tx more emitAuxNil)
      (slotRecordId at_ row) row' (Inc.appendOwn inc [.entry (.sent tx more)]))
    (hno_rst : tx.seg.header.flags.rst = false)
    (hack_bit : (s'.built.plan.flags &&& arrive.ACK) ≠ 0#u8 → tx.seg.header.flags.ack = true)
    (hack_val : tx.seg.header.flags.ack = true → tx.seg.header.ack = UInt32.ofNat row.incarnation.recv.next.val)
    (h_unacked_rx_le :
      (s'.built.plan.flags &&& arrive.ACK) ≠ 0#u8 →
      ∀ idx rx q, idx < inc.proto.length →
        inc.proto[idx]? = some (.received rx) →
        TcpProtoSpec.needsAck inc.agreed (inc.proto.take idx) rx = true →
        TcpProtoSpec.receiveArrival inc.agreed (inc.proto.take idx)
          (TcpProtoSpec.receiveState inc.agreed (inc.proto.take idx)) rx = some q →
        (∀ k t, idx < k → k < inc.proto.length → inc.proto[k]? = some (.sent t) →
          TcpProtoSpec.acksRx inc.agreed (inc.proto.take idx) rx t = false) →
        le32 q.next (UInt32.ofNat row.incarnation.recv.next.val) = true) :
    let nm := slotRecordId at_ row
    let evs := emitCallsEvs nm inc.pair s'.clock.val tx more emitAuxNil
    let sfx : List (Ev Msg) := [.entry (.sent tx more)]
    let inc2 := Inc.appendOwn inc sfx
    let cs' := TcpLayerTopTimersTickReads.csAppend cs nm init inc sfx
    ChangedDue mem laws s'' cs' (l ++ evs) at_ row' inc2 := by
  intro nm evs sfx inc2 cs'
  have hft : HasFourTuple row.state := ready.live
  have hft' : HasFourTuple row'.state := hcore.hasFourTuple_iff.mpr hft
  have hnc : row.state ≠ .Closed := fun hc => by rw [hc] at hft; exact hft
  have ⟨hnc', hnl'⟩ := hcore.ne_closed_listen hft
  have hact0 : ActiveRowInc mem laws s' cs l at_ row inc :=
    ⟨hslot, hnc, by rw [hcs_nm]; simp, hrm0⟩
  have hproto' : inc2.proto = inc.proto ++ [.sent tx] := by rw [appendOwn_proto]; rfl
  have hag' : inc2.agreed = inc.agreed := TcpLayerTopFrame.appendOwn_agreed _ _
  have hfar_val : seq.FAR.val = 18446744073709551615 := TcpLayerTopTimersTickRow.seq_FAR_nat
  have hready_of_owes : row'.owes = row.owes → RowReadyOrDeferred row → RowReadyOrDeferred row' := by
    intro how hr
    rcases hr with ho | hd
    · exact Or.inl (how.trans ho)
    · exact Or.inr (by dsimp only [conn.Conn.cold_mask] at hd ⊢; rw [hcore.deferred_bit_eq]; exact hd)
  have hpersist_or_sat :
      0 < row'.send_buffer.len.val → row'.send.una = row'.send.next →
      row'.timers.persist ≠ seq.FAR ∨ seq.FAR.val ≤ s''.clock.val + max 1000 row'.rtt.rto.val := by
    intro hlen hun
    dsimp only [conn.Conn.send] at hun
    dsimp only [conn.Conn.timers, conn.Conn.rtt]
    have hp := hpost.persist_eq
    dsimp only at hp
    have hu1 : 0 < row'.send_buffer.len.val - (row'.incarnation.send.next.val - row'.incarnation.send.una.val) := by
      rw [← hun]; simp [hlen]
    rcases hp.2 ⟨hu1, hun.symm⟩ with ⟨hkept, hne0, _⟩ | harm
    · exact Or.inl (by rwa [hkept])
    · by_cases hne_p : row'.incarnation.timers.persist ≠ seq.FAR
      · exact Or.inl hne_p
      · right
        have hpf : row'.incarnation.timers.persist = seq.FAR := Classical.not_not.mp hne_p
        rw [hpf] at harm
        have hpd_le : TcpLayerTopTimersEmitRow.persistDelay row' ≤ max 1000 row'.incarnation.rtt.rto.val := by
          unfold TcpLayerTopTimersEmitRow.persistDelay
          exact le_trans (Nat.min_le_left _ _) (Nat.le_max_right _ _)
        rw [hclk]; omega
  have hrto_armed_of_occ :
      (0 < s'.built.plan.text.val ∨ (s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8) →
      row'.timers.retransmit ≠ seq.FAR ∨ RtoProgressClock row' s''.clock := by
    intro hocc
    obtain ⟨_, _, _, armed⟩ := sent_retransmit_armed _ _ _ _ s'.clock row row' s'.built
      ready.rto_ge (Or.inl hocc) hsent
    rw [hclk]
    rcases armed with finite | allocated | ⟨held, oldFar⟩
    · exact .inl finite
    · exact .inr (.inl allocated)
    · exact .inr (.inr ⟨hpost.ecn_hold_kept.trans held,
        holdClock hft (ready.occupied_not_time_wait hocc) held oldFar⟩)
  have hprog' : RtoProgressClock row s'.clock → RtoProgressClock row' s''.clock := fun hp =>
    hp.of_frame (by dsimp only [conn.Conn.rtt]; rw [hcore.rtt_eq])
      (fun h => hpost.ecn_hold_kept.trans h) (le_of_eq (by rw [hclk]))
  have hfin_kept : (s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) = 0#u8 →
      row'.incarnation.send.fin = row.incarnation.send.fin := by
    intro hsf0
    have hfin_cond : (((s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) =
        false := by
      rw [hsf0]; unfold arrive.FIN; decide
    have hf := hpost.fin_eq
    rw [hfin_cond] at hf
    simpa using hf
  -- A non-occupying segment: the pre-emit timer clause carries over (`DueInv.unacked_retransmit_armed`).
  have h_pure_retransmit :
      s'.built.plan.text = 0#u64 →
      (s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) = 0#u8 →
      row.send.una.val < row.send.max.val →
      row'.timers.retransmit ≠ seq.FAR ∨ RtoProgressClock row' s''.clock ∨
        (row'.send.fin = conn.Fin.Queued ∧ RowReadyOrDeferred row') := by
    intro _ hsf0 hlt0
    rcases hDue.unacked_retransmit_armed at_ row inc hact0 hlt0 with hret0 | hsat0 | ⟨hfq, hrd⟩ | hL
    · obtain ⟨_, _, _, harm⟩ := sent_retransmit_armed_of_finite_hold _ _ _ _ s'.clock row row' s'.built
        ready.rto_ge (fun _ => hret0) (Or.inr (Or.inl hret0)) hsent
      rw [hclk]
      rcases harm with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (Or.inl (Or.inl h2))
    · exact Or.inr (Or.inl (hprog' hsat0))
    · have hfq' : row'.send.fin = conn.Fin.Queued := by
        dsimp only [conn.Conn.send] at hfq ⊢; rw [hfin_kept hsf0]; exact hfq
      have hne : row'.incarnation.send.fin ≠ conn.Fin.None := by
        dsimp only [conn.Conn.send] at hfq'; rw [hfq']; intro h; cases h
      exact Or.inr (Or.inr ⟨hfq', hready_of_owes (hpost.owes_kept (Or.inr (Or.inl hne))) hrd⟩)
    · exfalso; rw [hL] at hft; cases hft
  have h_pure_ack_rto :
      s'.built.plan.text = 0#u64 →
      (s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) = 0#u8 →
      row.send.una.val < row.send.max.val →
      row'.timers.retransmit ≠ seq.FAR ∨ RtoProgressClock row' s''.clock ∨
        RowReadyOrDeferred row' := fun h1 h2 h3 =>
    (h_pure_retransmit h1 h2 h3).imp_right (fun h => h.imp_right (fun h' => h'.2))
  refine
    { owed_conn_replies := fun _ hne => ?_
      active_open_syn_due := fun _ hss' hni' => ?_
      ack_deadline_armed := fun idx rx _ hidx hneeds hno_ack => ?_
      unacked_rto_armed := fun t0 _ heo => ?_
      unacked_retransmit_armed := fun _ hlt' => ?_
      zwp_armed := fun b _ hpw hbuf => ?_
      fin_queued_progress := fun _ hfq' => ?_
      fin_queued_ready := fun _ hfq' hum' hbuf0' => ?_
      unsent_progress := fun _ _ _ hbuf' hum' => ?_
      pending_reset_tracked := fun hres => by
        exfalso; exact hres (hcore.reset_eq.trans (hRows.live_no_reset at_ row hslot hnc)) }
  · -- `owed_conn_replies`
    have hne0 : owedReplies inc.agreed inc.proto ≠ [] := by
      rw [hag', hproto'] at hne
      exact owedReplies_ne_nil_of_snoc_sent inc.agreed inc.proto tx hne
    obtain ⟨r, hr⟩ : ∃ r, r ∈ owedReplies inc2.agreed inc2.proto :=
      match h : owedReplies inc2.agreed inc2.proto with
      | [] => absurd h hne
      | r :: _ => ⟨r, List.mem_cons_self ..⟩
    have how : row'.owes = row.owes := by
      rcases hrm'.owed_sync hft' r hr with ⟨_, _, hao, _⟩ | ⟨_, hao⟩ | ⟨_, hni⟩
      · exact hpost.owes_kept (Or.inl hao)
      · exact hpost.owes_kept (Or.inl hao)
      · exact hpost.owes_kept (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hni))))))
    exact hready_of_owes how (hDue.owed_conn_replies at_ row inc hact0 hne0)
  · -- `active_open_syn_due`
    have how : row'.owes = row.owes :=
      hpost.owes_kept (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hni'))))))
    have hss : row.state = .SynSent := by
      rcases hcore.state_step with e | ⟨_, e2⟩ | ⟨_, e2⟩ | ⟨_, e2⟩
      · exact e.symm.trans hss'
      · change row'.incarnation.state = .SynSent at hss'; rw [e2] at hss'; cases hss'
      · change row'.incarnation.state = .SynSent at hss'; rw [e2] at hss'; cases hss'
      · change row'.incarnation.state = .SynSent at hss'; rw [e2] at hss'; cases hss'
    have hni : row.send.next = row.send.iss := by
      apply UScalar.eq_of_val_eq
      dsimp only [conn.Conn.send]
      have h1 : row'.incarnation.send.next.val = row'.incarnation.send.iss.val := congrArg UScalar.val hni'
      rw [hcore.send_iss_eq, hcur.next_val] at h1
      have h2 : row.incarnation.send.iss.val ≤ row.incarnation.send.next.val := ready.iss_next
      split at h1 <;> omega
    rcases hDue.active_open_syn_due at_ row inc hact0 hss hni with hready | ⟨hlt_um, hret | hsat⟩
    · exact Or.inl (hready_of_owes how hready)
    · have hlt_um' : row'.send.una.val < row'.send.max.val := by
        dsimp only [conn.Conn.send] at hlt_um ⊢
        rw [hcore.send_una_eq, hcur.max_val]
        exact lt_of_lt_of_le hlt_um (Nat.le_max_right _ _)
      obtain ⟨_, _, _, harm⟩ := sent_retransmit_armed_of_finite_hold _ _ _ _ s'.clock row row' s'.built ready.rto_ge
        (fun _ => hret) (Or.inr (Or.inl hret)) hsent
      rw [hclk]
      exact Or.inr ⟨hlt_um', harm⟩
    · have hlt_um' : row'.send.una.val < row'.send.max.val := by
        dsimp only [conn.Conn.send] at hlt_um ⊢
        rw [hcore.send_una_eq, hcur.max_val]
        exact lt_of_lt_of_le hlt_um (Nat.le_max_right _ _)
      exact Or.inr ⟨hlt_um', Or.inr (by dsimp only [conn.Conn.rtt]; rw [hclk, hcore.rtt_eq]; exact hsat)⟩
  · -- `ack_deadline_armed`
    rw [hproto'] at hidx
    rw [hproto', hag'] at hneeds hno_ack
    have hlt : idx < inc.proto.length := by
      have hlen : idx < inc.proto.length + 1 := by
        have := (List.getElem?_eq_some_iff.mp hidx).1; simpa using this
      by_contra hge
      have heq : idx = inc.proto.length := by omega
      subst heq
      rw [List.getElem?_append_right (le_refl _)] at hidx
      simp at hidx
    rw [List.getElem?_append_left hlt] at hidx
    rw [List.take_append_of_le_length (Nat.le_of_lt hlt)] at hneeds hno_ack
    have hno_ack0 : ∀ k t, idx < k → inc.proto[k]? = some (.sent t) →
        acksRx inc.agreed (inc.proto.take idx) rx t = false := by
      intro k t hik hk
      have hkl : k < inc.proto.length := (List.getElem?_eq_some_iff.mp hk).1
      exact hno_ack k t hik (by rw [List.getElem?_append_left hkl]; exact hk)
    by_cases ha : (s'.built.plan.flags &&& arrive.ACK) ≠ 0#u8
    · -- `ACK` bit is set on `tx` → `acksRx ... rx tx = true`, contradicting `hno_ack inc.proto.length tx`!
      exfalso
      have htx_at : (inc.proto ++ [Event.sent tx])[inc.proto.length]? = some (.sent tx) := by
        rw [List.getElem?_append_right (le_refl _)]; simp
      have hfalse := hno_ack inc.proto.length tx hlt htx_at
      unfold needsAck at hneeds
      cases hra : receiveArrival inc.agreed (inc.proto.take idx)
          (receiveState inc.agreed (inc.proto.take idx)) rx with
      | none => rw [hra] at hneeds; simp at hneeds
      | some q =>
        have hle := h_unacked_rx_le ha idx rx q hlt hidx hneeds hra (fun k t hik _ hk => hno_ack0 k t hik hk)
        have hack_t := hack_bit ha
        have hack_v := hack_val hack_t
        unfold acksRx at hfalse
        rw [hack_t, hno_rst, hra, hack_v] at hfalse
        simp [hle] at hfalse
    · -- `ACK` bit is clear → `ack_owed` and `timers.ack` unchanged!
      have ha0 : (s'.built.plan.flags &&& arrive.ACK) = 0#u8 := Classical.not_not.mp ha
      obtain ⟨hao_eq, _, hta_eq, _, _⟩ := hpost.ack_clear ha0
      obtain ⟨_, _, hnss, hdisj⟩ := hDue.ack_deadline_armed at_ row inc idx rx hact0 hidx hneeds hno_ack0
      have hnss' : row'.state ≠ .SynSent := by
        intro hss'
        apply hnss
        rcases hcore.state_step with e | ⟨_, e2⟩ | ⟨_, e2⟩ | ⟨_, e2⟩
        · exact e.symm.trans hss'
        · change row'.incarnation.state = .SynSent at hss'; rw [e2] at hss'; cases hss'
        · change row'.incarnation.state = .SynSent at hss'; rw [e2] at hss'; cases hss'
        · change row'.incarnation.state = .SynSent at hss'; rw [e2] at hss'; cases hss'
      refine ⟨hnc', hnl', hnss', ?_⟩
      dsimp only [conn.Conn.ack_owed, conn.Conn.cold_mask, conn.Conn.timers] at hdisj ⊢
      rcases hdisj with ⟨hao, how⟩ | ⟨hao, hdef, hdb⟩ | ⟨hta, hlt_t⟩
      · left
        have hao' : row'.incarnation.ack_owed = true := hao_eq.trans hao
        exact ⟨hao', (hpost.owes_kept (Or.inl hao')).trans how⟩
      · right; left
        have hid : slotRecordId at_ row' = nm := by dsimp only [nm]; unfold slotRecordId; rw [hcore.generation_eq]
        refine ⟨hao_eq.trans hao, by rw [hcore.deferred_bit_eq]; exact hdef, ?_⟩
        rw [hid, hclk]
        rcases hdb with h1 | h2
        · exact Or.inl (TcpLayerTopCloseLog.ackDeferredBelow_mono (fun _ _ hm => List.mem_append_left _ hm) h1)
        · exact Or.inr h2
      · right; right
        exact ⟨hta_eq.symm ▸ hta, by rw [hta_eq]; exact hlt_t⟩
  · -- `unacked_rto_armed`
    have hlt' : row'.send.una.val < row'.send.max.val := by
      unfold earliestOutstanding at heo
      dsimp only at heo
      split at heo
      · rename_i hcond
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hcond
        obtain ⟨his, hne_un⟩ := hcond
        have hle : row'.send.una.val ≤ row'.send.max.val := by
          dsimp only [conn.Conn.send]
          rw [hcore.send_una_eq, hcur.max_val]; exact le_trans ready.una_max (Nat.le_max_right _ _)
        by_cases him : row'.send.iss.val < row'.send.max.val
        · have hss := hrm'.snd_sync hft' him
          obtain ⟨_, hu_eq, hn_eq, _⟩ := hss
          have hne_val : row'.send.una.val ≠ row'.send.max.val := by
            intro heq; apply hne_un; rw [hu_eq, hn_eq, heq]
          omega
        · exfalso
          have hiu : row'.send.iss.val ≤ row'.send.una.val := by
            dsimp only [conn.Conn.send]
            rw [hcore.send_iss_eq, hcore.send_una_eq]
            exact ((hRows.slot_wf at_ row hslot).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft).2.1
          have hmi : row'.send.max.val = row'.send.iss.val := by omega
          have hns := (hrm'.unsent_syn_no_syns hft' hmi).1
          have hnone := (sndState_iss_none_of_ourSyns_nil inc2.agreed inc2.proto hns).1
          rw [hnone] at his; cases his
      · cases heo
    refine ⟨hlt', ?_⟩
    by_cases hocc : 0 < s'.built.plan.text.val ∨ (s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8
    · rcases hrto_armed_of_occ hocc with h1 | h2
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr h2)
    · have htxt0 : s'.built.plan.text = 0#u64 := UScalar.eq_of_val_eq (by
        have : ¬ 0 < s'.built.plan.text.val := fun h => hocc (Or.inl h)
        change s'.built.plan.text.val = 0; omega)
      have hsf0 : (s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) = 0#u8 :=
        Classical.not_not.mp (fun h => hocc (Or.inr h))
      have hlt0 : row.send.una.val < row.send.max.val := by
        dsimp only [conn.Conn.send] at hlt' ⊢
        rw [hcore.send_una_eq, hcur.max_val] at hlt'
        have heq_end : end1.val = s'.built.plan.seq.val := by
          rw [hcur.end_val, htxt0, hsf0]; simp
        have hsq := ready.plan_facts.seq_le_max
        omega
      rcases h_pure_ack_rto htxt0 hsf0 hlt0 with hret' | hsat' | hready'
      · exact Or.inr (Or.inl hret')
      · exact Or.inr (Or.inr hsat')
      · exact Or.inl hready'
  · -- `unacked_retransmit_armed`
    by_cases hocc : 0 < s'.built.plan.text.val ∨ (s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8
    · exact (hrto_armed_of_occ hocc).imp_right Or.inl
    · have htxt0 : s'.built.plan.text = 0#u64 := UScalar.eq_of_val_eq (by
        have : ¬ 0 < s'.built.plan.text.val := fun h => hocc (Or.inl h)
        change s'.built.plan.text.val = 0; omega)
      have hsf0 : (s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) = 0#u8 :=
        Classical.not_not.mp (fun h => hocc (Or.inr h))
      have hlt0 : row.send.una.val < row.send.max.val := by
        dsimp only [conn.Conn.send] at hlt' ⊢
        rw [hcore.send_una_eq, hcur.max_val] at hlt'
        have heq_end : end1.val = s'.built.plan.seq.val := by
          rw [hcur.end_val, htxt0, hsf0]; simp
        have hsq := ready.plan_facts.seq_le_max
        omega
      exact (h_pure_retransmit htxt0 hsf0 hlt0).imp_right (fun h => h.imp_right Or.inl)
  · -- `zwp_armed`
    refine ⟨fun hun => ?_, fun hlt_un => ?_⟩
    · rcases hpersist_or_sat hbuf hun with h1 | h2
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (Or.inr (Or.inl h2)))
    · by_cases hocc : 0 < s'.built.plan.text.val ∨ (s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8
      · rcases hrto_armed_of_occ hocc with h1 | h2
        · exact Or.inr (Or.inl h1)
        · exact Or.inr (Or.inr h2)
      · have htxt0 : s'.built.plan.text = 0#u64 := UScalar.eq_of_val_eq (by
          have : ¬ 0 < s'.built.plan.text.val := fun h => hocc (Or.inl h)
          change s'.built.plan.text.val = 0; omega)
        have hsf0 : (s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) = 0#u8 :=
          Classical.not_not.mp (fun h => hocc (Or.inr h))
        have hlt0 : row.send.una.val < row.send.max.val := by
          have hle_nm : row'.incarnation.send.next.val ≤ row'.incarnation.send.max.val := by
            rw [hcur.next_val, hcur.max_val]
            have hnm : row.incarnation.send.next.val ≤ row.incarnation.send.max.val := ready.next_max
            split <;> omega
          dsimp only [conn.Conn.send] at hlt_un ⊢
          have hlt' : row'.incarnation.send.una.val < row'.incarnation.send.max.val := lt_of_lt_of_le hlt_un hle_nm
          rw [hcore.send_una_eq, hcur.max_val] at hlt'
          have heq_end : end1.val = s'.built.plan.seq.val := by
            rw [hcur.end_val, htxt0, hsf0]; simp
          have hsq : s'.built.plan.seq.val ≤ row.incarnation.send.max.val := ready.plan_facts.seq_le_max
          omega
        rcases h_pure_ack_rto htxt0 hsf0 hlt0 with hret' | hsat' | hready'
        · exact Or.inr (Or.inl hret')
        · exact Or.inr (Or.inr hsat')
        · exact Or.inl hready'
  · -- `fin_queued_progress`
    have how : row'.owes = row.owes :=
      hpost.owes_kept (Or.inr (Or.inl (by dsimp only [conn.Conn.send] at hfq'; rw [hfq']; intro h; cases h)))
    have hfq0 : row.send.fin = conn.Fin.Queued := by
      have hf := hpost.fin_eq
      change row'.incarnation.send.fin = conn.Fin.Queued at hfq'
      rw [hfq'] at hf
      split at hf
      · cases hf
      · exact hf.symm
    rcases hDue.fin_queued_progress at_ row inc hact0 hfq0 with hr | hlt | hp | hsat
    · exact Or.inl (hready_of_owes how hr)
    · exact Or.inr (Or.inl (by dsimp only [conn.Conn.send] at hlt ⊢; rw [hcore.send_una_eq, hcur.max_val]; omega))
    · by_cases hlt' : row'.send.una.val < row'.send.max.val
      · exact Or.inr (Or.inl hlt')
      · have hum' : row'.send.una = row'.send.max := UScalar.eq_of_val_eq (by
          dsimp only [conn.Conn.send] at hlt' ⊢
          have hle : row'.incarnation.send.una.val ≤ row'.incarnation.send.max.val := by
            rw [hcore.send_una_eq, hcur.max_val]; exact le_trans ready.una_max (Nat.le_max_right _ _)
          omega)
        have hun' : row'.send.una = row'.send.next := UScalar.eq_of_val_eq (by
          dsimp only [conn.Conn.send] at hum' ⊢
          have hle1 : row'.incarnation.send.una.val ≤ row'.incarnation.send.next.val := by
            rw [hcore.send_una_eq, hcur.next_val]
            have h1 : row.send.una.val ≤ row.send.next.val :=
              ((hRows.slot_wf at_ row hslot).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft).2.2.1
            split; exact h1; exact le_trans h1 (Nat.le_max_right _ _)
          have hle2 : row'.incarnation.send.next.val ≤ row'.incarnation.send.max.val := by
            rw [hcur.next_val, hcur.max_val]
            have hnm : row.incarnation.send.next.val ≤ row.incarnation.send.max.val := ready.next_max
            split <;> omega
          have heq := congrArg UScalar.val hum'
          omega)
        by_cases hbuf0 : row'.send_buffer.len.val = 0
        · have hum0 : row.send.una = row.send.max := UScalar.eq_of_val_eq (by
            dsimp only [conn.Conn.send]
            have h1 : row'.incarnation.send.una.val = row'.incarnation.send.max.val := congrArg UScalar.val hum'
            rw [hcore.send_una_eq, hcur.max_val] at h1
            have : row.incarnation.send.una.val ≤ row.incarnation.send.max.val := ready.una_max
            omega)
          have hbuf0_0 : row.send_buffer.len = 0#usize := UScalar.eq_of_val_eq (by
            rw [← hcore.send_buffer_eq]; exact hbuf0)
          exact Or.inl (hready_of_owes how (hDue.fin_queued_ready at_ row inc hact0 hfq0 hum0 hbuf0_0))
        · rcases hpersist_or_sat (Nat.pos_of_ne_zero hbuf0) hun' with h1 | h2
          · exact Or.inr (Or.inr (Or.inl (Or.inl h1)))
          · exact Or.inr (Or.inr (Or.inr h2))
    · exact Or.inr (Or.inr (Or.inr (by dsimp only [conn.Conn.rtt]; rw [hclk, hcore.rtt_eq]; exact hsat)))
  · -- `fin_queued_ready`
    have how : row'.owes = row.owes :=
      hpost.owes_kept (Or.inr (Or.inl (by dsimp only [conn.Conn.send] at hfq'; rw [hfq']; intro h; cases h)))
    have hfq0 : row.send.fin = conn.Fin.Queued := by
      have hf := hpost.fin_eq
      change row'.incarnation.send.fin = conn.Fin.Queued at hfq'
      rw [hfq'] at hf
      split at hf
      · cases hf
      · exact hf.symm
    have hum0 : row.send.una = row.send.max := UScalar.eq_of_val_eq (by
      dsimp only [conn.Conn.send]
      have h1 : row'.incarnation.send.una.val = row'.incarnation.send.max.val := congrArg UScalar.val hum'
      rw [hcore.send_una_eq, hcur.max_val] at h1
      have : row.incarnation.send.una.val ≤ row.incarnation.send.max.val := ready.una_max
      omega)
    have hbuf0 : row.send_buffer.len = 0#usize := by
      rw [← hcore.send_buffer_eq]; exact hbuf0'
    exact hready_of_owes how (hDue.fin_queued_ready at_ row inc hact0 hfq0 hum0 hbuf0)
  · -- `unsent_progress`
    have hun' : row'.send.una = row'.send.next := UScalar.eq_of_val_eq (by
      dsimp only [conn.Conn.send] at hum' ⊢
      have hle1 : row'.incarnation.send.una.val ≤ row'.incarnation.send.next.val := by
        rw [hcore.send_una_eq, hcur.next_val]
        have h1 : row.send.una.val ≤ row.send.next.val := by
          have := (hRows.slot_wf at_ row hslot).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft
          exact this.2.2.1
        split; exact h1; exact le_trans h1 (Nat.le_max_right _ _)
      have hle2 : row'.incarnation.send.next.val ≤ row'.incarnation.send.max.val := by
        rw [hcur.next_val, hcur.max_val]
        have hnm : row.incarnation.send.next.val ≤ row.incarnation.send.max.val := ready.next_max
        split <;> omega
      have heq := congrArg UScalar.val hum'
      omega)
    rcases hpersist_or_sat hbuf' hun' with h1 | h2
    · exact Or.inr (Or.inl (Or.inl h1))
    · exact Or.inr (Or.inr h2)

/-- Combined `post_slot` discharge (`ChangedRows ∧ ChangedNotBefore ∧ ChangedDue`) across `Layer.emit`. -/
theorem post_slot_after_emit {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s' s'' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {at_ : Usize}
    {row row' : conn.Conn Bf Rn} {init : List (Inc Msg)} {inc : Inc Msg}
    {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
    {tx : Tx} {more : SendMore} {end1 : U64}
    (hRows : RowsInv mem laws config key s' cs l)
    (hNB : NotBeforeInv mem laws s' cs l)
    (hDue : DueInv mem laws s' cs l)
    (hslot : SlotSome mem s' at_ row)
    (hslot'' : SlotSome mem s'' at_ row')
    (hclk : s''.clock = s'.clock)
    (holdClock : EcnHoldClock row s'.clock)
    (ready : PreparedRowReady mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row s'.built hd.len)
    (hfinOk : TcpLayerSegmentFin.FinOk row s'.built.plan)
    (hspan : TcpLayerSegmentFin.PlanTextSpan row s'.built.plan)
    (hnow : row.now = s'.clock)
    (hsent : output.Conn.sent mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row s'.built s'.clock = ok row')
    (hcore : SentCorePreserved row row')
    (hcur : SentCursor row s'.built.plan row' end1)
    (hpost : SentPost (bufLaw laws) row row' s'.built s'.clock end1)
    (hff : PlanFlagFacts row s'.built.plan)
    (hcs_nm : cs (slotRecordId at_ row) = init ++ [inc])
    (hrm0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    (hrm' : RowMatchesInc (bufLaw laws) (runsLaw laws)
      (l ++ emitCallsEvs (slotRecordId at_ row) inc.pair s'.clock.val tx more emitAuxNil)
      (slotRecordId at_ row) row' (Inc.appendOwn inc [.entry (.sent tx more)]))
    (hno_rst : tx.seg.header.flags.rst = false)
    (hack_bit : (s'.built.plan.flags &&& arrive.ACK) ≠ 0#u8 → tx.seg.header.flags.ack = true)
    (hack_val : tx.seg.header.flags.ack = true → tx.seg.header.ack = UInt32.ofNat row.incarnation.recv.next.val)
    (hmax_bound : row.send.max.val < end1.val →
      end1.val < seq.LIMIT.val ∧ end1.val - row.send.una.val ≤ 1073741826)
    (h_closing_no_queued : row.state = .Closing → row.send.una = row.send.iss →
      row.send.fin ≠ conn.Fin.Queued)
    (h_unacked_rx_le :
      (s'.built.plan.flags &&& arrive.ACK) ≠ 0#u8 →
      ∀ idx rx q, idx < inc.proto.length →
        inc.proto[idx]? = some (.received rx) →
        TcpProtoSpec.needsAck inc.agreed (inc.proto.take idx) rx = true →
        TcpProtoSpec.receiveArrival inc.agreed (inc.proto.take idx)
          (TcpProtoSpec.receiveState inc.agreed (inc.proto.take idx)) rx = some q →
        (∀ k t, idx < k → k < inc.proto.length → inc.proto[k]? = some (.sent t) →
          TcpProtoSpec.acksRx inc.agreed (inc.proto.take idx) rx t = false) →
        le32 q.next (UInt32.ofNat row.incarnation.recv.next.val) = true) :
    let nm := slotRecordId at_ row
    let evs := emitCallsEvs nm inc.pair s'.clock.val tx more emitAuxNil
    let sfx : List (Ev Msg) := [.entry (.sent tx more)]
    let inc2 := Inc.appendOwn inc sfx
    let cs' := TcpLayerTopTimersTickReads.csAppend cs nm init inc sfx
    ChangedRows mem laws config key s'' cs' (l ++ evs) at_ row' inc2 ∧
    ChangedNotBefore mem laws s'' cs' (l ++ evs) at_ row' inc2 ∧
    ChangedDue mem laws s'' cs' (l ++ evs) at_ row' inc2 :=
  ⟨changedRows_after_emit hRows hslot hslot'' ready hfinOk hspan hnow hsent hcore hcur hpost hff
      hcs_nm hrm0 hrm' hmax_bound h_closing_no_queued,
   changedNotBefore_after_emit hRows hNB hslot hclk ready hnow hsent hcore hcur hpost hcs_nm hrm0 hrm',
   changedDue_after_emit hRows hDue hslot hclk holdClock ready hsent hcore hcur hpost hcs_nm hrm0 hrm'
      hno_rst hack_bit hack_val h_unacked_rx_le⟩

end PostSlot

/-! ## Section 4: Extended `Obs.Kept` and `RowMatchesInc` Frame (`TouchedFields`) -/

section TouchedFields

/-- Exact row parts that `output.Conn.sent` may modify (dropping `.congestion` from
`emitChangedParts`, since `SentPost.congestion_eq` proves `row'.congestion = row.congestion`
unconditionally). -/
def emitRealChangedParts : List Part :=
  [.state, .reopenFromTw, .ecnState, .sendNext, .sendMax, .sendFin, .recvEdge, .recvUnack,
   .sendColdTs, .sendColdLoss, .lastAckSent, .ackOwed, .timersAck, .retransState,
   .timersRetransmit, .probesUnanswered, .keepAliveFrom, .keepAliveOwed,
   .probeAnswered, .outstandingSince, .karn]

/-- Every row part outside `emitRealChangedParts` is unconditionally preserved by `output.Conn.sent`. -/
theorem emitRealChangedParts_same {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {lwB : PoolProofs.Lawful bR bM}
    {row row' : conn.Conn B E} {b : output.Built} {now end1 : U64}
    (hcore : SentCorePreserved row row')
    (hpost : SentPost lwB row row' b now end1) :
    ∀ p : Part, p ∉ emitRealChangedParts → p.Same row row' := by
  intro p hp
  cases p
  case congestion =>
    exact hpost.congestion_eq
  case repair =>
    exact congrArg congestion.Congestion.repair hpost.congestion_eq
  all_goals
    first
    | exact (hp (by decide)).elim
    | exact hcore.same_untouched _ (by decide)

/-- Extended observer groups preserved across `[.entry (.sent tx more)]` (`emitAuxNil`)
on a live row with `emitSendLocal` and `tx.seg.header.flags.rst = false`. -/
def emitAllKeptObs : List Obs :=
  [.names, .awaits, .rxProc, .pfx, .pathRoom,
   .live, .obl, .calls, .rcv, .listenLog, .settingsRead]

private theorem awaitingRstClose_snoc_sent (p : List Event) (tx : Tx) :
    awaitingRstClose (p ++ [.sent tx]) = false := by
  simp [awaitingRstClose, lastRxTx]

private theorem phase_ne_start_snoc_sent (a : Agreed) (p : List Event) (tx : Tx)
    (hns : phase a p ≠ .start) :
    phase a (p ++ [.sent tx]) ≠ .start := by
  unfold phase at hns ⊢
  rw [TcpLayerTopTimersSendRfc.established_snoc_sent,
    TcpLayerTopTimersSendRfc.peerSyn_snoc_sent, TcpLayerTopTimersSendRfc.ourSyns_snoc_sent]
  by_cases h1 : (established a p || (peerSyn p).isSome && (ourFinSeq (p ++ [.sent tx])).isSome) = true
  · rw [ite_eq_left h1]; intro h; cases h
  · rw [ite_eq_right h1]
    by_cases h2 : (peerSyn p).isSome = true
    · rw [ite_eq_left h2]; intro h; cases h
    · rw [ite_eq_right h2]
      have hps_f : (peerSyn p).isSome = false := Bool.eq_false_iff.mpr h2
      have hest_f : established a p = false := by
        cases he : established a p
        · rfl
        · exact absurd (by simp [he]) h1
      rw [hest_f, hps_f] at hns
      simp only [Bool.false_and, Bool.or_false, Bool.false_eq_true, ↓reduceIte] at hns
      cases hos : (ourSyns p).isEmpty
      · cases hsyn : tx.seg.isSyn <;> simp [hsyn, hos]
      · rw [hos] at hns; exact absurd rfl hns

private theorem recvOctets_held_subset (a : Agreed) (p : List Event) :
    ∀ h ∈ (recvOctets a p).held,
      ∃ q, receiveState a p = some q ∧ q.queued.contains h.1 = true := by
  induction p using List.reverseRecOn with
  | nil =>
    intro h hm
    simp [recvOctets, withPrefix, withPrefixAux] at hm
  | append_singleton init e ih =>
    intro h hm
    unfold recvOctets at hm
    rw [TcpLayerTopHandshakeReclaim.withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil] at hm
    have hrs_eq : receiveState a (init ++ [e]) =
        match e with
        | .received r =>
            (receiveArrival a init (receiveState a init) r).map fun q =>
              { q with queued := r.d.queued,
                       fin := q.fin.filter (fun f => q.finDone || r.d.queued.contains f) }
        | .sent x => (receiveState a init).map fun q =>
            { q with queued := q.queued.filter (fun y => x.loc.held y || q.fin == some y) }
        | _ => receiveState a init := by
      unfold receiveState
      rw [TcpLayerTopHandshakeReclaim.withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
      unfold receiveStep
      cases e <;> rfl
    cases e with
    | received r =>
      dsimp only [recvOctetStep] at hm
      cases hq : receiveState a (init ++ [.received r]) with
      | none =>
        rw [hq] at hm
        obtain ⟨q0, hq0, _⟩ := ih h hm
        rw [hrs_eq, hq0] at hq
        simp only [Option.map_eq_none_iff] at hq
        unfold receiveArrival at hq
        exfalso
        cases ht : r.taken <;> simp [ht] at hq
        cases hfd : q0.finDone <;> simp [hfd] at hq
      | some c =>
        rw [hq] at hm
        dsimp only at hm
        exact ⟨c, rfl, (List.mem_filter.mp hm).2⟩
    | sent x =>
      dsimp only [recvOctetStep] at hm
      cases hq : receiveState a (init ++ [.sent x]) with
      | none =>
        rw [hq] at hm
        obtain ⟨q0, hq0, _⟩ := ih h hm
        rw [hrs_eq, hq0] at hq
        cases hq
      | some c =>
        rw [hq] at hm
        dsimp only at hm
        exact ⟨c, rfl, (List.mem_filter.mp hm).2⟩
    | closed _ _ | cwndReduced _ | pathMtuReduced _ _ | pathMtuConfirmed _ _
    | pathProbeRequested _ _ _ | closeRequested _ =>
      dsimp only [recvOctetStep] at hm
      rw [hrs_eq]
      exact ih h hm

private theorem recvOctets_snoc_sent_of_eq (a : Agreed) (p : List Event) (tx : Tx)
    (hrs : receiveState a (p ++ [.sent tx]) = receiveState a p) :
    recvOctets a (p ++ [.sent tx]) = recvOctets a p := by
  unfold recvOctets
  rw [TcpLayerTopHandshakeReclaim.withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  dsimp only [recvOctetStep]
  rw [hrs]
  cases hq : receiveState a p with
  | none => rfl
  | some q =>
    have hfilt : (recvOctets a p).held.filter (fun h => q.queued.contains h.1) = (recvOctets a p).held := by
      apply List.filter_eq_self.mpr
      intro h hm
      obtain ⟨q', hq', hc⟩ := recvOctets_held_subset a p h hm
      rw [hq] at hq'; obtain rfl := Option.some.inj hq'; exact hc
    change { recvOctets a p with held := (recvOctets a p).held.filter (fun h => q.queued.contains h.1) } =
      recvOctets a p
    rw [hfilt]

private theorem startPrefix_snoc_sent_ne_start (a : Agreed) (l : List (Ev Msg)) (tx : Tx) (more : SendMore)
    (hns : phase a (proj (entries (l ++ [.entry (.sent tx more)]))) ≠ .start) :
    startPrefix a (l ++ [.entry (.sent tx more)]) = startPrefix a l := by
  unfold startPrefix
  have hlen : (l ++ [Ev.entry (Entry.sent tx more)]).length = l.length + 1 := by simp
  rw [hlen, List.range_succ, List.filter_append, List.filter_cons, List.filter_nil]
  have hlast_f : (phase a (proj (entries ((l ++ [Ev.entry (Entry.sent tx more)]).take (l.length + 1)))) ==
      Phase.start) = false := by
    rw [List.take_of_length_le (by simp)]
    exact beq_false_of_ne hns
  rw [hlast_f]
  simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil]
  have hcongr : (List.range (l.length + 1)).filter (fun n =>
      phase a (proj (entries ((l ++ [Ev.entry (Entry.sent tx more)]).take n))) == Phase.start) =
      (List.range (l.length + 1)).filter (fun n =>
      phase a (proj (entries (l.take n))) == Phase.start) := by
    apply List.filter_congr
    intro n hn
    have hle : n ≤ l.length := Nat.lt_succ_iff.mp (List.mem_range.mp hn)
    rw [List.take_append_of_le_length hle]
  rw [hcongr]
  have hle_last : (((List.range (l.length + 1)).filter (fun n =>
      phase a (proj (entries (l.take n))) == Phase.start)).getLast?.getD 0) ≤ l.length := by
    cases hgl : ((List.range (l.length + 1)).filter (fun n =>
        phase a (proj (entries (l.take n))) == Phase.start)).getLast? with
    | none => simp
    | some k =>
      have hmem : k ∈ (List.range (l.length + 1)).filter (fun n =>
          phase a (proj (entries (l.take n))) == Phase.start) := List.mem_of_getLast? hgl
      have hk := List.mem_range.mp (List.mem_filter.mp hmem).1
      simp; omega
  exact List.take_append_of_le_length hle_last

private theorem listenCarried_snoc_sent_ne_start (a : Agreed) (l : List (Ev Msg))
    (tx : Tx) (more : SendMore)
    (hns : phase a (proj (entries (l ++ [.entry (.sent tx more)]))) ≠ .start) :
    listenCarried a (l ++ [.entry (.sent tx more)]) = listenCarried a l := by
  unfold listenCarried
  rw [startPrefix_snoc_sent_ne_start a l tx more hns]
  dsimp only
  have hlen : (startPrefix a l).length ≤ l.length := by
    unfold startPrefix; simp
  rw [List.drop_append_of_le_length hlen, List.filter_append]
  simp

/-- **Extended `Obs.Kept` proof** for all 11 observer groups in `emitAllKeptObs` across
`emitCallsEvs ... emitAuxNil` and `[.entry (.sent tx more)]`. -/
theorem emit_obs_kept_all {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {l : List (CallsEv Msg)} {at_ : Usize} {row : conn.Conn Bf Rn}
    {inc : Inc Msg} {planSeq : U64} {tx : Tx} {more : SendMore}
    (hft : HasFourTuple row.state)
    (hrm0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    (hloc : tx.loc = emitSendLocal inc.agreed inc.proto row planSeq tx.seg)
    (hno_rst : tx.seg.header.flags.rst = false)
    (htr0 : EndpointTraceUntimed (tcpLocalConfigOf config.receive_bytes) key
      (rowNet row.ends.network) 0 tcpEndpointConfig inc.agreed (entries inc.log) inc.start.isReopened)
    (ht_le : ∀ y ∈ entries inc.log, y.time ≤ tx.t)
    (hvu' : ValidTraceUntimed (tcpLocalConfigOf config.receive_bytes) key
      (rowNet row.ends.network) 0 inc.agreed (inc.proto ++ [.sent tx]))
    (hobl : SentEndpointObl (rowNet row.ends.network) (tcpLocalConfigOf config.receive_bytes key)
      tcpEndpointConfig inc.agreed (entries inc.log) tx more)
    (hsyn_ack_ts : tx.seg.isSynAck = true → (ourSyns inc.proto).any (·.isInitialSyn) = false →
      ∀ syn, peerInitialSyn inc.proto = some syn →
        (!tx.seg.tsValues.isEmpty) =
          (match (txs inc.proto).find? (fun u => u.seg.isSynAck) with
           | some first => !first.seg.tsValues.isEmpty
           | none => passiveSynOffer inc.agreed (entries inc.log) inc.start.isReopened &&
               !syn.tsValues.isEmpty))
    (opened : tx.seg.isInitialSyn = true → openedActively (entries inc.log) = true) :
    let nm := slotRecordId at_ row
    let evs := emitCallsEvs nm inc.pair tx.t tx more emitAuxNil
    let sfx : List (Ev Msg) := [.entry (.sent tx more)]
    ∀ o ∈ emitAllKeptObs, o.Kept nm l inc (l ++ evs) sfx := by
  intro nm evs sfx o ho
  have hbase := emit_obs_kept_base nm l inc tx.t tx more
  have hproto : (Inc.appendOwn inc sfx).proto = inc.proto ++ [.sent tx] := by
    rw [appendOwn_proto]; rfl
  have hentries : entries (Inc.appendOwn inc sfx).log = entries inc.log ++ [.sent tx more] := by
    rw [appendOwn_entries]; rfl
  have hlog : (Inc.appendOwn inc sfx).log = inc.log ++ [.entry (.sent tx more)] :=
    appendOwn_log inc sfx
  have hne : ended inc.proto = false := hrm0.not_ended
  have hnar : awaitingRstClose inc.proto = false := hrm0.not_awaiting_rst
  have he' : ended (inc.proto ++ [.sent tx]) = false := by
    rw [TcpLayerTopTimersSendRfc.ended_snoc_sent, hne, hnar]; rfl
  have hnot_listen : row.state ≠ .Listen := fun hl => by rw [hl] at hft; exact hft
  have hlist0 : listening (entries inc.log) = false := by
    have hl := hrm0.listening_eq
    cases hs : row.state <;> simp [HasFourTuple, hs] at hft hl <;> exact hl
  have hrcv_eq : receiveState inc.agreed (inc.proto ++ [.sent tx]) = receiveState inc.agreed inc.proto :=
    emitSendLocal_receiveState_snoc inc.agreed inc.proto row planSeq tx hloc
  have hphase_ns : phase inc.agreed inc.proto ≠ .start →
      phase inc.agreed (inc.proto ++ [.sent tx]) ≠ .start :=
    phase_ne_start_snoc_sent inc.agreed inc.proto tx
  cases o <;> simp [emitAllKeptObs] at ho
  case names => exact hbase .names (by decide)
  case awaits => exact hbase .awaits (by decide)
  case rxProc => exact hbase .rxProc (by decide)
  case pfx => exact hbase .pfx (by decide)
  case pathRoom => exact hbase .pathRoom (by decide)
  case live =>
    simp only [Obs.Kept, TcpLayerTopFrame.keptOf, hproto, hentries]
    refine ⟨fun _ => he', fun _ => awaitingRstClose_snoc_sent inc.proto tx,
      fun _ => TcpLayerTopTimersSendRfc.pendingAbort_snoc_sent_nonRst inc.agreed inc.proto tx hno_rst,
      fun hna => by rw [List.any_append]; simp [hna, Entry.abortCall],
      fun hlive => ?_⟩
    unfold connectionLive at hlive ⊢
    rw [TcpLayerTopHandshakeSynRecvRstObsEnd.proj_snoc_sent, show proj (entries inc.log) = inc.proto from rfl, he']
    change _ at hlive
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq] at hlive ⊢
    refine ⟨?_, trivial⟩
    rcases hlive.1 with hop | ⟨hreo, hns⟩
    · left; rw [List.any_append]; simp [hop]
    · right; exact ⟨hreo, hphase_ns hns⟩
  case obl =>
    simp only [Obs.Kept, TcpLayerTopFrame.keptOf, hentries]
    intro hno0
    have hvu'' : ValidTraceUntimed (tcpLocalConfigOf config.receive_bytes) key
        (rowNet row.ends.network) 0 inc.agreed (proj (entries inc.log ++ [Entry.sent tx more])) := by
      rw [TcpLayerTopHandshakeSynRecvRstObsEnd.proj_snoc_sent]; exact hvu'
    exact (endpointTraceUntimed_and_noPending_snoc_sent (tcpLocalConfigOf config.receive_bytes) key
      (rowNet row.ends.network) 0 tcpEndpointConfig inc.agreed (entries inc.log) inc.start.isReopened
      tx more htr0 hno0 ht_le (fun hr => by rw [hno_rst] at hr; cases hr)
      hne hrm0.no_abort_call hvu'' hobl
      (fun hsyn hpassive => hsyn_ack_ts hsyn (by
        change (ourSyns (proj (entries inc.log))).any (·.isInitialSyn) = false
        simpa using hpassive)) opened).2
  case calls =>
    simp only [Obs.Kept, TcpLayerTopFrame.keptOf, hlog, TcpLayerTopHandshakeSynRecvRstObsEnd.entries_snoc_sent]
    have hlc : ∀ {α : Type} (f : UserCall → Option α),
        lastCall (entries inc.log ++ [.sent tx more]) f = lastCall (entries inc.log) f :=
      fun f => TcpLayerTopHandshakeSynRecvRstObsEnd.lastCall_snoc_sent (entries inc.log) tx more f
    have hset : ∀ defaults,
        Settings.read defaults (entries inc.log ++ [.sent tx more]) = Settings.read defaults (entries inc.log) :=
      fun d => by simp only [Settings.read, hlc]
    refine ⟨?_, TcpLayerTopHandshakeSynRecvRstObsEnd.listens_snoc_sent tx more inc.log,
      by rw [List.any_append]; simp [Entry.closeCall],
      by simp only [nagleOn, settingsNow, hlc],
      by unfold cubicOn; rw [hset],
      by simp only [r2Now, settingsNow, hlc],
      by unfold userTimeoutNow; rw [hset],
      by simp only [keepAliveNow, settingsNow, hlc],
      by simp only [reportsOn, settingsNow, hlc],
      by simp only [diffservNow, settingsNow, hlc],
      by simp only [ttlNow, settingsNow, hlc],
      by unfold openedPassively; rw [hlc]⟩
    unfold listening at hlist0 ⊢
    rw [hlc, TcpLayerTopHandshakeSynRecvRstObsEnd.proj_snoc_sent,
      show proj (entries inc.log) = inc.proto from rfl, he',
      TcpLayerTopTimersSendRfc.peerSyn_snoc_sent, TcpLayerTopTimersSendRfc.ourSyns_snoc_sent]
    rw [show proj (entries inc.log) = inc.proto from rfl, hne] at hlist0
    simp only [Bool.not_false, Bool.and_true] at hlist0
    rw [hne]
    cases hsyn : tx.seg.isSyn with
    | false => simp [hsyn]
    | true =>
      have hne_s : (ourSyns inc.proto ++ [tx.seg]).isEmpty = false := by cases ourSyns inc.proto <;> rfl
      simp [hsyn, hne_s, hlist0]
  case rcv =>
    simp only [Obs.Kept, TcpLayerTopFrame.keptOf, hproto]
    refine ⟨hrcv_eq, by unfold peerFinSeq; rw [hrcv_eq], ?_, ?_, ?_, ?_, ?_⟩
    · unfold rcvUpOffset
      rw [TcpLayerTopHandshakeReclaim.withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    · unfold rcvdData
      rw [TcpLayerTopHandshakeReclaim.withPrefix_snoc, List.map_append, List.sum_append]
      simp
    · unfold peerOctets; rw [recvOctets_snoc_sent_of_eq inc.agreed inc.proto tx hrcv_eq]
    · unfold acceptedBytes
      rw [TcpLayerTopHandshakeReclaim.withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    · exact recvOctets_snoc_sent_of_eq inc.agreed inc.proto tx hrcv_eq
  case listenLog =>
    simp only [Obs.Kept, TcpLayerTopFrame.keptOf]
    intro b port hll
    have hlt := hll.2.1
    rw [hlist0] at hlt; cases hlt
  case settingsRead =>
    simp only [Obs.Kept, TcpLayerTopFrame.keptOf, hentries]
    have hlc : ∀ {α : Type} (f : UserCall → Option α),
        lastCall (entries inc.log ++ [.sent tx more]) f = lastCall (entries inc.log) f :=
      fun f => TcpLayerTopHandshakeSynRecvRstObsEnd.lastCall_snoc_sent (entries inc.log) tx more f
    exact ⟨tsOfferSetting_snoc_other inc.agreed (entries inc.log) inc.start.isReopened _
        (fun _ _ h => by cases h),
      by simp only [challengeLimitNow, settingsNow, hlc],
      by simp only [challengeIntervalNow, settingsNow, hlc]⟩

/-- **100% unconditional `rtoAfter` preservation** across any `.sent` entry. -/
theorem rtoAfter_snoc_sent {M : Type} (p : RtoProfile) (a : Agreed)
    (tr : List (Entry M)) (x : Tx) (m : SendMore) :
    rtoAfter p a (tr ++ [.sent x m]) = rtoAfter p a tr := by
  unfold rtoAfter
  rw [TcpLayerTopHandshakeUserTrace.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  unfold rtoStep
  dsimp only
  rw [TcpLayerTopHandshakeSynRecvRstObsEnd.proj_snoc_sent,
    TcpLayerTopTimersSendRfc.established_snoc_sent]
  cases established a (proj tr) <;> simp

/-- Exact step equation for `lastSend` across appending `.sent x m`. -/
theorem lastSend_snoc_sent {M : Type} (p : RtoProfile) (a : Agreed)
    (tr : List (Entry M)) (x : Tx) (m : SendMore) (y : UInt32) :
    lastSend p a (tr ++ [.sent x m]) y =
      if streamSend a (proj tr) x.seg && occupies x.seg y then
        some (x.t, (rtoAfter p a tr).rto)
      else lastSend p a tr y := by
  unfold lastSend
  rw [TcpLayerTopHandshakeUserTrace.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- **100% unconditional `ReopenKept`** across `output.Conn.sent`. -/
theorem reopenKept_after_emit {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {lwB : PoolProofs.Lawful bR bM}
    {row row' : conn.Conn B E} {b : output.Built} {now end1 : U64}
    (hcore : SentCorePreserved row row')
    (hpost : SentPost lwB row row' b now end1) :
    ReopenKept row row' := by
  apply reopenKept_of_emit hcore
  intro hsr' hftw'
  have hre := hpost.reopen_eq
  have hst := hpost.state_eq
  change row'.incarnation.state = .SynReceived at hsr'
  by_cases hfb : (((b.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = true
  · rw [hfb] at hst
    simp only [↓reduceIte] at hst
    rw [hsr'] at hst
    cases h0 : row.incarnation.state <;> simp [h0] at hst
  · have hff : (((b.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = false :=
      Bool.eq_false_iff.mpr hfb
    rw [hff] at hre
    simp only [Bool.false_eq_true, ↓reduceIte] at hre
    exact ⟨by rw [← hre]; exact hftw', congrArg conn.ReopenState.saved hre⟩

/-- **100% unconditional `rto_sync` discharge** across `Layer.emit`. -/
theorem rto_sync_after_emit {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l l' : List (CallsEv Msg)} {nm : Nat} {row row' : conn.Conn Bf Rn}
    {inc : Inc Msg} {tx : Tx} {more : SendMore}
    (hrm0 : RowMatchesInc lwB lwE l nm row inc)
    (hcore : SentCorePreserved row row') :
    Fld.holds lwB lwE l' nm row' (Inc.appendOwn inc [.entry (.sent tx more)]) .rto_sync := by
  dsimp only [Fld.holds, TcpLayerTopFrame.appendOwn_agreed]
  intro hft'
  have hft : HasFourTuple row.state := hcore.hasFourTuple_iff.mp hft'
  have hent : entries (Inc.appendOwn inc [.entry (.sent tx more)]).log = entries inc.log ++ [.sent tx more] := by
    rw [appendOwn_entries]; rfl
  rw [hent, rtoAfter_snoc_sent]
  dsimp only [conn.Conn.rtt]
  rw [hcore.rtt_eq]
  exact hrm0.rto_sync hft

/-- **100% unconditional `ackedStreamOffset` preservation** across any `.sent` event. -/
theorem ackedStreamOffset_snoc_sent (a : Agreed) (p : List Event) (tx : Tx) :
    ackedStreamOffset a (p ++ [.sent tx]) = ackedStreamOffset a p := by
  unfold ackedStreamOffset
  rw [TcpLayerTopHandshakeReclaim.withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  dsimp only
  cases hi : (sndState a p).iss with
  | none => simp
  | some iss =>
    have huna : (sndStep a (sndState a p) (p, Event.sent tx)).una = (sndState a p).una := by
      unfold sndStep
      dsimp only
      split
      · rfl
      · rw [hi]
    rw [huna]
    have hlt_f : lt32 (sndState a p).una (sndState a p).una = false := by
      rw [← TcpProtoSpec.SerialEquivalence.lt32_eq]
      unfold Before.lt32
      simp
    simp [hlt_f]

/-- **100% unconditional `last_send_rto` discharge** across `Layer.emit`. -/
theorem last_send_rto_after_emit {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l l' : List (CallsEv Msg)} {nm : Nat} {row row' : conn.Conn Bf Rn}
    {pl : output.Plan} {end1 : U64}
    {inc : Inc Msg} {tx : Tx} {more : SendMore}
    (hrm0 : RowMatchesInc lwB lwE l nm row inc)
    (hcore : SentCorePreserved row row')
    (hcur : SentCursor row pl row' end1)
    (hseq_le : pl.seq.val ≤ row.incarnation.send.max.val)
    (hseq_ge : row.incarnation.send.una.val ≤ pl.seq.val ∨ pl.seq.val + 1 = row.incarnation.send.una.val)
    (hiss_le_max : row.incarnation.send.iss.val ≤ row.incarnation.send.max.val)
    (huna_le_max : row.incarnation.send.una.val ≤ row.incarnation.send.max.val)
    (hmax_span : row.incarnation.send.max.val - row.incarnation.send.una.val ≤ 1073741826)
    (hend_span : end1.val - row.incarnation.send.una.val ≤ 1073741826)
    (hseq : tx.seg.header.seq = UInt32.ofNat pl.seq.val)
    (hdlen : tx.seg.data.length = pl.text.val)
    (hsyn_bit : tx.seg.header.flags.syn = pl.flags.val.testBit 1)
    (hfin_bit : tx.seg.header.flags.fin = pl.flags.val.testBit 0) :
    Fld.holds lwB lwE l' nm row' (Inc.appendOwn inc [.entry (.sent tx more)]) .last_send_rto := by
  dsimp only [Fld.holds, TcpLayerTopFrame.appendOwn_agreed]
  have hpr : (Inc.appendOwn inc [.entry (.sent tx more)]).proto = inc.proto ++ [.sent tx] := by
    rw [appendOwn_proto]; rfl
  have hent : entries (Inc.appendOwn inc [.entry (.sent tx more)]).log = entries inc.log ++ [.sent tx more] := by
    rw [appendOwn_entries]; rfl
  rw [hpr, hent]
  intro hft' hest' y t0 r0 hout' hls'
  have hft : HasFourTuple row.state := hcore.hasFourTuple_iff.mp hft'
  rw [TcpLayerTopTimersSendRfc.established_snoc_sent] at hest'
  rw [lastSend_snoc_sent] at hls'
  rw [rtoAfter_snoc_sent]
  by_cases hso : (streamSend inc.agreed (proj (entries inc.log)) tx.seg && occupies tx.seg y) = true
  · rw [hso] at hls'
    simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hls'
    rw [← hls'.2]
  · have hsf : (streamSend inc.agreed (proj (entries inc.log)) tx.seg && occupies tx.seg y) = false :=
      Bool.eq_false_iff.mpr hso
    rw [hsf] at hls'
    simp only [Bool.false_eq_true, ↓reduceIte] at hls'
    have hout0 : outstanding (sndState inc.agreed inc.proto) y = true := by
      rw [TcpLayerTopTimersSendRfc.sndState_snoc_sent] at hout'
      unfold sndStep at hout'
      dsimp only at hout'
      split at hout'
      · exact hout'
      · rename_i hnrst
        have hnrst_f : tx.seg.header.flags.rst = false ∧ keepAliveForm (sndState inc.agreed inc.proto) tx.seg = false := by
          cases hr : tx.seg.header.flags.rst <;> cases hk : keepAliveForm (sndState inc.agreed inc.proto) tx.seg <;>
            simp [hr, hk] at hnrst ⊢
        have hsyn_lt : row.incarnation.send.iss.val < row.incarnation.send.max.val := by
          by_contra hge
          have heq : row.incarnation.send.max.val = row.incarnation.send.iss.val := by omega
          have hnil := (hrm0.unsent_syn_no_syns hft heq).1
          have hsf0 := (sndState_iss_none_of_ourSyns_nil inc.agreed inc.proto hnil).2
          unfold established at hest'
          simp only [Bool.and_eq_true] at hest'
          rw [hsf0] at hest'; cases hest'.2
        have hsnd0 := hrm0.snd_sync hft hsyn_lt
        obtain ⟨hiss, huna0, hnxt0, _, _, _⟩ := hsnd0
        rw [hiss] at hout'
        dsimp only at hout'
        by_cases hlt_e : lt32 (sndState inc.agreed inc.proto).nxt
            (tx.seg.header.seq + UInt32.ofNat tx.seg.segLen) = true
        · rw [hlt_e] at hout'
          simp only [↓reduceIte] at hout'
          unfold outstanding at hout' ⊢
          rw [hiss]
          simp only [Option.isSome_some, Bool.true_and] at hout' ⊢
          by_cases hin0 : inRange32 (sndState inc.agreed inc.proto).una
              ((sndState inc.agreed inc.proto).nxt - (sndState inc.agreed inc.proto).una).toNat y = true
          · exact hin0
          · exfalso
            have hseglen_eq : tx.seg.segLen = end1.val - pl.seq.val := by
              unfold Segment.segLen
              rw [hdlen, hsyn_bit, hfin_bit, hcur.end_val]
              have hs_iff : pl.flags.val.testBit 1 = (((pl.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8) := by
                cases hb : pl.flags.val.testBit 1
                · symm; apply Bool.eq_false_iff.mpr; intro hne
                  apply bne_iff_ne.mp hne; apply (syn_fin_syn_eq _).mpr
                  apply UScalar.eq_of_val_eq; rw [UScalar.val_and]
                  have : arrive.SYN.val = 2 ^ 1 := by unfold arrive.SYN; decide
                  rw [this, Nat.and_two_pow, hb]; rfl
                · symm; apply bne_iff_ne.mpr; intro h0
                  have hs0 := (syn_fin_syn_eq _).mp h0
                  have hv := congrArg UScalar.val hs0; rw [UScalar.val_and] at hv
                  have : arrive.SYN.val = 2 ^ 1 := by unfold arrive.SYN; decide
                  rw [this, Nat.and_two_pow, hb] at hv; simp at hv
              have hf_iff : pl.flags.val.testBit 0 = (((pl.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) := by
                cases hb : pl.flags.val.testBit 0
                · symm; apply Bool.eq_false_iff.mpr; intro hne
                  apply bne_iff_ne.mp hne; apply (syn_fin_fin_eq _).mpr
                  apply UScalar.eq_of_val_eq; rw [UScalar.val_and]
                  have : arrive.FIN.val = 2 ^ 0 := by unfold arrive.FIN; decide
                  rw [this, Nat.and_two_pow, hb]; rfl
                · symm; apply bne_iff_ne.mpr; intro h0
                  have hf0 := (syn_fin_fin_eq _).mp h0
                  have hv := congrArg UScalar.val hf0; rw [UScalar.val_and] at hv
                  have : arrive.FIN.val = 2 ^ 0 := by unfold arrive.FIN; decide
                  rw [this, Nat.and_two_pow, hb] at hv; simp at hv
              rw [hs_iff, hf_iff]; omega
            have hend_ge : pl.seq.val ≤ end1.val := by rw [hcur.end_val]; omega
            have hstream_t : streamSend inc.agreed inc.proto tx.seg = true := by
              unfold streamSend
              have hpos : 0 < tx.seg.segLen := by
                by_contra h0
                have hz : tx.seg.segLen = 0 := by omega
                rw [hz] at hlt_e
                have heq_e : tx.seg.header.seq + UInt32.ofNat 0 = UInt32.ofNat pl.seq.val := by
                  rw [hseq]; simp
                rw [heq_e, hnxt0, ← TcpProtoSpec.SerialEquivalence.lt32_eq] at hlt_e
                have hsub_ms : (UInt32.ofNat pl.seq.val - UInt32.ofNat row.incarnation.send.max.val).toNat =
                    if pl.seq.val = row.incarnation.send.max.val then 0
                    else 4294967296 - (row.incarnation.send.max.val - pl.seq.val) := by
                  rw [UInt32.toNat_sub]; simp only [UInt32.toNat_ofNat']
                  have hdiff_lt : row.incarnation.send.max.val - pl.seq.val ≤ 1073741827 := by omega
                  have hm_eq : row.incarnation.send.max.val % 4294967296 =
                      (pl.seq.val + (row.incarnation.send.max.val - pl.seq.val)) % 4294967296 := by
                    congr 1; omega
                  split <;> omega
                change decide (0 < (UInt32.ofNat pl.seq.val - UInt32.ofNat row.incarnation.send.max.val).toNat ∧
                  (UInt32.ofNat pl.seq.val - UInt32.ofNat row.incarnation.send.max.val).toNat < 2147483648) = true at hlt_e
                rw [hsub_ms] at hlt_e
                simp only [decide_eq_true_eq] at hlt_e
                split at hlt_e <;> omega
              simp [hnrst_f.1, hnrst_f.2, hpos]
            have hocc_t : occupies tx.seg y = true := by
              unfold occupies
              rw [← TcpProtoSpec.SerialEquivalence.inRange32_eq] at hout' hin0 ⊢
              unfold Before.inRange32 at hout' hin0 ⊢
              rw [huna0, hnxt0] at hin0
              rw [huna0] at hout'
              rw [hseq] at hout' ⊢
              have hdiff_m : (UInt32.ofNat row.incarnation.send.max.val - UInt32.ofNat row.incarnation.send.una.val).toNat =
                  row.incarnation.send.max.val - row.incarnation.send.una.val := by
                rw [UInt32.toNat_sub]; simp only [UInt32.toNat_ofNat']
                have : row.incarnation.send.max.val % 4294967296 =
                    (row.incarnation.send.una.val + (row.incarnation.send.max.val - row.incarnation.send.una.val)) % 4294967296 := by
                  congr 1; omega
                omega
              have he_eq : UInt32.ofNat pl.seq.val + UInt32.ofNat tx.seg.segLen = UInt32.ofNat end1.val := by
                rw [hseglen_eq, ← UInt32.ofNat_add]; congr 1; omega
              rw [he_eq] at hout'
              have hle_ue : row.incarnation.send.una.val ≤ end1.val := by
                by_contra hlt_eu
                have heq_e1 : end1.val = pl.seq.val := by omega
                have hlt_em : end1.val < row.incarnation.send.max.val := by omega
                rw [hseq, he_eq, hnxt0, ← TcpProtoSpec.SerialEquivalence.lt32_eq] at hlt_e
                have hsub_me : (UInt32.ofNat end1.val - UInt32.ofNat row.incarnation.send.max.val).toNat =
                    4294967296 - (row.incarnation.send.max.val - end1.val) := by
                  rw [UInt32.toNat_sub]; simp only [UInt32.toNat_ofNat']
                  have hm_eq : row.incarnation.send.max.val % 4294967296 =
                      (end1.val + (row.incarnation.send.max.val - end1.val)) % 4294967296 := by
                    congr 1; omega
                  omega
                change decide (0 < (UInt32.ofNat end1.val - UInt32.ofNat row.incarnation.send.max.val).toNat ∧
                  (UInt32.ofNat end1.val - UInt32.ofNat row.incarnation.send.max.val).toNat < 2147483648) = true at hlt_e
                rw [hsub_me] at hlt_e; simp only [decide_eq_true_eq] at hlt_e; omega
              have hdiff_e : (UInt32.ofNat end1.val - UInt32.ofNat row.incarnation.send.una.val).toNat =
                  end1.val - row.incarnation.send.una.val := by
                rw [UInt32.toNat_sub]; simp only [UInt32.toNat_ofNat']
                have : end1.val % 4294967296 =
                    (row.incarnation.send.una.val + (end1.val - row.incarnation.send.una.val)) % 4294967296 := by
                  congr 1; omega
                omega
              rw [hdiff_m] at hin0
              rw [hdiff_e] at hout'
              simp only [decide_eq_true_eq, decide_eq_false_iff_not] at hout' hin0 ⊢
              dsimp only [conn.Conn.send] at hmax_span hend_span hseq_le hseq_ge hin0 hout' ⊢
              have hy_ge : row.incarnation.send.max.val - row.incarnation.send.una.val ≤
                  (y - UInt32.ofNat row.incarnation.send.una.val).toNat := by omega
              have hsub_y : (y - UInt32.ofNat pl.seq.val).toNat < end1.val - pl.seq.val := by
                have hpow32 : (2 ^ 32 : Nat) = 4294967296 := rfl
                have hy_lt : y.toNat < 4294967296 := y.toNat_lt
                have hu_lt : row.incarnation.send.una.val % 4294967296 < 4294967296 := Nat.mod_lt _ (by decide)
                have hs_lt : pl.seq.val % 4294967296 < 4294967296 := Nat.mod_lt _ (by decide)
                have hsub_u : (y - UInt32.ofNat row.incarnation.send.una.val).toNat =
                    if row.incarnation.send.una.val % 4294967296 ≤ y.toNat
                    then y.toNat - row.incarnation.send.una.val % 4294967296
                    else 4294967296 - row.incarnation.send.una.val % 4294967296 + y.toNat := by
                  rw [UInt32.toNat_sub]; simp only [UInt32.toNat_ofNat', hpow32]; split <;> omega
                have hsub_s : (y - UInt32.ofNat pl.seq.val).toNat =
                    if pl.seq.val % 4294967296 ≤ y.toNat
                    then y.toNat - pl.seq.val % 4294967296
                    else 4294967296 - pl.seq.val % 4294967296 + y.toNat := by
                  rw [UInt32.toNat_sub]; simp only [UInt32.toNat_ofNat', hpow32]; split <;> omega
                rw [hsub_s]; rw [hsub_u] at hy_ge hout'
                rcases hseq_ge with hge_s | hka_s
                · have hps_mod : pl.seq.val % 4294967296 =
                      if row.incarnation.send.una.val % 4294967296 + (pl.seq.val - row.incarnation.send.una.val) < 4294967296
                      then row.incarnation.send.una.val % 4294967296 + (pl.seq.val - row.incarnation.send.una.val)
                      else row.incarnation.send.una.val % 4294967296 + (pl.seq.val - row.incarnation.send.una.val) - 4294967296 := by
                    have h1 : pl.seq.val % 4294967296 =
                        (row.incarnation.send.una.val % 4294967296 + (pl.seq.val - row.incarnation.send.una.val)) % 4294967296 := by
                      rw [Nat.mod_add_mod]; congr 1; omega
                    rw [h1]; split <;> omega
                  rw [hps_mod]
                  split_ifs at hy_ge hout' ⊢ <;> omega
                · have hu_mod : row.incarnation.send.una.val % 4294967296 =
                      if pl.seq.val % 4294967296 + 1 < 4294967296
                      then pl.seq.val % 4294967296 + 1 else 0 := by
                    have h1 : row.incarnation.send.una.val % 4294967296 =
                        (pl.seq.val % 4294967296 + 1) % 4294967296 := by
                      rw [Nat.mod_add_mod]; congr 1; omega
                    rw [h1]; split <;> omega
                  rw [hu_mod] at hy_ge hout'
                  split_ifs at hy_ge hout' ⊢ <;> omega
              rw [hseglen_eq]
              exact hsub_y
            have : (streamSend inc.agreed (proj (entries inc.log)) tx.seg && occupies tx.seg y) = true := by
              rw [show proj (entries inc.log) = inc.proto from rfl]; simp [hstream_t, hocc_t]
            rw [this] at hsf; cases hsf
        · have hlf : lt32 (sndState inc.agreed inc.proto).nxt
              (tx.seg.header.seq + UInt32.ofNat tx.seg.segLen) = false := Bool.eq_false_iff.mpr hlt_e
          rw [hlf] at hout'
          unfold outstanding at hout' ⊢
          rw [hiss]; simpa using hout'
    exact hrm0.last_send_rto hft hest' y t0 r0 hout0 hls'

/-- A send retains a saturated hold or allocates it at the effective send clock. -/
theorem ecn_hold_clock_after_emit {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {row row' : conn.Conn Bf Rn}
    {b : output.Built} {beforeClock now endSeq : U64}
    (run : output.Conn.sent bR bM eR eM row b now = ok row')
    (post : SentPost lwB row row' b now endSeq) (core : SentCorePreserved row row')
    (rtoLower : 1000 ≤ row.rtt.rto.val) (rtoUpper : row.rtt.rto.val ≤ 60000)
    (prior : EcnHoldClock row beforeClock) (clockMono : beforeClock.val ≤ now.val) :
    EcnHoldClock row' now := by
  obtain ⟨_, _, timer, _, _⟩ := sent_retransmit_timer bR bM eR eM now row row' b rtoLower run
  intro four live held far
  have beforeFour := core.hasFourTuple_iff.mp four
  have beforeLive : row.state ≠ .TimeWait := by
    intro waiting
    change row.incarnation.state = .TimeWait at waiting
    rcases core.state_step with same | ⟨transition, _⟩ | ⟨transition, _⟩ | ⟨transition, _⟩
    · exact live (same.trans waiting)
    · rw [waiting] at transition; cases transition
    · rw [waiting] at transition; cases transition
    · rw [waiting] at transition; cases transition
  rcases timer with retained | allocated
  · exact (prior beforeFour beforeLive (post.ecn_hold_le held) (retained.symm.trans far)).trans clockMono
  · change row'.timers.retransmit.val =
      min (now.val + min row.rtt.rto.val seq.FAR.val) U64.max at allocated
    rw [far] at allocated
    apply rto_clock_near_max rtoUpper
    omega

/-- The ECN data end (`TcpLayerTier1.eceDataEnd`, SND.MAX less a sent FIN) does not fall across
`output.Conn.sent`. Without a FIN in the plan the row's FIN is kept (`SentPost.fin_eq`) and SND.MAX
only rises. A FIN that was already sent stays one below SND.MAX. A queued FIN the plan sends sits at
SND.NXT, past the SYN (`PlanFlagFacts.fin_queued_at_next`), and so at or past SND.MAX: above ISS
the queued text ends there (`FinOk`, `RowsInv.send_max_le_buf`); at ISS the send buffer is empty
(`hfin_cursor`) and SND.MAX is at most ISS + 1. -/
theorem eceDataEnd_mono_after_emit {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {lwB : PoolProofs.Lawful bR bM}
    {row row' : conn.Conn B E} {b : output.Built} {now end1 : U64}
    (hcur : SentCursor row b.plan row' end1)
    (hpost : SentPost lwB row row' b now end1)
    (hff : PlanFlagFacts row b.plan)
    (hfinOk : TcpLayerSegmentFin.FinOk row b.plan)
    (hiss_next : row.send.iss.val ≤ row.send.next.val)
    (hmax_buf : row.send.max.val ≤ textStart row + row.send_buffer.len.val +
      (match row.send.fin with | .Sent at' => if row.send.una.val ≤ at'.val then 1 else 0 | _ => 0))
    (hfin_cursor : b.plan.flags.val.testBit 0 = true →
      row.incarnation.send.iss.val < row.incarnation.send.una.val ∨
      (b.plan.text.val = 0 ∧ row.send_buffer.len.val = 0 ∧
        textStart row ≤ row.incarnation.send.max.val)) :
    (TcpLayerTier1.eceDataEnd row.send).val ≤ (TcpLayerTier1.eceDataEnd row'.send).val := by
  have hmax'v : row'.send.max.val = max end1.val row.send.max.val := hcur.max_val
  by_cases hfin_b : (((b.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = true
  · have hbit0 : b.plan.flags.val.testBit 0 = true := by
      have hne0 : (b.plan.flags &&& arrive.FIN) ≠ 0#u8 := by
        intro h0; exact (bne_iff_ne.mp hfin_b) ((syn_fin_fin_eq _).mpr h0)
      have hv : (b.plan.flags &&& arrive.FIN).val ≠ 0 := fun h0 => hne0 (UScalar.eq_of_val_eq h0)
      rw [UScalar.val_and] at hv
      have hf1 : arrive.FIN.val = 2 ^ 0 := by unfold arrive.FIN; decide
      rw [hf1, Nat.and_two_pow] at hv
      cases hb : b.plan.flags.val.testBit 0 <;> simp [hb] at hv; rfl
    obtain ⟨howed, _, huna_le, hend_ge, _⟩ := hfinOk hbit0
    have hend1 : b.plan.seq.val + b.plan.text.val + 1 ≤ end1.val := by
      rw [hcur.end_val]; repeat' split
      all_goals omega
    have hfin' : row'.send.fin =
        conn.Fin.Sent (UScalar.mk (BitVec.ofNat 64 (b.plan.seq.val + b.plan.text.val))) := by
      change row'.incarnation.send.fin = _; rw [hpost.fin_eq, hfin_b]; rfl
    rw [TcpLayerTier1.eceDataEnd_val_of_sent hfin']
    cases hf0 : row.send.fin with
    | Sent x => rw [TcpLayerTier1.eceDataEnd_val_of_sent hf0]; omega
    | None => exact absurd hf0 howed
    | Queued =>
      rw [TcpLayerTier1.eceDataEnd_of_fin_queued hf0]
      obtain ⟨hseq, hnext_ne⟩ := hff.fin_queued_at_next hbit0 hf0
      have hseqv : b.plan.seq.val = row.send.next.val := by rw [hseq]
      have hne : row.send.next.val ≠ row.send.iss.val := fun h => hnext_ne (UScalar.eq_of_val_eq h)
      simp only [hf0, Nat.add_zero] at hmax_buf
      have huna_le' : row.send.una.val ≤ b.plan.seq.val := huna_le
      have hend_ge' : row.send.una.val + row.send_buffer.len.val ≤ b.plan.seq.val + b.plan.text.val :=
        hend_ge
      unfold textStart at hmax_buf hfin_cursor
      rcases hfin_cursor hbit0 with hlt | ⟨_, hbuf0, _⟩
      · have hlt' : row.send.iss.val < row.send.una.val := hlt
        omega
      · omega
  · have hfin_f : (((b.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = false :=
      Bool.eq_false_iff.mpr hfin_b
    have hfin' : row'.send.fin = row.send.fin := by
      change row'.incarnation.send.fin = _; rw [hpost.fin_eq, hfin_f]; rfl
    cases hf0 : row.send.fin with
    | Sent x =>
      rw [TcpLayerTier1.eceDataEnd_val_of_sent hf0, TcpLayerTier1.eceDataEnd_val_of_sent (hfin'.trans hf0)]
      omega
    | None =>
      rw [TcpLayerTier1.eceDataEnd_of_fin_none hf0, TcpLayerTier1.eceDataEnd_of_fin_none (hfin'.trans hf0)]
      omega
    | Queued =>
      rw [TcpLayerTier1.eceDataEnd_of_fin_queued hf0,
        TcpLayerTier1.eceDataEnd_of_fin_queued (hfin'.trans hf0)]
      omega

/-- A sent FIN at or above SND.UNA lies below SND.MAX. The spec's SND.NXT after our FIN is the FIN
plus one (`TcpProtoSpec.SendStream.nxt_eq_of_ourFinSeq`, through `fin_sent_iff`), the row's SND.MAX
is that SND.NXT (`snd_sync`), and the FIN ends the buffered text (`slot_wf`), so it is within 2^31
of SND.MAX: the two agree modulo 2^32 only as FIN + 1 = SND.MAX. -/
theorem finSent_lt_max {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    {net : Network} {cfg : LocalConfig} {at0 : U64}
    (hrm0 : RowMatchesInc lwB lwE l nm row inc)
    (events : ∀ pe ∈ withPrefix inc.proto, EventOk net cfg inc.agreed pe)
    (hft : HasFourTuple row.state)
    (hiss : row.send.iss.val < row.send.max.val)
    (hum : row.send.una.val ≤ row.send.max.val)
    (hfin : row.send.fin = conn.Fin.Sent at0)
    (hat : at0.val = textStart row + row.send_buffer.len.val)
    (hbuf : row.send_buffer.len.val < 2147483648) :
    at0.val < row.send.max.val := by
  have hseq := (hrm0.fin_sent_iff hft).1 at0 hfin
  have hnxt := TcpProtoSpec.SendStream.nxt_eq_of_ourFinSeq events hseq
  have hsync := hrm0.snd_sync hft hiss
  dsimp only at hsync
  obtain ⟨-, -, hnx, -⟩ := hsync
  have e : UInt32.ofNat row.send.max.val = UInt32.ofNat at0.val + 1 := hnx.symm.trans hnxt
  have hv := congrArg UInt32.toNat e
  simp only [UInt32.toNat_add, UInt32.toNat_ofNat', UInt32.toNat_one, Nat.reducePow] at hv
  unfold textStart at hat
  omega

/-- **100% unconditional `rcv_sync` discharge** across `Layer.emit` (using `emitSendLocal_receiveState_snoc`,
`sentAcks_snoc_sent`, and `SentPost.ack_set` / `SentPost.ack_clear`), given the reachability bound
`hearly_fin : row.recv_cold.early_fin = seq.FAR ∨ row.recv_cold.early_fin.val < row.recv.edge.val`. -/
theorem rcv_sync_after_emit {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l l' : List (CallsEv Msg)} {nm : Nat} {row row' : conn.Conn Bf Rn}
    {b : output.Built} {now end1 : U64}
    {inc : Inc Msg} {tx : Tx} {more : SendMore}
    (hrm0 : RowMatchesInc lwB lwE l nm row inc)
    (hcore : SentCorePreserved row row')
    (hpost : SentPost lwB row row' b now end1)
    (hloc : tx.loc = emitSendLocal inc.agreed inc.proto row b.plan.seq tx.seg)
    (hno_rst : tx.seg.header.flags.rst = false)
    (_hack_iff : tx.seg.header.flags.ack = true ↔ (b.plan.flags &&& arrive.ACK) ≠ 0#u8)
    (hack_val : tx.seg.header.flags.ack = true → tx.seg.header.ack = UInt32.ofNat row.incarnation.recv.next.val)
    (hwin_le : tx.seg.header.flags.ack = true →
      (if tx.seg.isSyn then tx.seg.header.window.toNat
       else tx.seg.header.window.toNat * 2 ^ rcvShiftNow inc.agreed inc.proto) ≤
        row'.incarnation.recv.edge.val - row.incarnation.recv.next.val)
    (hedge_lt : row'.incarnation.recv.edge.val < seq.LIMIT.val - 1)
    (hearly_fin : row.recv_cold.early_fin = seq.FAR ∨ row.recv_cold.early_fin.val < row.recv.edge.val) :
    Fld.holds lwB lwE l' nm row' (Inc.appendOwn inc [.entry (.sent tx more)]) .rcv_sync := by
  dsimp only [Fld.holds, TcpLayerTopFrame.appendOwn_agreed]
  have hpr : (Inc.appendOwn inc [.entry (.sent tx more)]).proto = inc.proto ++ [.sent tx] := by
    rw [appendOwn_proto]; rfl
  rw [hpr]
  intro hft' hnss'
  have hft : HasFourTuple row.state := hcore.hasFourTuple_iff.mp hft'
  have hnss : row.state ≠ .SynSent := by
    intro hss
    apply hnss'
    rcases hcore.state_step with e | ⟨e1, _⟩ | ⟨e1, _⟩ | ⟨e1, _⟩
    · exact e.trans hss
    · change row.incarnation.state = .SynSent at hss; rw [e1] at hss; cases hss
    · change row.incarnation.state = .SynSent at hss; rw [e1] at hss; cases hss
    · change row.incarnation.state = .SynSent at hss; rw [e1] at hss; cases hss
  obtain ⟨rs, hrs, hnxt, hfd, hfin, hpf, hsa1, hsa2, hq⟩ := hrm0.rcv_sync hft hnss
  have hedge_le : row.incarnation.recv.edge.val ≤ row'.incarnation.recv.edge.val := by
    by_cases ha : (b.plan.flags &&& arrive.ACK) ≠ 0#u8
    · exact (hpost.ack_set ha).2.2.2.2.1
    · rw [(hpost.ack_clear (Classical.not_not.mp ha)).2.2.2.2]
  have hrs' : receiveState inc.agreed (inc.proto ++ [.sent tx]) = some rs := by
    rw [emitSendLocal_receiveState_snoc inc.agreed inc.proto row b.plan.seq tx hloc]; exact hrs
  have hpf' : peerFinSeq inc.agreed (inc.proto ++ [.sent tx]) = peerFinSeq inc.agreed inc.proto := by
    unfold peerFinSeq
    rw [emitSendLocal_receiveState_snoc inc.agreed inc.proto row b.plan.seq tx hloc]
  have hkf : keptPeerFin row' = keptPeerFin row := by
    unfold keptPeerFin
    dsimp only [conn.Conn.recv, conn.Conn.recv_cold] at hearly_fin ⊢
    simp only [hcore.recv_fin_eq, hcore.recv_next_eq, hcore.recv_cold_eq]
    rcases hearly_fin with hfar | hlt
    · have hlim_lt : seq.LIMIT.val - 1 < seq.FAR.val := by
        unfold seq.LIMIT seq.FAR; decide
      have h1 : ¬ row.incarnation.recv_cold.early_fin.val < row'.incarnation.recv.edge.val := by
        rw [hfar]; omega
      have h2 : ¬ row.incarnation.recv_cold.early_fin.val < row.incarnation.recv.edge.val := by
        rw [hfar]; omega
      simp [h1, h2]
    · have hlt' : row.incarnation.recv_cold.early_fin.val < row'.incarnation.recv.edge.val := by omega
      simp [hlt, hlt']
  dsimp only [conn.Conn.recv] at hsa1 hsa2
  refine ⟨rs, hrs', by dsimp only [conn.Conn.recv]; rw [hcore.recv_next_eq]; exact hnxt,
    by dsimp only [conn.Conn.recv]; rw [hcore.recv_fin_eq]; exact hfd,
    fun hrf => by
      dsimp only [conn.Conn.recv] at hrf; rw [hcore.recv_fin_eq] at hrf
      rw [hkf]; exact hfin hrf,
    by rw [hpf']; dsimp only [conn.Conn.recv]; rw [hcore.recv_fin_eq]; exact hpf,
    ?_, ?_,
    fun y hy => by rw [hcore.early_eq]; exact hq y hy⟩
  · -- `sentAcks` monotonicity (clause 1)
    dsimp only [conn.Conn.recv]
    rw [hcore.recv_next_eq, TcpLayerTopTimersSendRfc.sentAcks_snoc_sent]
    intro w hw y hle hin
    by_cases hack : tx.seg.header.flags.ack = true
    · rw [hack, hno_rst] at hw
      simp only [Bool.not_false, Bool.and_true, ↓reduceIte, List.mem_append, List.mem_filterMap,
        List.mem_singleton] at hw
      rcases hw with ⟨sa, hsa, hrem⟩ | rfl
      · rw [hack_val hack] at hrem
        obtain ⟨hw1, hw2⟩ := hsa2 sa hsa w hrem
        rw [hw1] at hin
        rw [← TcpProtoSpec.SerialEquivalence.inRange32_eq] at hin ⊢
        unfold Before.inRange32 at hin ⊢
        simp only [decide_eq_true_eq] at hin ⊢
        omega
      · rw [hack_val hack] at hin
        have hw_le := hwin_le hack
        rw [← TcpProtoSpec.SerialEquivalence.inRange32_eq] at hin ⊢
        unfold Before.inRange32 at hin ⊢
        simp only [decide_eq_true_eq] at hin ⊢
        omega
    · have haf : tx.seg.header.flags.ack = false := Bool.eq_false_iff.mpr hack
      rw [haf] at hw
      simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hw
      have h0 := hsa1 w hw y hle hin
      rw [← TcpProtoSpec.SerialEquivalence.inRange32_eq] at h0 ⊢
      unfold Before.inRange32 at h0 ⊢
      simp only [decide_eq_true_eq] at h0 ⊢
      omega
  · -- `remainingWindow` bound (clause 2)
    dsimp only [conn.Conn.recv]
    rw [hcore.recv_next_eq, TcpLayerTopTimersSendRfc.sentAcks_snoc_sent]
    intro sa hsa w hrem
    by_cases hack : tx.seg.header.flags.ack = true
    · rw [hack, hno_rst] at hsa
      simp only [Bool.not_false, Bool.and_true, ↓reduceIte, List.mem_append, List.mem_filterMap,
        List.mem_singleton] at hsa
      rcases hsa with ⟨sa0, hsa0, hrem0⟩ | rfl
      · rw [hack_val hack] at hrem0
        obtain ⟨hw1, hw2⟩ := hsa2 sa0 hsa0 sa hrem0
        unfold remainingWindow at hrem
        rw [hw1] at hrem
        have hle_self : le32 (UInt32.ofNat row.incarnation.recv.next.val)
            (UInt32.ofNat row.incarnation.recv.next.val) = true := by
          rw [← TcpProtoSpec.SerialEquivalence.le32_eq]; unfold Before.le32; simp
        simp only [hle_self, ↓reduceIte, UInt32.sub_self, UInt32.toNat_zero, Nat.sub_zero] at hrem
        split at hrem
        · obtain rfl := Option.some.inj hrem
          exact ⟨rfl, by omega⟩
        · cases hrem
      · rw [hack_val hack] at hrem
        unfold remainingWindow at hrem
        have hle_self : le32 (UInt32.ofNat row.incarnation.recv.next.val)
            (UInt32.ofNat row.incarnation.recv.next.val) = true := by
          rw [← TcpProtoSpec.SerialEquivalence.le32_eq]; unfold Before.le32; simp
        simp only [hle_self, ↓reduceIte, UInt32.sub_self, UInt32.toNat_zero, Nat.sub_zero] at hrem
        have hwl := hwin_le hack
        cases hsyn_w : tx.seg.isSyn <;> simp only [hsyn_w, ↓reduceIte, Bool.false_eq_true] at hrem hwl
        all_goals
          split at hrem
          · obtain rfl := Option.some.inj hrem
            exact ⟨rfl, hwl⟩
          · cases hrem
    · have haf : tx.seg.header.flags.ack = false := Bool.eq_false_iff.mpr hack
      rw [haf] at hsa
      simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hsa
      obtain ⟨hw1, hw2⟩ := hsa2 sa hsa w hrem
      exact ⟨hw1, by omega⟩

private theorem no_owed_rst_snoc_sent (a : Agreed) (p : List Event) (tx : Tx)
    (hno_rst : tx.seg.header.flags.rst = false)
    (h0 : ∀ o, Reply.rst o ∉ owedReplies a p) :
    ∀ o, Reply.rst o ∉ owedReplies a (p ++ [.sent tx]) := by
  rw [TcpLayerTopTimersSendRfc.owedReplies_snoc_sent]
  intro o ho
  unfold TcpProtoSpec.owedStep at ho
  dsimp only at ho
  rw [hno_rst] at ho
  simp only [Bool.false_eq_true, ↓reduceIte] at ho
  cases hq : owedReplies a p with
  | nil => rw [hq] at ho; cases ho
  | cons r rest =>
    rw [hq] at ho
    dsimp only at ho
    exact h0 o (by rw [hq]; exact List.mem_cons_of_mem r (List.mem_filter.mp ho).1)

/-- The planned data was selected after the native send cursor passed ISS. -/
theorem prepared_text_has_iss {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {row : conn.Conn B E} {built : output.Built} {len : Usize}
    (ready : PreparedRowReady bR bM eR eM row built len)
    (positive : 0 < built.plan.text.val) :
    row.send.iss.val < row.send.max.val := by
  obtain ⟨source, send, plan⟩ := ready.plan_origin positive
  have cursor := plan_text_after_syn_cursor bR bM eR eM source built.plan plan positive
  have sendFields : source.incarnation.send = row.incarnation.send := send
  rw [sendFields] at cursor
  have ne : row.send.next.val ≠ row.send.iss.val :=
    fun eq => cursor (UScalar.eq_of_val_eq eq)
  exact Nat.lt_of_lt_of_le
    (Nat.lt_of_le_of_ne ready.iss_next (Ne.symm ne)) ready.next_max

/-- The send sequence of a positive payload is inside the live text, even
before the SYN is acknowledged. A data octet at ISS would be neither a
retransmission nor in the forward range starting at the logged SND.NXT. -/
theorem prepared_text_starts_in_stream {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn B E} {inc : Inc Msg}
    {built : output.Built} {len : Usize} {net : Network} {cfg : LocalConfig} {tx : Tx}
    (ready : PreparedRowReady bR bM eR eM row built len)
    (matched : RowMatchesInc lwB lwE l nm row inc)
    (shape : ShapeOk (entries inc.log))
    (events : ∀ pe ∈ withPrefix inc.proto, EventOk net cfg inc.agreed pe)
    (span : TcpLayerSegmentFin.PlanTextSpan row built.plan)
    (sendOk : SendOk net cfg inc.agreed inc.proto tx)
    (seqEq : tx.seg.header.seq = UInt32.ofNat built.plan.seq.val)
    (textEq : tx.seg.data.length = built.plan.text.val)
    (synBit : tx.seg.header.flags.syn = built.plan.flags.val.testBit 1)
    (noRst : tx.seg.header.flags.rst = false)
    (flight : row.send.max.val - row.send.una.val ≤ 1073741826)
    (positive : 0 < built.plan.text.val) :
    textStart row ≤ built.plan.seq.val := by
  obtain ⟨start, _, noSynPlan⟩ := span positive
  have unaSeq : row.send.una.val ≤ built.plan.seq.val := start
  unfold textStart
  apply Nat.max_le.mpr
  refine ⟨unaSeq, ?_⟩
  by_contra outside
  have issUna := ready.iss_una
  have atIss : built.plan.seq.val = row.send.iss.val := by omega
  have unaIss : row.send.una.val = row.send.iss.val := by omega
  have issMax := prepared_text_has_iss ready positive
  obtain ⟨iss, _, nxt, synAcked, _, _⟩ := matched.snd_sync ready.live issMax
  have unacked : (sndState inc.agreed inc.proto).synAcked = false := by
    rw [synAcked, unaIss]; simp
  have noSyn := synBit.trans noSynPlan
  have dataSeq : tx.seg.firstDataSeq = UInt32.ofNat row.send.iss.val := by
    simp [Segment.firstDataSeq, seqEq, atIss, noSyn]
  have notKeepAlive : keepAliveForm (sndState inc.agreed inc.proto) tx.seg = false := by
    simp [keepAliveForm, unacked]
  rcases TcpLayerTopDataSend.seqState_ackedStreamOffset (entries inc.log) shape events with
    ⟨missing, _, _, _⟩ | ⟨s, u, first, stream, _⟩
  · change (sndState inc.agreed inc.proto).iss = none at missing
    rw [iss] at missing
    cases missing
  · change (sndState inc.agreed inc.proto).iss = some s at first
    have sEq := Option.some.inj (first.symm.trans iss)
    subst s
    change TcpProtoSpec.SendStream.HasIss _ _ inc.proto _ _ u at stream
    have uZero := stream.uZero unacked
    have sentBound := stream.span
    have absent : (sentOctets inc.agreed inc.proto).find?
        (fun octet => octet.seq == UInt32.ofNat row.send.iss.val) = none := by
      apply List.find?_eq_none.mpr
      intro octet member equal
      obtain ⟨m, _, position, limit, _⟩ := stream.octets octet member
      have seqMatch := beq_iff_eq.mp equal
      rw [position] at seqMatch
      have zeroPos : UInt32.ofNat row.send.iss.val + UInt32.ofNat 0 =
          UInt32.ofNat row.send.iss.val + UInt32.ofNat (1 + m) := by
        simpa using seqMatch.symm
      have := TcpProtoSpec.SendStream.pos_inj _ zeroPos (by omega) (by omega)
      omega
    have rule := sendOk.2.1.1
    change SendSequenceOk inc.agreed inc.proto tx.seg at rule
    unfold SendSequenceOk at rule
    simp only [notKeepAlive, Bool.false_eq_true, ↓reduceIte] at rule
    have firstByte : 0 < tx.seg.data.length := by rw [textEq]; exact positive
    have hit := ((rule noRst).2.1 0 firstByte).1
    simp only [show UInt32.ofNat 0 = 0 from rfl, UInt32.add_zero, dataSeq, absent, iss,
      Option.some_ne_none, false_or, nxt] at hit
    rw [TcpLayerAcceptable.inRange32_eq, decide_eq_true_eq,
      TcpLayerArrive.ofNat32, TcpLayerArrive.ofNat32] at hit
    have payload := TcpProtoSpec.SendStream.data_le sendOk
    rw [unaIss] at flight
    have addition : row.send.max.val % 4294967296 =
        (row.send.iss.val + (row.send.max.val - row.send.iss.val)) % 4294967296 := by
      congr 1
      omega
    rw [addition] at hit
    omega

/-- A plan cannot extend the stream once a FIN is sent. The buffer ends at
the FIN and a positive payload cannot come from a buffer whose FIN was ACKed. -/
theorem prepared_text_before_sent_fin {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn B E} {inc : Inc Msg}
    {built : output.Built} {len : Usize} {net : Network} {cfg : LocalConfig} {finAt : U64}
    (ready : PreparedRowReady bR bM eR eM row built len)
    (matched : RowMatchesInc lwB lwE l nm row inc)
    (events : ∀ pe ∈ withPrefix inc.proto, EventOk net cfg inc.agreed pe)
    (span : TcpLayerSegmentFin.PlanTextSpan row built.plan)
    (position : (row.send.una.val ≤ finAt.val → finAt.val = textStart row + row.send_buffer.len.val) ∧
      (finAt.val < row.send.una.val → row.send_buffer.len.val = 0))
    (bufBound : ∀ at' : U64, row.send.fin = conn.Fin.Sent at' → row.send.una.val ≤ at'.val →
      row.send_buffer.len.val < 2147483648)
    (fin : row.send.fin = conn.Fin.Sent finAt) (positive : 0 < built.plan.text.val) :
    built.plan.seq.val + built.plan.text.val < row.send.max.val := by
  obtain ⟨start, endBound, _⟩ := span positive
  have unaBound : row.send.una.val ≤ finAt.val := by
    by_contra late
    have empty := position.2 (by omega)
    have before : row.incarnation.send.una.val = row.send.una.val := rfl
    omega
  have whereFin := position.1 unaBound
  have below := finSent_lt_max matched events ready.live (prepared_text_has_iss ready positive)
    ready.una_max fin whereFin (bufBound finAt fin unaBound)
  have startBound : row.incarnation.send.una.val ≤ textStart row := by
    unfold textStart conn.Conn.send
    omega
  omega

/-- Only a row that has acknowledged its SYN can extend the stream. In the
pre-ACK closing states either the buffer is empty or a FIN already ends it. -/
theorem prepared_new_text_has_syn_ack {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {at_ : Usize} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    {built : output.Built} {len : Usize} {net : Network} {cfg : LocalConfig}
    (rows : RowsInv mem laws config key s cs l) (slot : SlotSome mem s at_ row)
    (ready : PreparedRowReady mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row built len)
    (matched : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    (flags : PlanFlagFacts row built.plan) (span : TcpLayerSegmentFin.PlanTextSpan row built.plan)
    (events : ∀ pe ∈ withPrefix inc.proto, EventOk net cfg inc.agreed pe)
    (finPosition : ∀ at', row.send.fin = conn.Fin.Sent at' →
      (row.send.una.val ≤ at'.val → at'.val = textStart row + row.send_buffer.len.val) ∧
      (at'.val < row.send.una.val → row.send_buffer.len.val = 0))
    (bufBound : ∀ at' : U64, row.send.fin = conn.Fin.Sent at' → row.send.una.val ≤ at'.val →
      row.send_buffer.len.val < 2147483648)
    (closing : row.state = .Closing → row.send.una = row.send.iss → row.send.fin ≠ .Queued)
    (positive : 0 < built.plan.text.val)
    (extendsStream : row.send.max.val < built.plan.seq.val + built.plan.text.val) :
    row.send.iss.val < row.send.una.val := by
  have four := ready.live
  by_contra late
  have before := ready.iss_una
  have same : row.send.una = row.send.iss := UScalar.eq_of_val_eq (by omega)
  rcases (rows.syn_una_iss_sync at_ row slot four).2 same with sent | received | waiting | crossed
  · rw [(flags.synSent_only sent).1] at positive
    exact Nat.lt_irrefl 0 positive
  · rw [flags.synRecv_no_text received] at positive
    exact Nat.lt_irrefl 0 positive
  · have empty := matched.syn_unacked_no_text four same waiting
    obtain ⟨start, finish, _⟩ := span positive
    rw [empty] at finish
    have z : (0#usize : Usize).val = 0 := rfl
    omega
  · cases fin : row.send.fin with
    | None => exact (matched.fin_in_closing (Or.inr (Or.inr (Or.inl crossed)))) fin
    | Queued => exact closing crossed same fin
    | Sent at' =>
      have beforeFin := prepared_text_before_sent_fin ready matched events span
        (finPosition at' fin) bufBound fin positive
      omega

/-- In a SYN-acknowledged row with no FIN sent, the log counts the ACKed text
and exactly the native flight. The flight bound disambiguates the serial difference. -/
theorem ackedPlusFlight_eq_sentNew_of_noFin {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    {net : Network} {cfg : LocalConfig}
    (hft : HasFourTuple row.state) (matched : RowMatchesInc lwB lwE l nm row inc)
    (shape : ShapeOk (entries inc.log))
    (events : ∀ pe ∈ withPrefix inc.proto, EventOk net cfg inc.agreed pe)
    (synAcked : row.send.iss.val < row.send.una.val)
    (inRange : row.send.una.val ≤ row.send.max.val)
    (flight : row.send.max.val - row.send.una.val < 4294967296)
    (noFin : row.send.fin = .None ∨ row.send.fin = .Queued) :
    ackedStreamOffset inc.agreed inc.proto + (row.send.max.val - row.send.una.val) =
      sentNew inc.agreed (entries inc.log) := by
  have noFinLog := (matched.fin_sent_iff hft).2 noFin
  obtain ⟨iss, una, nxt, acked, _, _⟩ := matched.snd_sync hft (by omega)
  rcases TcpLayerTopDataSend.seqState_ackedStreamOffset (entries inc.log) shape events with
    ⟨missing, _, _, _⟩ | ⟨s, u, _, stream, offset⟩
  · change (sndState inc.agreed inc.proto).iss = none at missing
    rw [missing] at iss
    cases iss
  · change TcpProtoSpec.SendStream.HasIss _ _ inc.proto s _ u at stream
    change u = ackedStreamOffset inc.agreed inc.proto +
      (if (sndState inc.agreed inc.proto).synAcked then 1 else 0) at offset
    have limit : u ≤ 1 + sentNew inc.agreed (entries inc.log) := by
      simpa [noFinLog] using stream.uLe
    have nxtLog : (sndState inc.agreed inc.proto).nxt =
        s + UInt32.ofNat (1 + sentNew inc.agreed (entries inc.log)) := by
      simpa [noFinLog] using stream.nxt
    have span := stream.span
    have logFlight : ((sndState inc.agreed inc.proto).nxt -
        (sndState inc.agreed inc.proto).una).toNat =
        1 + sentNew inc.agreed (entries inc.log) - u := by
      rw [nxtLog, stream.una]
      exact TcpProtoSpec.SendStream.sub_pos_le s limit (by omega)
    have rowFlight : ((sndState inc.agreed inc.proto).nxt -
        (sndState inc.agreed inc.proto).una).toNat = row.send.max.val - row.send.una.val := by
      rw [nxt, una, UInt32.toNat_sub, TcpLayerArrive.ofNat32, TcpLayerArrive.ofNat32]
      have wrap : row.send.max.val % 4294967296 =
          (row.send.una.val + (row.send.max.val - row.send.una.val)) % 4294967296 := by
        congr 1
        omega
      omega
    simp only [acked, decide_eq_true synAcked, ↓reduceIte] at offset
    omega

/-- The native data end covers the emitted text. In a retransmission with
an existing FIN, the text still has to end before the old SND.MAX. -/
theorem dataEnd_covers_text_after_emit {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {lwB : PoolProofs.Lawful bR bM}
    {row row' : conn.Conn B E} {built : output.Built} {now endSeq : U64}
    (cursor : SentCursor row built.plan row' endSeq)
    (post : SentPost lwB row row' built now endSeq)
    (beforeFin : ∀ at', row.send.fin = conn.Fin.Sent at' →
      built.plan.seq.val + built.plan.text.val < row.send.max.val) :
    built.plan.seq.val + built.plan.text.val ≤ (TcpLayerTier1.eceDataEnd row'.send).val := by
  have endVal := cursor.end_val
  by_cases fin : (((built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = true
  · have sent : row'.send.fin =
        conn.Fin.Sent (UScalar.mk (BitVec.ofNat 64 (built.plan.seq.val + built.plan.text.val))) := by
      change row'.incarnation.send.fin = _
      rw [post.fin_eq, fin]
      rfl
    rw [TcpLayerTier1.eceDataEnd_val_of_sent sent, cursor.max_val]
    simp only [fin, ↓reduceIte] at endVal
    omega
  · have noFin : (((built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = false :=
      Bool.eq_false_iff.mpr fin
    have kept : row'.send.fin = row.send.fin := by
      change row'.incarnation.send.fin = _
      rw [post.fin_eq, noFin]
      rfl
    cases old : row.send.fin with
    | None =>
      rw [TcpLayerTier1.eceDataEnd_of_fin_none (kept.trans old), cursor.max_val]
      omega
    | Queued =>
      rw [TcpLayerTier1.eceDataEnd_of_fin_queued (kept.trans old), cursor.max_val]
      omega
    | Sent at' =>
      rw [TcpLayerTier1.eceDataEnd_val_of_sent (kept.trans old), cursor.max_val]
      have bound := beforeFin at' old
      change built.plan.seq.val + built.plan.text.val < row.incarnation.send.max.val at bound
      omega

/-- A row clears CWR exactly on the same new, non-probe data send as its log. -/
theorem sent_cwr_matches_update {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {lwB : PoolProofs.Lawful bR bM}
    {row row' : conn.Conn B E} {built : output.Built} {now endSeq : U64}
    {a : Agreed} {p : List Event} {segment : Segment}
    (post : SentPost lwB row row' built now endSeq)
    (synBit : segment.header.flags.syn = built.plan.flags.val.testBit 1)
    (newCount : newOctets a p segment =
      built.plan.seq.val + built.plan.text.val - max row.send.max.val built.plan.seq.val)
    (probeZero : 0 < built.plan.text.val →
      row.send.max.val < built.plan.seq.val + built.plan.text.val →
      (isProbe a p segment = true ↔ row.send.window.val = 0))
    (maxFar : row.send.max.val < seq.FAR.val) :
    let clear := !segment.header.flags.syn && newData a p segment && !isProbe a p segment
    (row.agreed.ecn = .On → row'.ecn.cwr_owed = if clear then false else row.ecn.cwr_owed) ∧
    (row.agreed.ecn = .Off → row'.ecn.cwr_owed = row.ecn.cwr_owed) := by
  intro clear
  have noSyn : (built.plan.flags &&& arrive.SYN) = 0#u8 ↔ segment.header.flags.syn = false := by
    rw [synBit]
    have synMask : arrive.SYN.val = 2 ^ 1 := by unfold arrive.SYN; decide
    constructor
    · intro zero
      have value := congrArg UScalar.val zero
      rw [UScalar.val_and, synMask, Nat.and_two_pow] at value
      cases hb : built.plan.flags.val.testBit 1 <;> simp_all
    · intro hb
      apply UScalar.eq_of_val_eq
      rw [UScalar.val_and, synMask, Nat.and_two_pow, hb]
      rfl
  have newText : newData a p segment = true ↔ 0 < built.plan.text.val ∧
      row.send.max.val < min (built.plan.seq.val + built.plan.text.val) seq.FAR.val := by
    rw [TcpLayerTopTimersRowEmitActive.newData_iff_newOctets_pos, newCount]
    omega
  constructor
  · intro on
    change row'.incarnation.ecn.cwr_owed = _
    rw [post.ecn_cwr_eq]
    unfold sentCwrAfter
    change row.incarnation.agreed.ecn = .On at on
    by_cases owed : row.incarnation.ecn.cwr_owed = true
    · simp only [owed, on, true_and]
      have clearIff :
          (built.plan.flags &&& arrive.SYN = 0#u8 ∧ 0 < built.plan.text.val ∧
            row.incarnation.send.max.val < min (built.plan.seq.val + built.plan.text.val) seq.FAR.val ∧
            0 < row.incarnation.send.window.val) ↔ clear = true := by
        dsimp only [clear]
        simp only [Bool.and_eq_true, Bool.not_eq_true']
        constructor
        · rintro ⟨syn, positive, beyond, usable⟩
          refine ⟨⟨noSyn.mp syn, newText.mpr ⟨positive, beyond⟩⟩, ?_⟩
          apply Bool.eq_false_iff.mpr
          intro probe
          have extendsStream : row.send.max.val < built.plan.seq.val + built.plan.text.val := by
            exact Nat.lt_of_lt_of_le beyond (Nat.min_le_left _ _)
          have zero := (probeZero positive extendsStream).mp probe
          change row.incarnation.send.window.val = 0 at zero
          omega
        · rintro ⟨⟨syn, data⟩, noProbe⟩
          obtain ⟨positive, beyond⟩ := newText.mp data
          refine ⟨noSyn.mpr syn, positive, beyond, Nat.pos_of_ne_zero ?_⟩
          intro zero
          have extendsStream := Nat.lt_of_lt_of_le beyond (Nat.min_le_left _ _)
          have probe := (probeZero positive extendsStream).mpr zero
          rw [probe] at noProbe
          cases noProbe
      by_cases clears : clear = true
      · rw [ite_eq_left (clearIff.mpr clears), ite_eq_left clears]
      · rw [ite_eq_right (fun native => clears (clearIff.mp native)), ite_eq_right clears]
    · have noDebt := Bool.eq_false_iff.mpr owed
      simp only [noDebt, Bool.false_eq_true, false_and, ↓reduceIte]
      split <;> rfl
  · intro off
    change row'.incarnation.ecn.cwr_owed = _
    rw [post.ecn_cwr_eq]
    change row.incarnation.agreed.ecn = .Off at off
    simp [sentCwrAfter, off]

private theorem peerSyns_nil_of_no_peer_syn {p : List Event} (missing : peerSyn p = none) :
    peerSyns p = [] := by
  have noSyn : ∀ r ∈ rxs p, ¬ (r.seg.isSyn && r.d.action == .process) = true := by
    exact List.find?_eq_none.mp missing
  have first : (rxs p).find? (fun r => r.seg.isInitialSyn && r.d.action == .process) = none := by
    apply List.find?_eq_none.mpr
    intro r hr initial
    unfold Segment.isInitialSyn at initial
    simp only [Bool.and_eq_true] at initial
    exact noSyn r hr ((Bool.and_eq_true ..).mpr ⟨initial.1.1, initial.2⟩)
  unfold peerSyns
  dsimp only
  rw [first, List.findSome?_eq_none_iff.mpr ?_]
  · rfl
  · intro pe selected
    obtain ⟨rest, shape⟩ :=
      TcpLayerTopHandshakeSynSentAgreedEventCommon.mem_withPrefix_split selected
    have prefixMissing : peerSyn pe.1 = none :=
      TcpLayerTopHandshakeHostLog.peerSyn_none_of_append (shape ▸ missing)
    cases event : pe.2 with
    | received r =>
      have member : r ∈ rxs p := by
        apply List.mem_filterMap.mpr
        refine ⟨.received r, ?_, rfl⟩
        rw [shape, ← event]
        exact List.mem_append_right _ List.mem_cons_self
      have notCrossing := TcpLayerTopHandshakeSynSentDropSpec.crossingSynAck_false_of_peerSyn_none prefixMissing r
      by_cases ack : r.seg.isSynAck = true
      · have isSyn : r.seg.isSyn = true := by
          unfold Segment.isSynAck at ack
          exact ((Bool.and_eq_true ..).mp ack).1
        have notProcessed : ¬ (r.d.action == .process) = true :=
          fun processed => noSyn r member ((Bool.and_eq_true ..).mpr ⟨isSyn, processed⟩)
        simp [ack, notCrossing, Bool.eq_false_iff.mpr notProcessed]
      · simp [Bool.eq_false_iff.mpr ack]
    | _ => rfl

/-- A setup SYN in an active open precedes the peer SYN. A setup SYN-ACK
uses the negotiated ECN setting. -/
theorem ecn_setup_agreed_after_write {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn B E} {inc : Inc Msg}
    {built : output.Built} {len : Usize} {out out' : Slice U8} {seg : Segment}
    (matched : RowMatchesInc lwB lwE l nm row inc)
    (ready : PreparedRowReady bR bM eR eM row built len)
    (span : TcpLayerSegmentFin.PlanTextSpan row built.plan)
    (flags : PlanFlagFacts row built.plan)
    (synBit : seg.header.flags.syn = built.plan.flags.val.testBit 1)
    (write : output.Conn.write bR bM eR eM row built out = ok (true, out'))
    (encoded : Encodes (rowNet row.ends.network) seg (tcpOcts out'.val)) :
    seg.isEcnSetup = true →
      ((peerSyns inc.proto).any (·.isEcnSetup) = true ∨
        (!(peerSyns inc.proto).any (·.isNonEcnSetup) = true ∧ (peerSyn inc.proto).isSome = true)) →
      row.agreed.ecn = .On := by
  intro setup peerSetup
  have syn : seg.header.flags.syn = true := by
    unfold Segment.isEcnSetup Segment.isEcnSetupSyn Segment.isEcnSetupSynAck
      Segment.isInitialSyn Segment.isSynAck at setup
    cases hb : seg.header.flags.syn <;> simp_all
  have echo : seg.header.flags.ece = true := by
    unfold Segment.isEcnSetup Segment.isEcnSetupSyn Segment.isEcnSetupSynAck at setup
    cases hb : seg.header.flags.ece <;> simp_all
  have planned := flags.syn_flags (synBit.symm.trans syn)
  by_cases active : row.incarnation.state = .SynSent
  · have missing : peerSyn inc.proto = none :=
      TcpLayerTopHandshakeSynSentDropRow.peerSyn_none_of_synSent active matched
    rcases peerSetup with peerEcn | ⟨_, existsPeer⟩
    · rw [peerSyns_nil_of_no_peer_syn missing] at peerEcn
      cases peerEcn
    · rw [missing] at existsPeer
      cases existsPeer
  · have synAckFlags : built.plan.flags = arrive.SYN ||| arrive.ACK := by
      cases state : row.incarnation.state <;>
        first | exact (active state).elim | simpa only [state] using planned
    have noUrg : built.plan.flags.val.testBit 5 = false := by rw [synAckFlags, UScalar.val_or]; unfold arrive.SYN arrive.ACK; decide
    have noEce : built.plan.flags.val.testBit 6 = false := by rw [synAckFlags, UScalar.val_or]; unfold arrive.SYN arrive.ACK; decide
    have noCwr : built.plan.flags.val.testBit 7 = false := by rw [synAckFlags, UScalar.val_or]; unfold arrive.SYN arrive.ACK; decide
    have ackBit : built.plan.flags.val.testBit 4 = true := by rw [synAckFlags, UScalar.val_or]; unfold arrive.SYN arrive.ACK; decide
    obtain ⟨_, _, _, _, _, emittedEce, _, _⟩ :=
      TcpLayerTopTimersRowEmitActive.write_wire_facts bR bM eR eM row built len out out'
        seg ready span noUrg noEce noCwr write encoded
    rw [emittedEce, synBit.symm.trans syn, ackBit] at echo
    change row.incarnation.agreed.ecn = .On
    cases agreed : row.incarnation.agreed.ecn <;> simp_all [TcpLayerTopTimersRowEmitActive.ecnIsOn]

/-- The SYN bit of a plan's SYN/FIN flags is flag bit 1. -/
theorem planSyn_bit1 {f : U8}
    (h : (((f &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8) = true) :
    f.val.testBit 1 = true := by
  have hne0 : (f &&& arrive.SYN) ≠ 0#u8 := by
    intro h0; exact (bne_iff_ne.mp h) ((syn_fin_syn_eq _).mpr h0)
  have hv : (f &&& arrive.SYN).val ≠ 0 := fun h0 => hne0 (UScalar.eq_of_val_eq h0)
  rw [UScalar.val_and] at hv
  have hf1 : arrive.SYN.val = 2 ^ 1 := by unfold arrive.SYN; decide
  rw [hf1, Nat.and_two_pow] at hv
  cases hb : f.val.testBit 1 <;> simp [hb] at hv; rfl

/-- The FIN bit of a plan's SYN/FIN flags is flag bit 0. -/
theorem planFin_bit0 {f : U8}
    (h : (((f &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = true) :
    f.val.testBit 0 = true := by
  have hne0 : (f &&& arrive.FIN) ≠ 0#u8 := by
    intro h0; exact (bne_iff_ne.mp h) ((syn_fin_fin_eq _).mpr h0)
  have hv : (f &&& arrive.FIN).val ≠ 0 := fun h0 => hne0 (UScalar.eq_of_val_eq h0)
  rw [UScalar.val_and] at hv
  have hf1 : arrive.FIN.val = 2 ^ 0 := by unfold arrive.FIN; decide
  rw [hf1, Nat.and_two_pow] at hv
  cases hb : f.val.testBit 0 <;> simp [hb] at hv; rfl

/-- A sent segment moves the data end, counted from ISS + 1 at least, by at most the new data
octets it carries (the marker clause of `RowMatchesInc.ecn_sync` across a send, RFC 3168
section 6.1.2). Natively `Conn::sent` (src/output.rs) moves SND.MAX to cover the segment's end
(`SentCursor.max_val`) and records a FIN at its sequence number (`SentPost.fin_eq`). The plan
starts at or before SND.MAX (`hseq`, `PlanFacts.seq_le_max`); a SYN plan is at ISS with no text
(`hsyn`, `PlanFlagFacts.syn_at_iss`); once our FIN is sent a segment ends at or before SND.MAX, or
is the SYN (`hafter`). -/
theorem eceDataEnd_after_emit_le {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {lwB : PoolProofs.Lawful bR bM}
    {row row' : conn.Conn B E} {b : output.Built} {now end1 : U64} {n : Nat}
    (hcore : SentCorePreserved row row')
    (hcur : SentCursor row b.plan row' end1)
    (hpost : SentPost lwB row row' b now end1)
    (hseq : b.plan.seq.val ≤ row.send.max.val)
    (hsyn : b.plan.flags.val.testBit 1 = true →
      b.plan.seq = row.incarnation.send.iss ∧ b.plan.text = 0#u64 ∧ b.plan.flags.val.testBit 0 = false)
    (hafter : ∀ at0, row.send.fin = conn.Fin.Sent at0 →
      end1.val ≤ max row.send.max.val (row.send.iss.val + 1))
    (hn : n = b.plan.seq.val + b.plan.text.val - max row.send.max.val b.plan.seq.val) :
    max (TcpLayerTier1.eceDataEnd row'.send).val (row'.send.iss.val + 1) ≤
      max (TcpLayerTier1.eceDataEnd row.send).val (row.send.iss.val + 1) + n := by
  have hmax' : row'.send.max.val = max end1.val row.send.max.val := hcur.max_val
  have hiss' : row'.send.iss.val = row.send.iss.val := congrArg UScalar.val hcore.send_iss_eq
  -- a SYN plan is at ISS with no text
  have hsynv : (((b.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8) = true →
      b.plan.seq.val = row.send.iss.val ∧ b.plan.text.val = 0 := by
    intro h
    obtain ⟨a1, a2, -⟩ := hsyn (planSyn_bit1 h)
    exact ⟨congrArg UScalar.val a1, by rw [a2]; rfl⟩
  -- the segment's end: ISS + 1 (+ 1 with a FIN) for the SYN, else the plan's end and its FIN
  have hendS : (((b.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8) = true →
      end1.val ≤ row.send.iss.val + 1 +
        (if (((b.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = true
          then 1 else 0) := by
    intro hs
    obtain ⟨e1, e2⟩ := hsynv hs
    rw [hcur.end_val]; repeat' split
    all_goals omega
  have hendN : (((b.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8) = false →
      end1.val = b.plan.seq.val + b.plan.text.val +
        (if (((b.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = true
          then 1 else 0) := by
    intro hs
    rw [hcur.end_val, hs]
    simp
  by_cases hfb : (((b.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = true
  · have hs' : row'.send.fin =
        conn.Fin.Sent (UScalar.mk (BitVec.ofNat 64 (b.plan.seq.val + b.plan.text.val))) := by
      change row'.incarnation.send.fin = _; rw [hpost.fin_eq, hfb]; rfl
    rw [TcpLayerTier1.eceDataEnd_val_of_sent hs', hmax', hiss']
    rw [ite_eq_left hfb] at hendS hendN
    cases hf : row.send.fin with
    | Sent at0 =>
      have h0 := hafter at0 hf
      rw [TcpLayerTier1.eceDataEnd_val_of_sent hf]
      omega
    | None | Queued =>
      rw [TcpLayerTier1.eceDataEnd_of_not_sent (send := row.send) (fun x hx => by rw [hf] at hx; cases hx)]
      cases hsb : (((b.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8)
      · have h0 := hendN hsb
        omega
      · have h0 := hendS hsb
        omega
  · have hs' : row'.send.fin = row.send.fin := by
      change row'.incarnation.send.fin = _
      rw [hpost.fin_eq, ite_eq_right hfb]
    rw [ite_eq_right hfb] at hendS hendN
    cases hf : row.send.fin with
    | Sent at0 =>
      have h0 := hafter at0 hf
      rw [TcpLayerTier1.eceDataEnd_val_of_sent (hs'.trans hf), TcpLayerTier1.eceDataEnd_val_of_sent hf,
        hmax', hiss']
      omega
    | None | Queued =>
      rw [TcpLayerTier1.eceDataEnd_of_not_sent (send := row'.send) (fun x hx => by rw [hs', hf] at hx; cases hx),
        TcpLayerTier1.eceDataEnd_of_not_sent (send := row.send) (fun x hx => by rw [hf] at hx; cases hx),
        hmax', hiss']
      cases hsb : (((b.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8)
      · have h0 := hendN hsb
        omega
      · have h0 := hendS hsb
        omega

private theorem row_ecn_after_emit_of_prepared {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l l' : List (CallsEv Msg)} {at_ : Usize} {row row' : conn.Conn Bf Rn} {inc : Inc Msg}
    {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
    {out out' : Slice U8} {tx : Tx} {more : SendMore} {end1 now : U64}
    (rows : RowsInv mem laws config key s' cs l) (slot : SlotSome mem s' at_ row)
    (prep : (tcpTakes mem).LayerInst.prepare s now = ok (some hd, s'))
    (selected : s'.prepared = .Row at_)
    (ready : PreparedRowReady mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row s'.built hd.len)
    (span : TcpLayerSegmentFin.PlanTextSpan row s'.built.plan)
    (finOk : TcpLayerSegmentFin.FinOk row s'.built.plan)
    (flags : PlanFlagFacts row s'.built.plan)
    (matched : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    (write : output.Conn.write mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row s'.built out = ok (true, out'))
    (sent : output.Conn.sent mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row s'.built s'.clock = ok row')
    (core : SentCorePreserved row row')
    (cursor : SentCursor row s'.built.plan row' end1)
    (post : SentPost (bufLaw laws) row row' s'.built s'.clock end1)
    (encoded : Encodes (rowNet row.ends.network) tx.seg (tcpOcts out'.val))
    (seqEq : tx.seg.header.seq = UInt32.ofNat s'.built.plan.seq.val)
    (textEq : tx.seg.data.length = s'.built.plan.text.val)
    (synBit : tx.seg.header.flags.syn = s'.built.plan.flags.val.testBit 1)
    (finBit : tx.seg.header.flags.fin = s'.built.plan.flags.val.testBit 0)
    (noRst : tx.seg.header.flags.rst = false)
    (wireEct : tx.ect = ((hd.requested.tos.val % 4 == 2) || (hd.requested.tos.val % 4 == 1)))
    (trace : EndpointTraceUntimed (tcpLocalConfigOf config.receive_bytes) key
      (rowNet row.ends.network) 0 tcpEndpointConfig inc.agreed (entries inc.log) inc.start.isReopened)
    (sendOk : SendOk (rowNet row.ends.network) (tcpLocalConfigOf config.receive_bytes key)
      inc.agreed inc.proto tx)
    (extent : end1.val - row.incarnation.send.una.val ≤ 1073741826)
    (bufBound : ∀ at' : U64, row.send.fin = conn.Fin.Sent at' → row.send.una.val ≤ at'.val →
      row.send_buffer.len.val < 2147483648)
    (closing : row.state = .Closing → row.send.una = row.send.iss → row.send.fin ≠ .Queued)
    (finCursor : tx.seg.header.flags.fin = true →
      row.incarnation.send.iss.val < row.incarnation.send.una.val ∨
      (s'.built.plan.text.val = 0 ∧ row.send_buffer.len.val = 0 ∧
        textStart row ≤ row.incarnation.send.max.val))
    (finResent : ∀ at0, row.incarnation.send.fin = conn.Fin.Sent at0 →
      s'.built.plan.flags.val.testBit 0 = true →
      s'.built.plan.seq.val + s'.built.plan.text.val = at0.val) :
    Fld.holds (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ row) row'
      (Inc.appendOwn inc [.entry (.sent tx more)]) .ecn_sync := by
  have four : HasFourTuple row.state := ready.live
  obtain ⟨_, _, _, _, _, flight, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    finPosition, _, _, _, _, _, _⟩ := (rows.slot_wf at_ row slot).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 four
  have events := trace.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2
  have maxFar : row.send.max.val < seq.FAR.val :=
    Nat.lt_trans ready.max_lt (by unfold seq.LIMIT seq.FAR; decide)
  have newCount : newOctets inc.agreed inc.proto tx.seg =
      s'.built.plan.seq.val + s'.built.plan.text.val - max row.send.max.val s'.built.plan.seq.val := by
    apply TcpLayerTopTimersRowEmitActive.newOctets_of_sentBefore four matched noRst seqEq textEq
    · intro syn
      exact (flags.syn_at_iss (synBit.symm.trans syn)).2.1
    · exact prepared_text_starts_in_stream ready matched trace.1 events span sendOk seqEq textEq synBit noRst flight
    · intro _
      exact ready.plan_facts.seq_le_max
    · intro positive
      have enough := (span positive).2.1
      have before : row.incarnation.send.una.val ≤ textStart row := by
        unfold textStart conn.Conn.send
        omega
      omega
    · intro _
      have ends := cursor.end_val
      change s'.built.plan.seq.val + s'.built.plan.text.val ≤ row.incarnation.send.una.val + 2147483648
      omega
    · omega
  have beforeFin (at' : U64) (fin : row.send.fin = .Sent at')
      (positive : 0 < s'.built.plan.text.val) :
      s'.built.plan.seq.val + s'.built.plan.text.val < row.send.max.val :=
    prepared_text_before_sent_fin ready matched events span (finPosition at' fin) bufBound fin positive
  have probeZero (positive : 0 < s'.built.plan.text.val)
      (extendsStream : row.send.max.val < s'.built.plan.seq.val + s'.built.plan.text.val) :
      (isProbe inc.agreed inc.proto tx.seg = true ↔ row.send.window.val = 0) := by
    have nonempty : tx.seg.data ≠ [] := by
      intro empty
      rw [empty, List.length_nil] at textEq
      omega
    exact TcpLayerTopTimersRowEmitActive.isProbe_iff_zero_window_of_synAcked four matched
      (prepared_text_has_iss ready positive)
      (prepared_new_text_has_syn_ack rows slot ready matched flags span events finPosition bufBound
        closing positive extendsStream)
      (ready.occupied_not_time_wait (Or.inl positive)) tx.seg nonempty
  have acknowledged (_ : row.send.una.val < row.ecn.reduced_until.val)
      (newText : 0 < newOctets inc.agreed inc.proto tx.seg) :
      ackedStreamOffset inc.agreed inc.proto + (row.ecn.reduced_until.val - row.send.una.val) ≤
        sentNew inc.agreed (entries inc.log) := by
    rw [newCount] at newText
    have positive : 0 < s'.built.plan.text.val := by omega
    have extendsStream : row.send.max.val < s'.built.plan.seq.val + s'.built.plan.text.val := by omega
    have noFin : row.send.fin = .None ∨ row.send.fin = .Queued := by
      cases fin : row.send.fin with
      | None => exact Or.inl rfl
      | Queued => exact Or.inr rfl
      | Sent at' => exact False.elim (Nat.not_lt_of_ge (Nat.le_of_lt extendsStream) (beforeFin at' fin positive))
    have synAcked := prepared_new_text_has_syn_ack rows slot ready matched flags span events finPosition bufBound
      closing positive extendsStream
    have allText := ackedPlusFlight_eq_sentNew_of_noFin four matched trace.1 events synAcked
      ready.una_max (by omega) noFin
    obtain ⟨_, _, _, _, _, _, _, _, _, marker, _⟩ := matched.ecn_sync four
    rw [TcpLayerTier1.ecnReductionCeiling_eq_max (synAcked.trans_le ready.una_max)] at marker
    omega
  have newTextSynSent (newText : 0 < newOctets inc.agreed inc.proto tx.seg) :
      row.send.iss.val < row.send.max.val := by
    rw [newCount] at newText
    exact (prepared_new_text_has_syn_ack rows slot ready matched flags span events finPosition bufBound
      closing (by omega) (by omega)).trans_le ready.una_max
  have covered : newOctets inc.agreed inc.proto tx.seg = 0 ∨
      s'.built.plan.seq.val + s'.built.plan.text.val ≤ (TcpLayerTier1.eceDataEnd row'.send).val := by
    rcases Nat.eq_zero_or_pos (newOctets inc.agreed inc.proto tx.seg) with noText | newText
    · exact Or.inl noText
    · rw [newCount] at newText
      exact Or.inr (dataEnd_covers_text_after_emit cursor post (fun at' fin => beforeFin at' fin (by omega)))
  have monotone := eceDataEnd_mono_after_emit cursor post flags finOk ready.iss_next
    (rows.send_max_le_buf at_ row slot four) (fun bit => finCursor (finBit.trans bit))
  obtain ⟨tos, tosRun, tosEq⟩ := prepare_row_tx_tos now hd at_ row rows prep selected slot
  have actualEct : tx.ect = ((tos.val % 4 == 2) || (tos.val % 4 == 1)) := by
    rw [wireEct, tosEq]
  -- once our FIN is sent a segment ends at or before SND.MAX, or is the SYN
  have afterFin : ∀ at0, row.send.fin = conn.Fin.Sent at0 →
      end1.val ≤ max row.send.max.val (row.send.iss.val + 1) := by
    intro at0 fin
    have endVal := cursor.end_val
    by_cases finB : (((s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = true
    · -- the FIN again, at its own position (`fin_resent_at`), past SND.UNA and below SND.MAX
      have bit0 := planFin_bit0 finB
      obtain ⟨_, bit1, unaSeq, _, _⟩ := finOk bit0
      have atEq := finResent at0 fin bit0
      have noSyn : (((s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8) = false := by
        cases h : (((s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8)
        · rfl
        · rw [planSyn_bit1 h] at bit1; cases bit1
      have unaAt : row.send.una.val ≤ at0.val := by
        change row.incarnation.send.una.val ≤ at0.val; omega
      have issMax : row.send.iss.val < row.send.max.val := by
        rcases finCursor (finBit.trans bit0) with h | ⟨_, _, h⟩
        · have := ready.una_max
          change row.incarnation.send.iss.val < row.incarnation.send.una.val at h
          change row.incarnation.send.una.val ≤ row.incarnation.send.max.val at this
          change row.incarnation.send.iss.val < row.incarnation.send.max.val
          omega
        · unfold textStart at h
          change max row.incarnation.send.una.val (row.incarnation.send.iss.val + 1) ≤
            row.incarnation.send.max.val at h
          change row.incarnation.send.iss.val < row.incarnation.send.max.val
          omega
      have atMax := TcpLayerTopTimersRowEmitResidual.finSent_lt_max matched events four issMax
        ready.una_max fin ((finPosition at0 fin).1 unaAt) (bufBound at0 fin unaAt)
      rw [endVal, noSyn, ite_eq_left finB]
      simp only [Bool.false_eq_true, ↓reduceIte]
      omega
    · rw [endVal, ite_eq_right finB]
      by_cases synB : (((s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8) = true
      · obtain ⟨e1, e2, -⟩ := flags.syn_at_iss (planSyn_bit1 synB)
        have v1 := congrArg UScalar.val e1
        have v2 : s'.built.plan.text.val = 0 := by rw [e2]; rfl
        rw [ite_eq_left synB]
        change s'.built.plan.seq.val + s'.built.plan.text.val + 1 + 0 ≤
          max row.incarnation.send.max.val (row.incarnation.send.iss.val + 1)
        omega
      · rw [ite_eq_right synB]
        have seqLe := ready.plan_facts.seq_le_max
        rcases Nat.eq_zero_or_pos s'.built.plan.text.val with noText | positive
        · change s'.built.plan.seq.val + s'.built.plan.text.val + 0 + 0 ≤
            max row.incarnation.send.max.val (row.incarnation.send.iss.val + 1)
          omega
        · have hb := beforeFin at0 fin positive
          change s'.built.plan.seq.val + s'.built.plan.text.val < row.incarnation.send.max.val at hb
          change s'.built.plan.seq.val + s'.built.plan.text.val + 0 + 0 ≤
            max row.incarnation.send.max.val (row.incarnation.send.iss.val + 1)
          omega
  have dataEndLe := eceDataEnd_after_emit_le core cursor post ready.plan_facts.seq_le_max
    flags.syn_at_iss afterFin newCount
  obtain ⟨_, _, _, _, timer⟩ := sent_retransmit_timer _ _ _ _ s'.clock row row' s'.built ready.rto_ge sent
  exact TcpLayerTopTimersRowEmitActive.ecn_sync_after_emit four matched core cursor
    (fun ect => prepare_row_tx_ect now hd at_ row rows prep selected slot (wireEct ▸ ect))
    (TcpLayerTopTimersRowEmitActive.ect_clears_cwr _ _ _ _ tosRun actualEct synBit newCount probeZero)
    acknowledged (ecn_setup_agreed_after_write matched ready span flags synBit write encoded)
    (sent_cwr_matches_update post synBit newCount probeZero maxFar)
    post.ecn_ece_eq post.ecn_hold_kept post.ecn_reduced_eq (fun _ => timer)
    newCount newTextSynSent monotone covered dataEndLe

/-- Irreducible residual `RowMatchesInc` fields for a single `Layer.emit` step (every other
field of the 62-field `RowMatchesInc` structure is discharged unconditionally inside
`rowMatchesInc_after_emit_of_minimal` via `TcpLayerTopFrame.rowMatchesInc_frame`). -/
structure EmitTouchedResidual {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful bR bM) (lwE : PoolProofs.Lawful eR eM)
    (l' : List (CallsEv Msg)) (nm : Nat) (row' : conn.Conn Bf Rn) (inc2 : Inc Msg) : Prop where
  our_syns_ws : Fld.holds lwB lwE l' nm row' inc2 .our_syns_ws
  cong_sync : Fld.holds lwB lwE l' nm row' inc2 .cong_sync
  ts_sync : Fld.holds lwB lwE l' nm row' inc2 .ts_sync
  alive_sync : Fld.holds lwB lwE l' nm row' inc2 .alive_sync
  retrans_sync : Fld.holds lwB lwE l' nm row' inc2 .retrans_sync
  retrans_timer_ge_lastSend : Fld.holds lwB lwE l' nm row' inc2 .retrans_timer_ge_lastSend
  karn_sync : Fld.holds lwB lwE l' nm row' inc2 .karn_sync

/-- `agreed_sack_sync` after `Layer.emit`: the send keeps the agreement and the state class
(SYN-RECEIVED, ESTABLISHED and CLOSE-WAIT may move on to FIN-WAIT-1 or LAST-ACK), adds no
peer SYN (`peerSyn_snoc_sent`), and a SYN it adds carries SACK-permitted when SACK is on
(`hsyn_sack`, from `write_wire_facts`). -/
theorem agreed_sack_after_emit {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l l' : List (CallsEv Msg)} {nm : Nat} {row row' : conn.Conn Bf Rn}
    {inc : Inc Msg} {tx : Tx} {more : SendMore}
    (hrm0 : RowMatchesInc lwB lwE l nm row inc)
    (hcore : SentCorePreserved row row')
    (hsyn_sack : tx.seg.isSyn = true → row.agreed.sack = conn.Sack.On →
      tx.seg.hasSackPermitted = true) :
    Fld.holds lwB lwE l' nm row' (Inc.appendOwn inc [.entry (.sent tx more)]) .agreed_sack_sync := by
  dsimp only [Fld.holds]
  intro hft' hss' htw'
  have hft1 : HasFourTuple row'.incarnation.state := hft'
  have hss1 : row'.incarnation.state ≠ .SynSent := hss'
  have htw1 : row'.incarnation.state ≠ .TimeWait := htw'
  have hold : HasFourTuple row.incarnation.state ∧ row.incarnation.state ≠ .SynSent ∧
      row.incarnation.state ≠ .TimeWait := by
    rcases hcore.state_step with e | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩
    · rw [← e]; exact ⟨hft1, hss1, htw1⟩
    all_goals
      rw [e]
      refine And.intro (by trivial) (And.intro ?_ ?_) <;> intro h <;> cases h
  obtain ⟨hiff, himp⟩ := hrm0.agreed_sack_sync hold.1 hold.2.1 hold.2.2
  have hag : row'.agreed.sack = row.agreed.sack := by
    show row'.incarnation.agreed.sack = row.incarnation.agreed.sack
    rw [hcore.agreed_eq]
  have hproto2 : (Inc.appendOwn inc [.entry (.sent tx more)]).proto = inc.proto ++ [.sent tx] := by
    rw [appendOwn_proto]; rfl
  rw [hproto2, TcpLayerTopTimersSendRfc.peerSyn_snoc_sent,
    TcpLayerTopTimersSendRfc.ourSyns_snoc_sent, hag]
  refine ⟨hiff, fun hon hne => ?_⟩
  rw [List.any_append]
  by_cases h0 : ourSyns inc.proto = []
  · rw [h0] at hne ⊢
    cases hs : tx.seg.isSyn
    · simp [hs] at hne
    · simp [hs, hsyn_sack hs hon]
  · simp [himp hon h0]

/-- Bit 4 of a flag byte is the `ACK` mask: a set bit 4 makes `flags &&& ACK` nonzero. -/
private theorem and_ack_ne_zero_of_bit4 {f : U8} (h : f.val.testBit 4 = true) :
    (f &&& arrive.ACK) ≠ 0#u8 := by
  have hm : arrive.ACK.val = 2 ^ 4 := by simp [arrive.ACK]
  have hval : (f &&& arrive.ACK).val = if f.val.testBit 4 then 2 ^ 4 else 0 := by
    rw [UScalar.val_and, hm, Nat.and_two_pow]
    cases f.val.testBit 4 <;> simp
  rw [h] at hval
  simp only [↓reduceIte] at hval
  intro heq
  have hv := congrArg UScalar.val heq
  rw [hval] at hv
  change 2 ^ 4 = 0 at hv
  omega

/-- `RowMatchesInc.rcv_sync`'s window bound for a segment without SYN (RFC 7323 section 2.3:
the window field is scaled by Rcv.Wind.Shift once scaling is in force): the written window is
`b.window` (`write_ports_rst_and_data`), the sent edge is at least RCV.NXT plus `b.window`
scaled by the row's receive shift (`SentPost.ack_set`), and Rcv.Wind.Shift in force is that
shift or 0 (`agreed_sync`; in SYN-SENT the peer's SYN is not processed, so 0). -/
theorem emit_win_le_nonSyn {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row row' : conn.Conn Bf Rn} {inc : Inc Msg}
    {b : output.Built} {len : Usize} {now end1 : U64} {out out' : Slice U8}
    {seg : TcpProtoSpec.Segment}
    (ready : PreparedRowReady bR bM eR eM row b len)
    (hspan : TcpLayerSegmentFin.PlanTextSpan row b.plan)
    (hwr : output.Conn.write bR bM eR eM row b out = ok (true, out'))
    (hencs : TcpProtoSpec.Encodes (rowNet row.ends.network) seg (tcpOcts out'.val))
    (hpost : SentPost lwB row row' b now end1)
    (hrm0 : RowMatchesInc lwB lwE l nm row inc)
    (hsyn : seg.header.flags.syn = b.plan.flags.val.testBit 1)
    (hnosyn : seg.isSyn = false) (hack : seg.header.flags.ack = true) :
    seg.header.window.toNat * 2 ^ rcvShiftNow inc.agreed inc.proto ≤
      row'.incarnation.recv.edge.val - row.incarnation.recv.next.val := by
  have hbuf : ∃ st, bR.as_ref row.send_buffer.storage = ok st :=
    ⟨_, lwB.as_ref row.send_buffer.storage⟩
  obtain ⟨-, -, -, hack_bit, hwin, -⟩ :=
    write_ports_rst_and_data bR bM eR eM row b len out out' seg ready hspan hbuf hwr hencs
  have hbit1 : b.plan.flags.val.testBit 1 = false := by
    rw [← hsyn]; exact hnosyn
  have hbit4 : b.plan.flags.val.testBit 4 = true := by
    rw [← hack_bit]; exact hack
  have hsyn0 : ((b.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) = 0#u8 := by
    apply (syn_fin_syn_eq _).mpr
    apply UScalar.eq_of_val_eq; rw [UScalar.val_and]
    have hs2 : arrive.SYN.val = 2 ^ 1 := by unfold arrive.SYN; decide
    rw [hs2, Nat.and_two_pow, hbit1]; rfl
  have hedge := (hpost.ack_set (and_ack_ne_zero_of_bit4 hbit4)).2.2.2.2.2.2.2.2.2 hsyn0
  have hshift : rcvShiftNow inc.agreed inc.proto ≤ row.incarnation.agreed.receive_shift.val := by
    unfold rcvShiftNow
    split
    · rename_i hcond
      by_cases hss : row.incarnation.state = .SynSent
      · exfalso
        have hps := TcpLayerTopHandshakeSynSentDropRow.peerSyn_none_of_synSent hss hrm0
        simp [handshakeSeen, hps] at hcond
      · exact le_of_eq (hrm0.agreed_sync ready.live hss).2.1
    · exact Nat.zero_le _
  have hwv : seg.header.window.toNat = b.window.val := by
    rw [hwin, TcpSegmentRfc.u16_toNat]
  rw [hwv, hedge]
  have hpow : 2 ^ rcvShiftNow inc.agreed inc.proto ≤ 2 ^ row.incarnation.agreed.receive_shift.val :=
    Nat.pow_le_pow_right (by norm_num) hshift
  have hmul := Nat.mul_le_mul_left b.window.val hpow
  have hB := le_max_right row.incarnation.recv.edge.val
    (row.incarnation.recv.next.val + b.window.val * 2 ^ row.incarnation.agreed.receive_shift.val)
  omega

/-- A row emit makes no new crossing (RFC 7323 section 3.2: crossing SYNs need our initial
<SYN> and the peer's, processed): outside SYN-SENT every plan carries ACK
(`PlanFlagFacts.ack_unless_synSent`), so the segment is no initial <SYN>; in SYN-SENT the peer's
SYN is not processed (`peerSyn_none_of_synSent`), and a sent segment adds none. -/
theorem emit_crossingSyns_of_snoc {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    {pl : output.Plan} {tx : Tx}
    (hrm0 : RowMatchesInc lwB lwE l nm row inc)
    (hff : PlanFlagFacts row pl)
    (hack_iff : tx.seg.header.flags.ack = true ↔ (pl.flags &&& arrive.ACK) ≠ 0#u8) :
    crossingSyns (inc.proto ++ [.sent tx]) = true → crossingSyns inc.proto = true := by
  intro h
  by_cases hss : row.incarnation.state = .SynSent
  · exfalso
    have hsome := peerSyn_isSome_of_crossingSyns h
    have hnone := TcpLayerTopHandshakeSynSentDropRow.peerSyn_none_of_synSent hss hrm0
    have heq : peerSyn (inc.proto ++ [.sent tx]) = peerSyn inc.proto := by
      unfold peerSyn; rw [TcpLayerTopTimersSendRfc.rxs_snoc_sent]
    rw [heq, hnone] at hsome
    simp at hsome
  · have hack : tx.seg.header.flags.ack = true :=
      hack_iff.mpr (and_ack_ne_zero_of_bit4 (hff.ack_unless_synSent hss))
    have hinit : tx.seg.isInitialSyn = false := by
      show (tx.seg.header.flags.syn && !tx.seg.header.flags.ack) = false
      rw [hack]; simp
    have hx : (if tx.seg.isSyn then [tx.seg] else []).any (·.isInitialSyn) = false := by
      split <;> simp [hinit]
    unfold crossingSyns at h ⊢
    rw [TcpLayerTopTimersSendRfc.rxs_snoc_sent, TcpLayerTopTimersSendRfc.ourSyns_snoc_sent,
      List.any_append] at h
    simp only [hx, Bool.or_false] at h
    exact h

/-- `state_sync` after `Layer.emit` (`state_sync_after_emit`), its premises from the prepared
plan: the FIN bit moves the state as `SentPost.state_eq` says; a FIN-bearing plan has no SYN,
starts at or past SND.UNA and ends within `hend_span` of it (`FinOk`, `SentCursor`), was
called for (`FinOk`), is not planned in SYN-SENT (`synSent_only`), TIME-WAIT
(`occupied_not_time_wait`) or FIN-WAIT-2 (our FIN is acknowledged there, `hfw2`, and a FIN
goes again only at its own position or past SND.NXT, `fin_sent_at_ge`); the peer's FIN is not
taken in SYN-RECEIVED (`synRecv_recv_fin_false`), ESTABLISHED (`est_recv_fin`) or FIN-WAIT-1,
and is in CLOSE-WAIT (`RecvFinState`). -/
theorem emit_touched_state_sync {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l l' : List (CallsEv Msg)}
    {at_ : Usize} {row row' : conn.Conn Bf Rn} {inc : Inc Msg}
    {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
    {tx : Tx} {more : SendMore} {end1 : U64}
    (hRows : RowsInv mem laws config key s' cs l)
    (hslot : SlotSome mem s' at_ row)
    (ready : PreparedRowReady mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row s'.built hd.len)
    (hfinOk : TcpLayerSegmentFin.FinOk row s'.built.plan)
    (hcur : SentCursor row s'.built.plan row' end1)
    (hpost : SentPost (bufLaw laws) row row' s'.built s'.clock end1)
    (hff : PlanFlagFacts row s'.built.plan)
    (hrm0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    (hloc : tx.loc = emitSendLocal inc.agreed inc.proto row s'.built.plan.seq tx.seg)
    (hno_rst : tx.seg.header.flags.rst = false)
    (hseq : tx.seg.header.seq = UInt32.ofNat s'.built.plan.seq.val)
    (hdlen : tx.seg.data.length = s'.built.plan.text.val)
    (hsyn_bit : tx.seg.header.flags.syn = s'.built.plan.flags.val.testBit 1)
    (hfin_bit : tx.seg.header.flags.fin = s'.built.plan.flags.val.testBit 0)
    (hbit0_iff : s'.built.plan.flags.val.testBit 0 =
      (((s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8))
    (hend_span : end1.val - row.incarnation.send.una.val ≤ 1073741826)
    (htr0 : EndpointTraceUntimed (tcpLocalConfigOf config.receive_bytes) key
      (rowNet row.ends.network) 0 tcpEndpointConfig inc.agreed (entries inc.log) inc.start.isReopened)
    (f_iss_una : row.incarnation.send.iss.val ≤ row.incarnation.send.una.val)
    (f_una_nxt : row.incarnation.send.una.val ≤ row.incarnation.send.next.val)
    (f_nxt_max : row.incarnation.send.next.val ≤ row.incarnation.send.max.val)
    (hfin_cur2 : tx.seg.header.flags.fin = true →
      row.incarnation.send.iss.val < row.incarnation.send.una.val ∨
      (s'.built.plan.text.val = 0 ∧ row.send_buffer.len.val = 0 ∧
        textStart row ≤ s'.built.plan.seq.val ∧
        s'.built.plan.seq.val ≤ row.incarnation.send.max.val))
    (hfw2 : row.state = .FinWait2 → ∃ at' : U64, row.send.fin = .Sent at' ∧ at'.val < row.send.una.val)
    (hrfs : TcpLayerTopRowReads.RecvFinState row) :
    Fld.holds (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ row) row'
      (Inc.appendOwn inc [.entry (.sent tx more)]) .state_sync := by
  dsimp only [Fld.holds]
  have hft : HasFourTuple row.state := ready.live
  have hts_def : textStart row = max row.incarnation.send.una.val (row.incarnation.send.iss.val + 1) := rfl
  have hfin_iss : tx.seg.header.flags.fin = true → row.send.iss.val < row.send.max.val := by
    intro hf
    change row.incarnation.send.iss.val < row.incarnation.send.max.val
    rcases hfin_cur2 hf with h | ⟨_, _, h, h'⟩ <;> omega
  have hEvs := htr0.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2
  have hsr_rfin : row.state = .SynReceived → row.recv.fin = false := fun h =>
    TcpLayerTopRowPeerFinSynAcked.synRecv_recv_fin_false (bufLaw laws) (runsLaw laws) hEvs hrm0 h
      (by rw [hrm0.phase_eq]; simp [rowPhase, h])
  refine TcpLayerTopTimersRowEmitActive.state_sync_after_emit (pl := s'.built.plan) hft hrm0 hno_rst
    (emitSendLocal_receiveState_snoc inc.agreed inc.proto row s'.built.plan.seq tx hloc)
    hseq hdlen ?_ ?_ hfin_iss ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [hpost.state_eq, hfin_bit, hbit0_iff]
    first
      | done
      | (cases row.incarnation.state <;> rfl)
  · intro hf
    rw [hfin_bit] at hf
    rw [hsyn_bit]
    exact (hfinOk hf).2.1
  · intro hf
    rw [hfin_bit] at hf
    exact (hfinOk hf).2.2.1
  · intro hf
    rw [hfin_bit] at hf
    have h1 := (hfinOk hf).2.2.1
    have hev := hcur.end_val
    show s'.built.plan.seq.val + s'.built.plan.text.val - row.incarnation.send.una.val < 2147483648
    split_ifs at hev <;> omega
  · intro _ hof
    obtain ⟨f, hf⟩ := Option.isSome_iff_exists.mp hof
    exact TcpProtoSpec.SendStream.iss_isSome_of_ourFinSeq hEvs hf
  · intro hf
    rw [hfin_bit] at hf
    refine ⟨fun htw => ?_, fun hfw => ?_⟩
    · have hne : (s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8 := by
        intro h0
        have hv : ((0#u8 : U8) &&& arrive.FIN) = 0#u8 := by
          apply UScalar.eq_of_val_eq; rw [UScalar.val_and]; simp
        rw [hbit0_iff, h0, hv] at hf
        simp at hf
      exact ready.occupied_not_time_wait (Or.inr hne) htw
    · obtain ⟨at0, hsent0, hlt0⟩ := hfw2 hfw
      have h1 := (hfinOk hf).2.2.1
      change at0.val < row.incarnation.send.una.val at hlt0
      rcases hff.fin_sent_at_ge hf at0 hsent0 with h | h <;> omega
  · intro hfin hss
    rw [hfin_bit, (hff.synSent_only hss).2.1] at hfin
    cases hfin
  · intro hf
    rw [hfin_bit] at hf
    exact (hfinOk hf).1
  · intro _
    refine ⟨fun h => ?_, hrfs.1⟩
    rcases h with h | h | h
    · exact hsr_rfin h
    · exact hRows.est_recv_fin at_ row hslot h
    · exact hrfs.2 h

/-- `sent_before` and `written_eq` after `Layer.emit` (`sent_before_after_emit`,
`written_eq_after_emit`), their premises from the prepared plan: a FIN-bearing segment ends at
or past the queue end (`FinOk`; at SND.UNA = ISS nothing is queued and the FIN is past ISS,
`hfin_cur2`); text is planned only once our SYN is acknowledged (`htext_acked`), inside the
buffer (`PlanTextSpan`) and within `hend_span` of SND.UNA; a SYN carries no text and goes at
ISS (`PlanFlagFacts.syn_at_iss`). -/
theorem emit_touched_stream {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l l' : List (CallsEv Msg)} {nm : Nat} {row row' : conn.Conn Bf Rn}
    {inc : Inc Msg} {built : output.Built} {len : Usize} {tx : Tx} {more : SendMore} {end1 : U64}
    (ready : PreparedRowReady bR bM eR eM row built len)
    (hfinOk : TcpLayerSegmentFin.FinOk row built.plan)
    (hspan : TcpLayerSegmentFin.PlanTextSpan row built.plan)
    (hcore : SentCorePreserved row row')
    (hcur : SentCursor row built.plan row' end1)
    (hff : PlanFlagFacts row built.plan)
    (hft : HasFourTuple row.state)
    (hrm0 : RowMatchesInc lwB lwE l nm row inc)
    (hno_rst : tx.seg.header.flags.rst = false)
    (hseq : tx.seg.header.seq = UInt32.ofNat built.plan.seq.val)
    (hdlen : tx.seg.data.length = built.plan.text.val)
    (hsyn_bit : tx.seg.header.flags.syn = built.plan.flags.val.testBit 1)
    (hfin_bit : tx.seg.header.flags.fin = built.plan.flags.val.testBit 0)
    (hbit0_iff : built.plan.flags.val.testBit 0 =
      (((built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8))
    (hbit1_iff : built.plan.flags.val.testBit 1 =
      (((built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8))
    (hend_span : end1.val - row.incarnation.send.una.val ≤ 1073741826)
    (f_iss_una : row.incarnation.send.iss.val ≤ row.incarnation.send.una.val)
    (f_max_span : row.incarnation.send.max.val - row.incarnation.send.una.val ≤ 1073741826)
    (htext_acked : 0 < built.plan.text.val →
      row.incarnation.send.iss.val < row.incarnation.send.una.val)
    (hfin_cur2 : tx.seg.header.flags.fin = true →
      row.incarnation.send.iss.val < row.incarnation.send.una.val ∨
      (built.plan.text.val = 0 ∧ row.send_buffer.len.val = 0 ∧
        textStart row ≤ built.plan.seq.val ∧
        built.plan.seq.val ≤ row.incarnation.send.max.val)) :
    Fld.holds lwB lwE l' nm row' (Inc.appendOwn inc [.entry (.sent tx more)]) .sent_before ∧
    Fld.holds lwB lwE l' nm row' (Inc.appendOwn inc [.entry (.sent tx more)]) .written_eq := by
  have hseq_max : built.plan.seq.val ≤ row.incarnation.send.max.val := ready.plan_facts.seq_le_max
  have hts_def : textStart row = max row.incarnation.send.una.val (row.incarnation.send.iss.val + 1) := rfl
  have hsyn_no_text : tx.seg.header.flags.syn = true → built.plan.text = 0#u64 := fun h =>
    (hff.syn_at_iss (hsyn_bit.symm.trans h)).2.1
  have hnsyn_mask : tx.seg.header.flags.syn = false →
      (((built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8) = false := by
    intro h; rw [← hbit1_iff, ← hsyn_bit]; exact h
  have hsyn_seq : (((built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8) = true →
      built.plan.seq = row.send.iss := fun h =>
    (hff.syn_at_iss (hbit1_iff.trans h)).1
  have hfin_end : (((built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = true →
      textStart row + row.send_buffer.len.val ≤ built.plan.seq.val + built.plan.text.val := by
    intro h
    have hb : built.plan.flags.val.testBit 0 = true := hbit0_iff.trans h
    have h1 := (hfinOk hb).2.2.2.1
    rcases hfin_cur2 (hfin_bit.trans hb) with h2 | ⟨_, h3, h4, _⟩ <;> omega
  have hfin_all_sent : (((built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = true →
      built.plan.text.val = 0 → textStart row + row.send_buffer.len.val ≤ row.send.max.val := by
    intro h ht0
    have hb : built.plan.flags.val.testBit 0 = true := hbit0_iff.trans h
    have h1 := (hfinOk hb).2.2.2.1
    change textStart row + row.send_buffer.len.val ≤ row.incarnation.send.max.val
    rcases hfin_cur2 (hfin_bit.trans hb) with h2 | ⟨_, h3, h4, _⟩ <;> omega
  have htext_ge_ts : 0 < built.plan.text.val → textStart row ≤ built.plan.seq.val := by
    intro hpos
    have h1 := (hspan hpos).1
    have h2 := htext_acked hpos
    omega
  have htext_in_buf : 0 < built.plan.text.val →
      built.plan.seq.val + built.plan.text.val ≤ textStart row + row.send_buffer.len.val := by
    intro hpos
    have h1 := (hspan hpos).2.1
    have h2 := htext_acked hpos
    omega
  have hend_ge : built.plan.seq.val + built.plan.text.val ≤ end1.val := by
    have hev := hcur.end_val
    split_ifs at hev <;> omega
  have hmax'_span : row'.send.max.val - row.send.una.val < 2147483648 := by
    change row'.incarnation.send.max.val - row.incarnation.send.una.val < 2147483648
    rw [hcur.max_val]
    omega
  refine ⟨?_, ?_⟩
  · dsimp only [Fld.holds]
    exact TcpLayerTopTimersRowEmitActive.sent_before_after_emit hft hrm0 hcore hcur hno_rst hseq hdlen
      hsyn_no_text hnsyn_mask hsyn_seq hfin_end hfin_all_sent htext_ge_ts (fun _ => hseq_max)
      (fun _ _ _ => hseq_max) hmax'_span (le_max_left _ _)
  · dsimp only [Fld.holds]
    exact TcpLayerTopTimersRowEmitActive.written_eq_after_emit hft hrm0 hcore hcur hno_rst hseq hdlen
      hsyn_no_text hnsyn_mask hsyn_seq hfin_end htext_ge_ts (fun _ => hseq_max) htext_in_buf
      (fun _ => by change _ ≤ row.incarnation.send.una.val + 2147483648; omega)
      (fun _ _ _ => hseq_max) hfin_all_sent
      (by change row.incarnation.send.max.val - row.incarnation.send.una.val < 2147483648; omega)

/-- **Full `RowMatchesInc` frame producer across `Layer.emit`** via
`TcpLayerTopFrame.rowMatchesInc_frame` (ZERO 61-field constructors): discharges 45 of the 62
fields unconditionally (including `rcv_sync`, `rto_sync`, `last_send_rto`, `agreed_sync`,
`fin_called_iff`, `fin_in_closing`, `fin_sent_iff`, `send_buf_bytes`, `syn_unacked_no_text`,
`syn_ack_peer_sync`, `ecn_setup_syn_ack`, `urgent_sync`, `rx_*`, `recv_*`, `kept_fin_backed`,
`ack_timer_unacked`, `syn_probe_unanswered`, `tw_una_max`, `tw_retransmit_clear`,
`unsent_syn_no_syns`, `sent_le_now`, `no_owed_rst`, `syn_recv_*`, `live_sync`, `settings_*`,
`path_room`, `in_names`, `not_ended`, `not_awaiting_rst`, `not_pending_abort`,
`no_abort_call`, `no_pending_obl`). -/
theorem rowMatchesInc_after_emit_of_minimal {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {at_ : Usize} {row row' : conn.Conn Bf Rn} {inc : Inc Msg}
    {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
    {tx : Tx} {more : SendMore} {end1 : U64}
    (hRows : RowsInv mem laws config key s' cs l)
    (hslot : SlotSome mem s' at_ row)
    (ready : PreparedRowReady mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row s'.built hd.len)
    (hfinOk : TcpLayerSegmentFin.FinOk row s'.built.plan)
    (hnow : row.now = s'.clock)
    (_hsent : output.Conn.sent mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row s'.built s'.clock = ok row')
    (hcore : SentCorePreserved row row')
    (hcur : SentCursor row s'.built.plan row' end1)
    (hpost : SentPost (bufLaw laws) row row' s'.built s'.clock end1)
    (hff : PlanFlagFacts row s'.built.plan)
    (hrm0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    (hloc : tx.loc = emitSendLocal inc.agreed inc.proto row s'.built.plan.seq tx.seg)
    (hxt : tx.t = s'.clock.val)
    (hno_rst : tx.seg.header.flags.rst = false)
    (hseq : tx.seg.header.seq = UInt32.ofNat s'.built.plan.seq.val)
    (hdlen : tx.seg.data.length = s'.built.plan.text.val)
    (hsyn_bit : tx.seg.header.flags.syn = s'.built.plan.flags.val.testBit 1)
    (hfin_bit : tx.seg.header.flags.fin = s'.built.plan.flags.val.testBit 0)
    (hack_iff : tx.seg.header.flags.ack = true ↔ (s'.built.plan.flags &&& arrive.ACK) ≠ 0#u8)
    (hack_val : tx.seg.header.flags.ack = true → tx.seg.header.ack = UInt32.ofNat row.incarnation.recv.next.val)
    (hwin_le : tx.seg.header.flags.ack = true →
      (if tx.seg.isSyn then tx.seg.header.window.toNat
       else tx.seg.header.window.toNat * 2 ^ rcvShiftNow inc.agreed inc.proto) ≤
        row'.incarnation.recv.edge.val - row.incarnation.recv.next.val)
    (hseq_ge : row.incarnation.send.una.val ≤ s'.built.plan.seq.val ∨
      s'.built.plan.seq.val + 1 = row.incarnation.send.una.val)
    (hend_span : end1.val - row.incarnation.send.una.val ≤ 1073741826)
    (hsr_fin_buf : row.state = .SynReceived → row.send.una = row.send.iss →
      s'.built.plan.flags.val.testBit 0 = true → row.send_buffer.len = 0#usize)
    (hfin_resent_at : ∀ at0, row.incarnation.send.fin = conn.Fin.Sent at0 →
      s'.built.plan.flags.val.testBit 0 = true →
      s'.built.plan.seq.val + s'.built.plan.text.val = at0.val)
    (hearly_fin : row.recv_cold.early_fin = seq.FAR ∨ row.recv_cold.early_fin.val < row.recv.edge.val)
    (htr0 : EndpointTraceUntimed (tcpLocalConfigOf config.receive_bytes) key
      (rowNet row.ends.network) 0 tcpEndpointConfig inc.agreed (entries inc.log) inc.start.isReopened)
    (ht_le : ∀ y ∈ entries inc.log, y.time ≤ tx.t)
    (hvu' : ValidTraceUntimed (tcpLocalConfigOf config.receive_bytes) key
      (rowNet row.ends.network) 0 inc.agreed (inc.proto ++ [.sent tx]))
    (hobl : SentEndpointObl (rowNet row.ends.network) (tcpLocalConfigOf config.receive_bytes key)
      tcpEndpointConfig inc.agreed (entries inc.log) tx more)
    (hsyn_ack_ts : tx.seg.isSynAck = true → (ourSyns inc.proto).any (·.isInitialSyn) = false →
      ∀ syn, peerInitialSyn inc.proto = some syn →
        (!tx.seg.tsValues.isEmpty) =
          (match (txs inc.proto).find? (fun u => u.seg.isSynAck) with
           | some first => !first.seg.tsValues.isEmpty
           | none => passiveSynOffer inc.agreed (entries inc.log) inc.start.isReopened &&
               !syn.tsValues.isEmpty))
    (opened : tx.seg.isInitialSyn = true → openedActively (entries inc.log) = true)
    (hwire_ts : tx.seg.isSynAck = true →
      (!tx.seg.tsValues.isEmpty) = (match row.incarnation.agreed.stamps with
        | .On => true | .Off => false))
    (hecn : Fld.holds (bufLaw laws) (runsLaw laws)
      (l ++ emitCallsEvs (slotRecordId at_ row) inc.pair s'.clock.val tx more emitAuxNil)
      (slotRecordId at_ row) row' (Inc.appendOwn inc [.entry (.sent tx more)]) .ecn_sync)
    (hsyn_sack : tx.seg.isSyn = true → row.agreed.sack = conn.Sack.On →
      tx.seg.hasSackPermitted = true)
    (hsss : Fld.holds (bufLaw laws) (runsLaw laws)
      (l ++ emitCallsEvs (slotRecordId at_ row) inc.pair s'.clock.val tx more emitAuxNil)
      (slotRecordId at_ row) row' (Inc.appendOwn inc [.entry (.sent tx more)]) .syn_sent_syns)
    (hspan : TcpLayerSegmentFin.PlanTextSpan row s'.built.plan)
    (htext_acked : 0 < s'.built.plan.text.val →
      row.incarnation.send.iss.val < row.incarnation.send.una.val)
    (hfin_cur2 : tx.seg.header.flags.fin = true →
      row.incarnation.send.iss.val < row.incarnation.send.una.val ∨
      (s'.built.plan.text.val = 0 ∧ row.send_buffer.len.val = 0 ∧
        textStart row ≤ s'.built.plan.seq.val ∧
        s'.built.plan.seq.val ≤ row.incarnation.send.max.val))
    (hfw2 : row.state = .FinWait2 → ∃ at' : U64, row.send.fin = .Sent at' ∧ at'.val < row.send.una.val)
    (hrfs : TcpLayerTopRowReads.RecvFinState row)
    (htr_res : EmitTouchedResidual (bufLaw laws) (runsLaw laws)
      (l ++ emitCallsEvs (slotRecordId at_ row) inc.pair s'.clock.val tx more emitAuxNil)
      (slotRecordId at_ row) row' (Inc.appendOwn inc [.entry (.sent tx more)])) :
    RowMatchesInc (bufLaw laws) (runsLaw laws)
      (l ++ emitCallsEvs (slotRecordId at_ row) inc.pair s'.clock.val tx more emitAuxNil)
      (slotRecordId at_ row) row' (Inc.appendOwn inc [.entry (.sent tx more)]) := by
  let nm := slotRecordId at_ row
  let evs := emitCallsEvs nm inc.pair s'.clock.val tx more emitAuxNil
  let sfx : List (Ev Msg) := [.entry (.sent tx more)]
  let inc2 := Inc.appendOwn inc sfx
  have hft : HasFourTuple row.state := ready.live
  have hft' : HasFourTuple row'.state := hcore.hasFourTuple_iff.mpr hft
  have ⟨hnc', hnl'⟩ := hcore.ne_closed_listen hft
  have hproto' : inc2.proto = inc.proto ++ [.sent tx] := by rw [appendOwn_proto]; rfl
  have hentries' : entries inc2.log = entries inc.log ++ [.sent tx more] := by rw [appendOwn_entries]; rfl
  have hlog' : inc2.log = inc.log ++ [.entry (.sent tx more)] := appendOwn_log inc sfx
  have hobs := emit_obs_kept_all (mem := mem) (laws := laws) (config := config) (key := key)
    (l := l) (at_ := at_) (row := row) (inc := inc) (planSeq := s'.built.plan.seq) (tx := tx) (more := more)
    hft hrm0 hloc hno_rst htr0 ht_le hvu' hobl hsyn_ack_ts opened
  have hobs' : ∀ o ∈ emitAllKeptObs, o.Kept nm l inc (l ++ evs) sfx := by
    intro o ho; simpa only [evs, hxt] using hobs o ho
  have hwf0 := (hRows.slot_wf at_ row hslot).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft
  obtain ⟨_, f_iss_una, f_una_nxt, f_nxt_max, _, f_max_span, _, _, _, _, _, _, _, _, _, f_ed_lim, _⟩ := hwf0
  dsimp only [conn.Conn.send, conn.Conn.recv] at f_iss_una f_una_nxt f_nxt_max f_max_span f_ed_lim
  have hedge_le : row.incarnation.recv.edge.val ≤ row'.incarnation.recv.edge.val := by
    by_cases ha : (s'.built.plan.flags &&& arrive.ACK) ≠ 0#u8
    · exact (hpost.ack_set ha).2.2.2.2.1
    · rw [(hpost.ack_clear (Classical.not_not.mp ha)).2.2.2.2]
  have hedge_lt' : row'.incarnation.recv.edge.val < seq.LIMIT.val - 1 := by
    by_cases ha : (s'.built.plan.flags &&& arrive.ACK) ≠ 0#u8
    · exact (hpost.ack_set ha).2.2.2.2.2.2.2.2.1
    · rw [(hpost.ack_clear (Classical.not_not.mp ha)).2.2.2.2]; exact f_ed_lim
  have hkf : keptPeerFin row' = keptPeerFin row := by
    unfold keptPeerFin
    dsimp only [conn.Conn.recv, conn.Conn.recv_cold] at hearly_fin ⊢
    simp only [hcore.recv_fin_eq, hcore.recv_next_eq, hcore.recv_cold_eq]
    rcases hearly_fin with hfar | hlt
    · have hlim_lt : seq.LIMIT.val - 1 < seq.FAR.val := by
        unfold seq.LIMIT seq.FAR; decide
      have h1 : ¬ row.incarnation.recv_cold.early_fin.val < row'.incarnation.recv.edge.val := by
        rw [hfar]; omega
      have h2 : ¬ row.incarnation.recv_cold.early_fin.val < row.incarnation.recv.edge.val := by
        rw [hfar]; omega
      simp [h1, h2]
    · have hlt' : row.incarnation.recv_cold.early_fin.val < row'.incarnation.recv.edge.val := by omega
      simp [hlt, hlt']
  have hss_iff : row'.state = .SynSent ↔ row.state = .SynSent := by
    rcases hcore.state_step with e | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩
    · dsimp only [conn.Conn.state]; rw [e]
    · constructor <;> intro h <;> [change row'.incarnation.state = _ at h; change row.incarnation.state = _ at h] <;>
        [rw [e2] at h; rw [e1] at h] <;> cases h
    · constructor <;> intro h <;> [change row'.incarnation.state = _ at h; change row.incarnation.state = _ at h] <;>
        [rw [e2] at h; rw [e1] at h] <;> cases h
    · constructor <;> intro h <;> [change row'.incarnation.state = _ at h; change row.incarnation.state = _ at h] <;>
        [rw [e2] at h; rw [e1] at h] <;> cases h
  have htw_iff : row'.state = .TimeWait ↔ row.state = .TimeWait := by
    rcases hcore.state_step with e | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩
    · dsimp only [conn.Conn.state]; rw [e]
    · constructor <;> intro h <;> [change row'.incarnation.state = _ at h; change row.incarnation.state = _ at h] <;>
        [rw [e2] at h; rw [e1] at h] <;> cases h
    · constructor <;> intro h <;> [change row'.incarnation.state = _ at h; change row.incarnation.state = _ at h] <;>
        [rw [e2] at h; rw [e1] at h] <;> cases h
    · constructor <;> intro h <;> [change row'.incarnation.state = _ at h; change row.incarnation.state = _ at h] <;>
        [rw [e2] at h; rw [e1] at h] <;> cases h
  have hsr_imp : row'.state = .SynReceived → row.state = .SynReceived ∧ row'.reopen = row.reopen := by
    intro hsr'
    have hre := hpost.reopen_eq
    have hst := hpost.state_eq
    change row'.incarnation.state = .SynReceived at hsr'
    by_cases hfb : (((s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = true
    · rw [hfb, hsr'] at hst; simp only [↓reduceIte] at hst
      cases h0 : row.incarnation.state <;> simp [h0] at hst
    · have hff0 : (((s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = false :=
        Bool.eq_false_iff.mpr hfb
      rw [hff0] at hst hre; simp only [Bool.false_eq_true, ↓reduceIte] at hst hre
      exact ⟨hst.symm.trans hsr', hre⟩
  have hbit0_iff : s'.built.plan.flags.val.testBit 0 =
      (((s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) := by
    cases hb : s'.built.plan.flags.val.testBit 0
    · symm; apply Bool.eq_false_iff.mpr; intro hne
      apply bne_iff_ne.mp hne; apply (syn_fin_fin_eq _).mpr
      apply UScalar.eq_of_val_eq; rw [UScalar.val_and]
      have : arrive.FIN.val = 2 ^ 0 := by unfold arrive.FIN; decide
      rw [this, Nat.and_two_pow, hb]; rfl
    · symm; apply bne_iff_ne.mpr; intro h0
      have hf0 := (syn_fin_fin_eq _).mp h0
      have hv := congrArg UScalar.val hf0; rw [UScalar.val_and] at hv
      have : arrive.FIN.val = 2 ^ 0 := by unfold arrive.FIN; decide
      rw [this, Nat.and_two_pow, hb] at hv; simp at hv
  have hbit1_iff : s'.built.plan.flags.val.testBit 1 =
      (((s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8) := by
    cases hb : s'.built.plan.flags.val.testBit 1
    · symm; apply Bool.eq_false_iff.mpr; intro hne
      apply bne_iff_ne.mp hne; apply (syn_fin_syn_eq _).mpr
      apply UScalar.eq_of_val_eq; rw [UScalar.val_and]
      have : arrive.SYN.val = 2 ^ 1 := by unfold arrive.SYN; decide
      rw [this, Nat.and_two_pow, hb]; rfl
    · symm; apply bne_iff_ne.mpr; intro h0
      have hs0 := (syn_fin_syn_eq _).mp h0
      have hv := congrArg UScalar.val hs0; rw [UScalar.val_and] at hv
      have : arrive.SYN.val = 2 ^ 1 := by unfold arrive.SYN; decide
      rw [this, Nat.and_two_pow, hb] at hv; simp at hv
  refine rowMatchesInc_frame hrm0 (rowBounds_of_rowsInv hRows hslot)
    emitRealChangedParts (emitRealChangedParts_same hcore hpost) emitAllKeptObs hobs' ?_
  intro f htf
  cases f
  -- Irreducible residual fields:
  case syn_sent_syns => exact hsss
  case our_syns_ws => exact htr_res.our_syns_ws
  case crossing_offers =>
    dsimp only [Fld.holds]
    exact TcpLayerTopTimersRowEmitActive.crossing_offers_after_emit hft hrm0 hcore
      (emit_crossingSyns_of_snoc hrm0 hff hack_iff)
  case agreed_sack_sync => exact agreed_sack_after_emit hrm0 hcore hsyn_sack
  case repair_sack_sync =>
    intro _
    dsimp only [conn.Conn.congestion, conn.Conn.agreed]
    rw [hpost.congestion_eq, hcore.agreed_eq]
    exact hrm0.repair_sack_sync hft
  case syn_recv_crossing_offer =>
    change row'.state = .SynReceived → row'.send_cold.crossing ≠ .Settled →
      (ourSyns inc2.proto).any (·.isInitialSyn) = true →
      (ourSyns inc2.proto).any (fun s => !s.tsValues.isEmpty) = TcpLayerUser.connSynTimestampOffer row'
    intro hsr' hcr' initial'
    have hsr := (hsr_imp hsr').1
    have hcr : row.send_cold.crossing ≠ .Settled := fun h =>
      hcr' (hcore.send_cold_crossing_eq.trans h)
    have hoff : TcpLayerUser.connSynTimestampOffer row' = TcpLayerUser.connSynTimestampOffer row := by
      unfold TcpLayerUser.connSynTimestampOffer
      simp only [conn.Conn.send_cold, conn.Conn.offer_timestamps, hcore.send_cold_active_ts_offer_eq,
        hcore.settings_eq]
    rw [hproto', TcpLayerTopTimersSendRfc.ourSyns_snoc_sent]
    cases hsyn : tx.seg.isSyn with
    | false =>
      have initial : (ourSyns inc.proto).any (·.isInitialSyn) = true := by
        simpa [hproto', TcpLayerTopTimersSendRfc.ourSyns_snoc_sent, hsyn] using initial'
      simpa [hsyn, hoff] using hrm0.syn_recv_crossing_offer hsr hcr initial
    | true =>
      have hbit : s'.built.plan.flags.val.testBit 1 = true := hsyn_bit.symm.trans hsyn
      have hack : tx.seg.header.flags.ack = true :=
        hack_iff.mpr (hff.syn_recv_syn_has_ack hsr hbit)
      have hflag : tx.seg.header.flags.syn = true := hsyn
      have hsa : tx.seg.isSynAck = true := by simp [Segment.isSynAck, hflag, hack]
      have hni : tx.seg.isInitialSyn = false := by simp [Segment.isInitialSyn, hack]
      have initial : (ourSyns inc.proto).any (·.isInitialSyn) = true := by
        simpa [hproto', TcpLayerTopTimersSendRfc.ourSyns_snoc_sent, hsyn, hni] using initial'
      have hold := hrm0.syn_recv_crossing_offer hsr hcr initial
      have hwire : (!tx.seg.tsValues.isEmpty) = false ∨ TcpLayerUser.connSynTimestampOffer row = true := by
        cases hpin : TcpLayerUser.connSynTimestampOffer row
        · left
          have holdF := hold.trans hpin
          have hphase : phase inc.agreed inc.proto = .synReceived := by
            simpa [rowPhase, hsr] using hrm0.phase_eq
          have hpeer := TcpLayerTopHandshakeSynRecvClassifyRfc.peerSyn_of_sr _ _ hphase
          have hne : ourSyns inc.proto ≠ [] := by
            intro hn
            simp [hn] at initial
          have hseen : handshakeSeen inc.proto = true := by
            simp [handshakeSeen, hpeer, hne]
          have hlog_ne : inc.proto ≠ [] := by
            intro hn
            exact hne (by simp [hn, ourSyns, txs])
          obtain ⟨_, _, _, _, _, _, _, _, _, _, hevent⟩ := htr0.2.2.2.2.1
          have hag := TcpLayerTopHandshakeSynRecvCrossingAgreed.agreedOk_of_prefixes hlog_ne
            (fun pe hpe => (hevent pe hpe).1)
          have hst : row.agreed.stamps = .Off := by
            cases hst : row.agreed.stamps
            · rfl
            · exfalso
              have hnss : row.state ≠ .SynSent := by rw [hsr]; intro h; cases h
              have hts : inc.agreed.tsOk = true := (hrm0.agreed_sync hft hnss).2.2.2.1.trans
                (by simp only [conn.Conn.agreed, hst])
              have hagTs := (hag.2 hseen).2
              have hcross : crossingSyns inc.proto = true := by
                cases heq : crossingSyns inc.proto
                · simp [heq, holdF, hts] at hagTs
                · rfl
              have hpending : crossingOptionsSettled inc.proto = false := by
                cases heq : crossingOptionsSettled inc.proto
                · rfl
                · simp [hcross, heq, holdF, hts] at hagTs
              have hest : established inc.agreed inc.proto = false := by
                have hnoAck := (TcpLayerTopHandshakeSynRecvCrossingAgreed.synReceived_facts hphase).2
                simp [established, ← ourSynAcked_eq, hnoAck]
              have hon := (hrm0.crossing_offers hft hest hcross hpending).2 hst |>.2
              rw [holdF] at hon
              cases hon
          simpa only [conn.Conn.agreed, hst] using hwire_ts hsa
        · exact Or.inr rfl
      rcases hwire with hno | hy
      · simp [hsyn, hno, hold, hoff]
      · simp [hsyn, hold, hy, hoff]
  case phase_eq =>
    dsimp only [Fld.holds]
    refine TcpLayerTopTimersRowEmitActive.phase_eq_after_emit hft hrm0 hno_rst ?_ ?_ ?_ ?_ ?_ ?_
    · rw [hpost.state_eq, hfin_bit, hbit0_iff]
      first
        | done
        | (cases row.incarnation.state <;> rfl)
    · intro hfin hss
      rw [hfin_bit, (hff.synSent_only hss).2.1] at hfin
      cases hfin
    · have h1 := ready.iss_una
      have h2 := ready.una_max
      omega
    · intro hss _
      show tx.seg.header.flags.syn = true
      rw [hsyn_bit]
      exact (hff.synSent_only hss).2.2
    · intro hss
      have hb1 := (hff.synSent_only hss).2.2
      have hseq0 := (hff.syn_at_iss hb1).1
      have hsynterm : (((s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8) =
          true := by
        rw [← hbit1_iff]; exact hb1
      have hend : s'.built.plan.seq.val + 1 ≤ end1.val := by
        have hone : (if true = true then (1 : Nat) else 0) = 1 := rfl
        rw [hcur.end_val, hsynterm, hone]
        split <;> omega
      rw [hseq0] at hend
      have hmax' := hcur.max_val
      have hle := le_max_left end1.val row.incarnation.send.max.val
      show row'.incarnation.send.iss.val < row'.incarnation.send.max.val
      rw [hcore.send_iss_eq, hmax']
      omega
    · intro hss hlt
      have hph := hrm0.phase_eq
      have hrp : rowPhase row = .synSent := by
        simp [rowPhase, hss, hlt]
      rw [hrp] at hph
      cases he : (ourSyns inc.proto).isEmpty
      · rfl
      · exfalso
        unfold phase at hph
        split_ifs at hph
  case state_sync =>
    exact emit_touched_state_sync hRows hslot ready hfinOk hcur hpost hff hrm0 hloc hno_rst hseq hdlen
      hsyn_bit hfin_bit hbit0_iff hend_span htr0 f_iss_una f_una_nxt f_nxt_max hfin_cur2 hfw2 hrfs
  case snd_sync =>
    -- At SND.MAX = ISS the step's segment is our first SYN (text needs ISS < SND.UNA; a FIN
    -- needs SND.UNA past ISS or text after ISS; an empty bare segment ends at or before
    -- SND.MAX), and the log has no SYN of ours: the spec's send variables are `init`.
    have hseq_le : s'.built.plan.seq.val ≤ row.incarnation.send.max.val :=
      ready.plan_facts.seq_le_max
    have hfirst : row.incarnation.send.max.val = row.incarnation.send.iss.val →
        row.incarnation.send.iss.val < row'.incarnation.send.max.val →
        tx.seg.isSyn = true ∧ s'.built.plan.seq = row.incarnation.send.iss ∧
        row.incarnation.send.max_window.val =
          (peerSyn inc.proto).elim 0 (fun r => peerWindow r.seg 0) ∧
        (sndState inc.agreed inc.proto).maxWnd = 0 ∧ (sndState inc.agreed inc.proto).wnd = none ∧
        WndUnsetSync row.send.wl1 row.recv.irs row.send.wl2 row.send.iss
          (peerSyn inc.proto) (sndState inc.agreed inc.proto).wnd := by
      intro hmi hlt'
      obtain ⟨hno, hmw, h3⟩ := hrm0.unsent_syn_no_syns hft hmi
      have hinit := TcpLayerTopCloseHelpers.sndState_init_of_ourSyns_nil inc.agreed inc.proto hno
      have hbit1 : s'.built.plan.flags.val.testBit 1 = true := by
        cases hb : s'.built.plan.flags.val.testBit 1 with
        | true => rfl
        | false =>
          exfalso
          have htext0 : s'.built.plan.text.val = 0 := by
            rcases Nat.eq_zero_or_pos s'.built.plan.text.val with h0 | hpos
            · exact h0
            · have := htext_acked hpos; omega
          have hfin0 : s'.built.plan.flags.val.testBit 0 = false := by
            cases hf : s'.built.plan.flags.val.testBit 0 with
            | false => rfl
            | true =>
              have hf' : tx.seg.header.flags.fin = true := by rw [hfin_bit, hf]
              rcases hfin_cur2 hf' with h | ⟨_, _, hts, hsm⟩
              · omega
              · have hts' : row.incarnation.send.iss.val + 1 ≤ s'.built.plan.seq.val :=
                  le_trans (le_max_right _ _) hts
                omega
          have hend := hcur.end_val
          rw [hbit1_iff] at hb
          rw [hbit0_iff] at hfin0
          simp only [hb, hfin0, htext0, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hend
          have hmax' := hcur.max_val
          have hiss' := congrArg UScalar.val hcore.send_iss_eq
          omega
      refine ⟨?_, (hff.syn_at_iss hbit1).1, hmw, by rw [hinit]; rfl, by rw [hinit]; rfl, ?_⟩
      · simp [Segment.isSyn, hsyn_bit, hbit1]
      · rw [hinit]; exact h3
    exact TcpLayerTopTimersRowEmitActive.snd_sync_after_emit (more := more) hft hrm0 hcore hcur
      hno_rst hseq hdlen hsyn_bit hfin_bit f_iss_una f_una_nxt (by omega) f_max_span hseq_ge
      hseq_le (fun _ => hend_span) hfirst
  case sent_before =>
    exact (emit_touched_stream ready hfinOk hspan hcore hcur hff hft hrm0 hno_rst hseq hdlen hsyn_bit hfin_bit
      hbit0_iff hbit1_iff hend_span f_iss_una f_max_span htext_acked hfin_cur2).1
  case written_eq =>
    exact (emit_touched_stream ready hfinOk hspan hcore hcur hff hft hrm0 hno_rst hseq hdlen hsyn_bit hfin_bit
      hbit0_iff hbit1_iff hend_span f_iss_una f_max_span htext_acked hfin_cur2).2
  case owed_sync =>
    dsimp only [Fld.holds]
    exact TcpLayerTopTimersRowEmitActive.owed_sync_after_emit hft hrm0 hno_rst
      hvu'.2.2.2.2.2.2.2.2.2.2 hack_val
  case ack_allowance_sync =>
    dsimp only [Fld.holds]
    exact TcpLayerTopTimersRowEmitActive.ack_allowance_sync_after_emit hcore
      (fun hst => hack_iff.mpr (and_ack_ne_zero_of_bit4 (hff.ack_unless_synSent hst)))
      (fun hack => ⟨(hpost.ack_set (hack_iff.mp hack)).1,
        (hpost.ack_set (hack_iff.mp hack)).2.2.2.1⟩)
  case cong_sync => exact htr_res.cong_sync
  case cubic_sync =>
    intro _ notTimeWait active
    rw [hcore.cubic_eq] at active
    have old := hrm0.cubic_sync hft (fun tw => notTimeWait (htw_iff.mpr tw)) active
    have congestion : row'.congestion = row.congestion := hpost.congestion_eq
    have iss : row'.send.iss = row.send.iss := hcore.send_iss_eq
    have una : row'.send.una = row.send.una := hcore.send_una_eq
    rw [show inc2.agreed = inc.agreed from rfl, hproto', hentries',
      TcpLayerTopTimersSendRfc.established_snoc_sent, hcore.settings_eq,
      congestion, iss, una, hcore.cubic_eq,
      cubicCaBounds_snoc_quiet _ _ (.sent tx more)
        (fun _ _ impossible => by cases impossible)
        (fun _ _ impossible => by cases impossible)
        (fun _ impossible => by cases impossible)]
    exact old
  case ecn_sync => exact hecn
  case ts_sync => exact htr_res.ts_sync
  case alive_sync => exact htr_res.alive_sync
  case retrans_sync => exact htr_res.retrans_sync
  case retrans_timer_ge_lastSend => exact htr_res.retrans_timer_ge_lastSend
  case karn_sync => exact htr_res.karn_sync
  -- Unconditionally untouched fields (contradict `htf`):
  case in_names | not_ended | not_awaiting_rst | not_pending_abort | no_abort_call
     | no_pending_obl | settings_reads | settings_sync | path_room =>
    cases htf
  -- Unconditionally discharged touched fields:
  case no_owed_rst =>
    dsimp only [Fld.holds, TcpLayerTopFrame.appendOwn_agreed]
    rw [hproto']; exact no_owed_rst_snoc_sent inc.agreed inc.proto tx hno_rst hrm0.no_owed_rst
  case sent_le_now =>
    dsimp only [Fld.holds]
    rw [hproto', hcore.now_eq]
    intro t ht
    unfold bytesSent
    rw [TcpLayerTopTimersSendRfc.txs_snoc_sent, List.filter_append, List.map_append, List.sum_append,
      List.filter_append, List.map_append, List.sum_append]
    have h1 := hrm0.sent_le_now t ht
    unfold bytesSent at h1
    rw [h1]
    have hle1 : tx.t ≤ t := by rw [hxt, ← hnow]; exact ht
    have hle2 : tx.t ≤ row.now.val := by rw [hxt, ← hnow]
    simp [hle1, hle2]
  case pair_eq =>
    intro _; dsimp only [conn.Conn.ends, TcpLayerTopFrame.appendOwn_pair]
    rw [hcore.ends_eq]; exact hrm0.pair_eq hft
  case listening_eq =>
    dsimp only [Fld.holds]
    have hlc := (hobs' .calls (by decide)).1
    have hl0 := hrm0.listening_eq
    have hl0_f : listening (entries inc.log) = false := by
      rw [hl0]; cases hs : row.state <;> simp [HasFourTuple, hs] at hft ⊢
    have h1 : listening (entries inc2.log) = false := hlc.trans hl0_f
    rw [h1]
    cases hs : row'.state <;> simp [HasFourTuple, hs] at hft' ⊢
  case listen_sync =>
    intro hl'; exact absurd hl' hnl'
  case syn_recv_passive =>
    intro hsr'
    obtain ⟨hsr, hre⟩ := hsr_imp hsr'
    dsimp only [conn.Conn.opened]
    rw [hproto', hcore.opened_eq, hre]
    have hpo : passiveOpen (inc.proto ++ [.sent tx]) = passiveOpen inc.proto := by
      unfold passiveOpen
      rw [TcpLayerTopTimersSendRfc.peerSyn_snoc_sent]
    rw [hpo]; exact hrm0.syn_recv_passive hsr
  case syn_recv_reopened =>
    intro hsr' hreo
    obtain ⟨hsr, hre⟩ := hsr_imp hsr'
    rw [hre]; exact hrm0.syn_recv_reopened hsr hreo
  case syn_recv_not_resumed =>
    intro hsr'
    exact hrm0.syn_recv_not_resumed (hsr_imp hsr').1
  case syn_recv_listen_carried =>
    intro hsr' hop' hftw'
    obtain ⟨hsr, hre⟩ := hsr_imp hsr'
    dsimp only [conn.Conn.opened] at hop'
    rw [hcore.opened_eq] at hop'
    rw [hre] at hftw'
    have hns : phase inc.agreed inc.proto ≠ .start := by
      have hp := hrm0.phase_eq
      rw [hp]; unfold rowPhase; rw [hsr]; intro h; cases h
    have hlc_eq : listenCarried inc2.agreed inc2.log = listenCarried inc.agreed inc.log := by
      dsimp only [inc2, TcpLayerTopFrame.appendOwn_agreed]
      rw [hlog']
      apply listenCarried_snoc_sent_ne_start inc.agreed inc.log tx more
      rw [TcpLayerTopHandshakeSynRecvRstObsEnd.entries_snoc_sent,
        TcpLayerTopHandshakeSynRecvRstObsEnd.proj_snoc_sent]
      exact phase_ne_start_snoc_sent inc.agreed inc.proto tx hns
    have hawaits := hobs' .awaits (by decide)
    simp only [Obs.Kept, TcpLayerTopFrame.keptOf] at hawaits
    dsimp only [Fld.holds, conn.Conn.ends, TcpLayerTopFrame.appendOwn_start]
    rw [hlc_eq, hawaits, hcore.bound_eq, hcore.ends_eq]
    exact hrm0.syn_recv_listen_carried hsr hop' hftw'
  case agreed_scaling_sync =>
    intro _ hnss'
    dsimp only [conn.Conn.agreed]
    rw [hproto', TcpLayerTopTimersSendRfc.peerSyns_snoc_sent, hcore.agreed_eq]
    exact hrm0.agreed_scaling_sync hft (fun h => hnss' (hss_iff.mpr h))
  case live_sync =>
    intro _
    have hlive := (hobs' .live (by decide)).2.2.2.2
    have hcalls := (hobs' .calls (by decide)).2.1
    exact ⟨hlive (hrm0.live_sync hft).1, fun hss' => hcalls.trans ((hrm0.live_sync hft).2 (hss_iff.mp hss'))⟩
  case fin_called_iff =>
    intro _
    have hcl := (hobs' .calls (by decide)).2.2.1
    dsimp only [conn.Conn.send]
    rw [hcl, hpost.fin_eq]
    by_cases hfb : (((s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = true
    · rw [hfb]; simp only [↓reduceIte]
      have hbit0 : s'.built.plan.flags.val.testBit 0 = true := by rw [hbit0_iff]; exact hfb
      have howed : row.incarnation.send.fin ≠ conn.Fin.None := (hfinOk hbit0).1
      exact ⟨fun _ => (hrm0.fin_called_iff hft).mp howed, fun _ h => by cases h⟩
    · have hff0 : (((s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = false :=
        Bool.eq_false_iff.mpr hfb
      rw [hff0]; simp only [Bool.false_eq_true, ↓reduceIte]
      exact hrm0.fin_called_iff hft
  case fin_in_closing =>
    intro hcl'
    dsimp only [conn.Conn.send]
    rw [hpost.fin_eq]
    by_cases hfb : (((s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = true
    · rw [hfb]; simp only [↓reduceIte]; intro h; cases h
    · have hff0 : (((s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = false :=
        Bool.eq_false_iff.mpr hfb
      have hst_eq : row'.state = row.state := by
        change row'.incarnation.state = row.incarnation.state
        rw [hpost.state_eq, hff0]; rfl
      rw [hff0]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hst_eq] at hcl'
      exact hrm0.fin_in_closing hcl'
  case fin_sent_iff =>
    intro _
    dsimp only [conn.Conn.send]
    rw [hproto', TcpLayerTopTimersSendRfc.ourFinSeq_snoc_sent, hpost.fin_eq, hfin_bit, hno_rst, hbit0_iff]
    simp only [Bool.not_false, Bool.and_true]
    by_cases hfb : (((s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = true
    · rw [hfb]; simp only [↓reduceIte]
      have hbit0 : s'.built.plan.flags.val.testBit 0 = true := by rw [hbit0_iff]; exact hfb
      have ⟨howed, hbit1, huna_le, _, _⟩ := hfinOk hbit0
      have hfinseq : finSeqOf tx.seg = UInt32.ofNat (s'.built.plan.seq.val + s'.built.plan.text.val) := by
        unfold finSeqOf Segment.segLen
        rw [hdlen, hsyn_bit, hbit1, hfin_bit, hbit0, hseq]
        simp [UInt32.ofNat_add]
      have hat_val : (UScalar.mk (ty := .U64) (BitVec.ofNat 64 (s'.built.plan.seq.val + s'.built.plan.text.val))).val =
          s'.built.plan.seq.val + s'.built.plan.text.val := by
        change (BitVec.ofNat 64 (s'.built.plan.seq.val + s'.built.plan.text.val)).toNat = _
        rw [BitVec.toNat_ofNat]
        have hlt : s'.built.plan.seq.val + s'.built.plan.text.val < 2 ^ 64 := by
          have h64 : end1.val < 2 ^ 64 := by simpa [UScalarTy.numBits] using end1.hBounds
          have hev := hcur.end_val
          omega
        exact Nat.mod_eq_of_lt hlt
      refine ⟨fun at' h => ?_, fun h => by rcases h with h | h <;> cases h⟩
      obtain rfl := conn.Fin.Sent.inj h
      rw [hat_val, hfinseq]
      cases hf0 : row.incarnation.send.fin with
      | None => exact absurd hf0 howed
      | Queued =>
        rw [(hrm0.fin_sent_iff hft).2 (Or.inr hf0)]; rfl
      | Sent at0 =>
        rw [(hrm0.fin_sent_iff hft).1 at0 hf0]
        simp only [Option.some_or, Option.some.injEq]
        rw [hfin_resent_at at0 hf0 hbit0]
    · have hff0 : (((s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = false :=
        Bool.eq_false_iff.mpr hfb
      rw [hff0]; simp only [Bool.false_eq_true, ↓reduceIte, Option.or_none]
      exact hrm0.fin_sent_iff hft
  case unsent_syn_no_syns =>
    intro _ hmeq
    dsimp only [conn.Conn.send] at hmeq
    rw [hcur.max_val, hcore.send_iss_eq] at hmeq
    have hmeq0 : row.incarnation.send.max.val = row.incarnation.send.iss.val := by omega
    have hsyn_f : tx.seg.isSyn = false := by
      unfold Segment.isSyn
      rw [hsyn_bit]
      by_contra ht
      have hb1 : s'.built.plan.flags.val.testBit 1 = true := Bool.eq_true_of_not_eq_false ht
      obtain ⟨hseq_iss, _, _⟩ := hff.syn_at_iss hb1
      have hs_b : (((s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8) = true := by
        rw [← hbit1_iff]; exact hb1
      have hev := hcur.end_val
      rw [hseq_iss, hs_b] at hev; simp only [↓reduceIte] at hev
      omega
    rw [hproto', TcpLayerTopTimersSendRfc.ourSyns_snoc_sent, hsyn_f,
      TcpLayerTopInv.peerSyn_snoc_nonRx_keep _ _ (fun _ h => by cases h)]
    obtain ⟨hns0, hmw0, hwu0⟩ := hrm0.unsent_syn_no_syns hft hmeq0
    refine ⟨by simpa using hns0, ?_, ?_⟩
    · show row'.incarnation.send.max_window.val = _
      rw [hcore.send_max_window_eq]; exact hmw0
    · show WndUnsetSync row'.incarnation.send.wl1 row'.incarnation.recv.irs
        row'.incarnation.send.wl2 row'.incarnation.send.iss _ none
      rw [hcore.send_wl1_eq, hcore.recv_irs_eq, hcore.send_wl2_eq, hcore.send_iss_eq]
      exact hwu0
  case rcv_sync =>
    exact rcv_sync_after_emit hrm0 hcore hpost hloc hno_rst hack_iff hack_val hwin_le hedge_lt' hearly_fin
  case rx_ack_window_sync =>
    intro _
    have hrx : ((rxs (inc.proto ++ [.sent tx])).filter (fun r => r.d.action == .process && r.seg.header.flags.ack)) =
        ((rxs inc.proto).filter (fun r => r.d.action == .process && r.seg.header.flags.ack)) := by
      rw [TcpLayerTopTimersSendRfc.rxs_snoc_sent]
    dsimp only [Fld.holds, conn.Conn.has_rx_ack_window, conn.Conn.last_rx_ack_window]
    simp only [show (Inc.appendOwn inc [.entry (.sent tx more)]).proto = inc.proto ++ [.sent tx] from hproto',
      hrx, hcore.has_rx_ack_window_eq, hcore.last_rx_ack_window_eq]
    simpa only [conn.Conn.has_rx_ack_window, conn.Conn.last_rx_ack_window] using hrm0.rx_ack_window_sync hft
  case rx_urgent_sync =>
    intro _ hnss' hrf'
    have hrc : rcvUpOffset inc.agreed (inc.proto ++ [.sent tx]) = rcvUpOffset inc.agreed inc.proto := by
      unfold rcvUpOffset
      rw [TcpLayerTopHandshakeReclaim.withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hrs_eq : receivedStream (entries inc2.log) = receivedStream (entries inc.log) := by
      rw [hentries']; unfold receivedStream; simp [List.filterMap_append]
    dsimp only [Fld.holds, TcpLayerTopFrame.appendOwn_agreed, conn.Conn.recv, conn.Conn.recv_cold] at hrf' ⊢
    rw [hcore.recv_fin_eq] at hrf'
    rw [hproto', hrc, hrs_eq, hcore.recv_cold_eq, hcore.recv_urgent_eq, hcore.recv_irs_eq]
    exact hrm0.rx_urgent_sync hft (fun h => hnss' (hss_iff.mpr h)) hrf'
  case rx_urgent_floor =>
    intro _ hnss' hrf'
    have hrc : rcvUpOffset inc.agreed (inc.proto ++ [.sent tx]) = rcvUpOffset inc.agreed inc.proto := by
      unfold rcvUpOffset
      rw [TcpLayerTopHandshakeReclaim.withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hrs_eq : receivedStream (entries inc2.log) = receivedStream (entries inc.log) := by
      rw [hentries']; unfold receivedStream; simp [List.filterMap_append]
    dsimp only [Fld.holds, TcpLayerTopFrame.appendOwn_agreed, conn.Conn.recv, conn.Conn.recv_cold] at hrf' ⊢
    rw [hcore.recv_fin_eq] at hrf'
    rw [hproto', hrc, hrs_eq, hcore.recv_cold_eq, hcore.recv_urgent_eq, hcore.recv_irs_eq]
    exact hrm0.rx_urgent_floor hft (fun h => hnss' (hss_iff.mpr h)) hrf'
  case agreed_sync =>
    intro _ hnss'
    have hnss : row.state ≠ .SynSent := fun h => hnss' (hss_iff.mpr h)
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hrm0.agreed_sync hft hnss
    dsimp only [conn.Conn.agreed, conn.Conn.ends, TcpLayerTopFrame.appendOwn_agreed]
    rw [hcore.agreed_eq, hcore.ends_eq, hproto', TcpLayerTopTimersSendRfc.established_snoc_sent]
    refine ⟨a1, a2, a3, a4, a5, fun hest hcross' => ?_⟩
    have hsyn_f : tx.seg.isSyn = false := by
      unfold Segment.isSyn
      rw [hsyn_bit]
      by_contra h1
      have hb1 : s'.built.plan.flags.val.testBit 1 = true := by cases h : s'.built.plan.flags.val.testBit 1 <;> simp_all
      rcases hff.syn_only_at_unacked hb1 with hss | hni
      · exact hnss hss
      · have hiss_lt_una : row.incarnation.send.iss.val < row.incarnation.send.una.val := by
          unfold established at hest
          simp only [Bool.and_eq_true] at hest
          have hlt_max : row.incarnation.send.iss.val < row.incarnation.send.max.val := by
            by_contra hge
            have heq : row.incarnation.send.max.val = row.incarnation.send.iss.val := by omega
            have hnil := (hrm0.unsent_syn_no_syns hft heq).1
            have hsf0 := (sndState_iss_none_of_ourSyns_nil inc.agreed inc.proto hnil).2
            rw [hsf0] at hest; cases hest.2
          have hsa := (hrm0.snd_sync hft hlt_max).2.2.2.1
          rw [hest.2] at hsa
          exact of_decide_eq_true hsa.symm
        have : row.incarnation.send.next.val = row.incarnation.send.iss.val := congrArg UScalar.val hni
        omega
    have hos_eq : ourSyns (inc.proto ++ [.sent tx]) = ourSyns inc.proto := by
      rw [TcpLayerTopTimersSendRfc.ourSyns_snoc_sent, hsyn_f]; simp
    have hcr_eq : crossingSyns (inc.proto ++ [.sent tx]) = crossingSyns inc.proto := by
      unfold crossingSyns; rw [hos_eq, TcpLayerTopTimersSendRfc.rxs_snoc_sent]
    have hcs_eq : crossingOptionsSettled (inc.proto ++ [.sent tx]) = crossingOptionsSettled inc.proto := by
      unfold crossingOptionsSettled
      have hcas : crossingAckSeen (inc.proto ++ [.sent tx]) = crossingAckSeen inc.proto := by
        have hnis : tx.seg.isInitialSyn = false := by
          unfold Segment.isInitialSyn; unfold Segment.isSyn at hsyn_f; simp [hsyn_f]
        exact TcpProtoSpec.Progress.crossingAckSeen_snoc_sent _ tx hnis
      rw [hcas, hos_eq, TcpLayerTopTimersSendRfc.peerSyns_snoc_sent]
    rw [hcr_eq] at hcross'; rw [hcs_eq]; exact a6 hest hcross'
  case receive_mss_ok =>
    intro _; dsimp only [conn.Conn.agreed]; rw [hcore.agreed_eq]; exact hrm0.receive_mss_ok hft
  case syn_unacked_no_text =>
    intro _ hui' hfw1'
    dsimp only [conn.Conn.send] at hui'
    rw [hcore.send_una_eq, hcore.send_iss_eq] at hui'
    rw [hcore.send_buffer_eq]
    rcases hcore.state_step with e | ⟨e1, _⟩ | ⟨e1, _⟩ | ⟨e1, e2⟩
    · exact hrm0.syn_unacked_no_text hft hui' (e.symm.trans hfw1')
    · -- `row.state = .SynReceived → row'.state = .FinWait1` (only when FIN bit is set!)
      have hfb : (((s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = true := by
        by_contra hnf
        have hff0 : (((s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = false :=
          Bool.eq_false_iff.mpr hnf
        have hs := hpost.state_eq; rw [hff0] at hs; simp only [Bool.false_eq_true, ↓reduceIte] at hs
        change row'.incarnation.state = .FinWait1 at hfw1'
        rw [hfw1', e1] at hs; cases hs
      exact hsr_fin_buf e1 hui' (by rw [hbit0_iff]; exact hfb)
    · -- `row.state = .Established` contradicts `hui' : una = iss` via `syn_una_iss_sync`!
      exfalso
      rcases (hRows.syn_una_iss_sync at_ row hslot hft).2 hui' with h | h | h | h <;>
        (change row.incarnation.state = _ at h; rw [e1] at h; cases h)
    · change row'.incarnation.state = .FinWait1 at hfw1'; rw [e2] at hfw1'; cases hfw1'
  case syn_ack_peer_sync =>
    intro _ hst' hui'
    dsimp only [conn.Conn.send, conn.Conn.recv] at hui' ⊢
    rw [hcore.send_una_eq, hcore.send_iss_eq] at hui'
    rw [hproto', TcpLayerTopTimersSendRfc.peerSyn_snoc_sent, hcore.recv_next_eq]
    have hst : row.state = .SynReceived ∨ row.state = .FinWait1 := by
      rcases hcore.state_step with e | ⟨e1, _⟩ | ⟨e1, _⟩ | ⟨_, e2⟩
      · rcases hst' with h | h <;> [exact Or.inl (e.symm.trans h); exact Or.inr (e.symm.trans h)]
      · exact Or.inl e1
      · exfalso
        rcases (hRows.syn_una_iss_sync at_ row hslot hft).2 hui' with h | h | h | h <;>
          (change row.incarnation.state = _ at h; rw [e1] at h; cases h)
      · rcases hst' with h | h <;> (change row'.incarnation.state = _ at h; rw [e2] at h; cases h)
    exact hrm0.syn_ack_peer_sync hft hst hui'
  case ecn_setup_syn_ack =>
    intro _ hecn' hui'
    dsimp only [conn.Conn.agreed, conn.Conn.send] at hecn' hui'
    rw [hcore.agreed_eq] at hecn'; rw [hcore.send_una_eq, hcore.send_iss_eq] at hui'
    rw [hproto', TcpLayerTopTimersSendRfc.peerSyns_snoc_sent]
    exact hrm0.ecn_setup_syn_ack hft hecn' hui'
  case urgent_sync =>
    intro _
    dsimp only [TcpLayerTopFrame.appendOwn_agreed, conn.Conn.send_cold, conn.Conn.send]
    rw [hentries', hproto', TcpLayerTopHandshakeSynRecvRstObsEnd.urgentEndOffset_snoc_sent,
      ackedStreamOffset_snoc_sent, hcore.send_cold_urgent_eq, hcore.send_cold_urgent_active_eq,
      hcore.send_iss_eq]
    exact hrm0.urgent_sync hft
  case ack_timer_unacked =>
    intro _ hnss' hta'
    dsimp only [conn.Conn.timers, conn.Conn.recv] at hta' ⊢
    by_cases ha : (s'.built.plan.flags &&& arrive.ACK) ≠ 0#u8
    · exact absurd (hpost.ack_set ha).2.2.1 hta'
    · obtain ⟨_, _, hta_eq, hun_eq, _⟩ := hpost.ack_clear (Classical.not_not.mp ha)
      rw [hta_eq] at hta'; rw [hun_eq]
      exact hrm0.ack_timer_unacked hft (fun h => hnss' (hss_iff.mpr h)) hta'
  case syn_probe_unanswered =>
    intro _ hui'
    dsimp only [conn.Conn.send, conn.Conn.probe_answered] at hui' ⊢
    rw [hcore.send_una_eq, hcore.send_iss_eq] at hui'
    cases hpa : row'.incarnation.probe_answered
    · rfl
    · have := hpost.probe_answered_le hpa
      have h0 := hrm0.syn_probe_unanswered hft hui'
      change row.incarnation.probe_answered = .No at h0
      rw [h0] at this; cases this
  case tw_una_max =>
    intro htw'
    have htw : row.state = .TimeWait := htw_iff.mp htw'
    have hum0 := hrm0.tw_una_max htw
    obtain ⟨htxt0, hsf0⟩ := hff.tw_ack_only htw
    have heq_end : end1.val = s'.built.plan.seq.val := by
      rw [hcur.end_val, htxt0, hsf0]; simp
    have hsq : s'.built.plan.seq.val ≤ row.incarnation.send.max.val := ready.plan_facts.seq_le_max
    refine ⟨UScalar.eq_of_val_eq (by
      dsimp only [conn.Conn.send]; rw [hcore.send_una_eq, hcur.max_val]
      have h1 : row.incarnation.send.una.val = row.incarnation.send.max.val := congrArg UScalar.val hum0
      omega), ?_⟩
    dsimp only [conn.Conn.keep_alive_owed]
    exact hpost.keep_alive_owed_no (hrm0.tw_probe_clear htw)
  case tw_retransmit_clear =>
    intro htw'
    have htw : row.state = .TimeWait := htw_iff.mp htw'
    obtain ⟨htxt0, hsf0⟩ := hff.tw_ack_only htw
    have hret0 : row.timers.retransmit = seq.FAR := hrm0.tw_retransmit_clear htw
    have heq_end : end1 = s'.built.plan.seq := UScalar.eq_of_val_eq (by
      rw [hcur.end_val, htxt0, hsf0]; simp)
    dsimp only [conn.Conn.timers] at hret0 ⊢
    exact (hpost.retransmit_kept_empty heq_end).trans hret0
  case rto_sync =>
    exact rto_sync_after_emit hrm0 hcore
  case last_send_rto =>
    exact last_send_rto_after_emit hrm0 hcore hcur ready.plan_facts.seq_le_max hseq_ge
      (le_trans f_iss_una (le_trans f_una_nxt f_nxt_max)) ready.una_max f_max_span hend_span
      hseq hdlen hsyn_bit hfin_bit
  case send_buf_bytes =>
    intro _
    have hss_eq : sendStream (entries inc2.log) = sendStream (entries inc.log) := by
      rw [hentries']; unfold sendStream; simp [List.filterMap_append]
    have hts_eq : textStart row' = textStart row := by
      unfold textStart; dsimp only [conn.Conn.send]; rw [hcore.send_una_eq, hcore.send_iss_eq]
    have hfa_eq : (match row'.send.fin with | .Sent at' => if at'.val < row'.send.una.val then 1 else 0 | _ => 0) =
        (match row.send.fin with | .Sent at' => if at'.val < row.send.una.val then 1 else 0 | _ => 0) := by
      dsimp only [conn.Conn.send]
      rw [hcore.send_una_eq, hpost.fin_eq]
      by_cases hfb : (((s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = true
      · rw [hfb]; simp only [↓reduceIte]
        have hbit0 : s'.built.plan.flags.val.testBit 0 = true := by rw [hbit0_iff]; exact hfb
        have ⟨_, _, huna_le, _, _⟩ := hfinOk hbit0
        have hat_val : (UScalar.mk (ty := .U64) (BitVec.ofNat 64 (s'.built.plan.seq.val + s'.built.plan.text.val))).val =
            s'.built.plan.seq.val + s'.built.plan.text.val := by
          change (BitVec.ofNat 64 (s'.built.plan.seq.val + s'.built.plan.text.val)).toNat = _
          rw [BitVec.toNat_ofNat]
          have hlt : s'.built.plan.seq.val + s'.built.plan.text.val < 2 ^ 64 := by
            have h64 : end1.val < 2 ^ 64 := by simpa [UScalarTy.numBits] using end1.hBounds
            have hev := hcur.end_val
            omega
          exact Nat.mod_eq_of_lt hlt
        rw [hat_val]
        have hnot_lt : ¬ (s'.built.plan.seq.val + s'.built.plan.text.val < row.incarnation.send.una.val) := by omega
        simp only [hnot_lt, ↓reduceIte]
        cases hf0 : row.incarnation.send.fin with
        | None | Queued => rfl
        | Sent at0 =>
          have hge := hff.fin_sent_at_ge hbit0 at0 hf0
          have hnot_lt0 : ¬ (at0.val < row.incarnation.send.una.val) := by omega
          simp [hnot_lt0]
      · have hff0 : (((s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = false :=
          Bool.eq_false_iff.mpr hfb
        rw [hff0]; rfl
    have h0 := hrm0.send_buf_bytes hft
    dsimp only [Fld.holds, conn.Conn.send] at h0 ⊢
    rw [hss_eq, hts_eq, hcore.send_buffer_eq, hcore.send_iss_eq, hcore.send_una_eq]
    have hfa_eq' : (match row'.incarnation.send.fin with | .Sent at' => if at'.val < row.incarnation.send.una.val then 1 else 0 | _ => 0) =
        (match row.incarnation.send.fin with | .Sent at' => if at'.val < row.incarnation.send.una.val then 1 else 0 | _ => 0) := by
      dsimp only [conn.Conn.send] at hfa_eq; rw [hcore.send_una_eq] at hfa_eq; exact hfa_eq
    rcases h0 with ⟨h0a, h0b⟩
    have hfin_eq : (match row'.incarnation.send.fin with | .Sent at' => if at'.val < row.incarnation.send.una.val then 1 else 0 | _ => 0) =
        (match row.incarnation.send.fin with | .Sent at' => if at'.val < row.incarnation.send.una.val then 1 else 0 | _ => 0) := hfa_eq'
    cases hf' : row'.incarnation.send.fin <;> cases hf : row.incarnation.send.fin <;>
      simp only [hf', hf] at hfin_eq h0a h0b ⊢
    all_goals
      try rw [hfin_eq]
      exact ⟨h0a, h0b⟩
  case recv_buf_bytes =>
    intro _ hnss'
    have hrs_eq : receivedStream (entries inc2.log) = receivedStream (entries inc.log) := by
      rw [hentries']; unfold receivedStream; simp [List.filterMap_append]
    have hrcvd : rcvdData inc.agreed (inc.proto ++ [.sent tx]) = rcvdData inc.agreed inc.proto := by
      unfold rcvdData; rw [TcpLayerTopHandshakeReclaim.withPrefix_snoc, List.map_append, List.sum_append]; simp
    have hacc : acceptedBytes inc.agreed (inc.proto ++ [.sent tx]) = acceptedBytes inc.agreed inc.proto := by
      unfold acceptedBytes; rw [TcpLayerTopHandshakeReclaim.withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hpo : peerOctets inc.agreed (inc.proto ++ [.sent tx]) = peerOctets inc.agreed inc.proto :=
      congrArg RecvOctets.stream (recvOctets_snoc_sent_of_eq inc.agreed inc.proto tx
        (emitSendLocal_receiveState_snoc inc.agreed inc.proto row s'.built.plan.seq tx hloc))
    dsimp only [Fld.holds, TcpLayerTopFrame.appendOwn_agreed, conn.Conn.recv, conn.Conn.recv_cold]
    rw [hproto', hrs_eq, hrcvd, hacc, hpo, hcore.recv_buffer_eq, hcore.recv_next_eq, hcore.recv_fin_eq, hcore.recv_irs_eq,
      hcore.recv_cold_eq]
    exact hrm0.recv_buf_bytes hft (fun h => hnss' (hss_iff.mpr h))
  case recv_early_bytes =>
    intro _ hnss'
    have hacc : acceptedBytes inc.agreed (inc.proto ++ [.sent tx]) = acceptedBytes inc.agreed inc.proto := by
      unfold acceptedBytes; rw [TcpLayerTopHandshakeReclaim.withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hro : recvOctets inc.agreed (inc.proto ++ [.sent tx]) = recvOctets inc.agreed inc.proto :=
      recvOctets_snoc_sent_of_eq inc.agreed inc.proto tx
        (emitSendLocal_receiveState_snoc inc.agreed inc.proto row s'.built.plan.seq tx hloc)
    dsimp only [Fld.holds, TcpLayerTopFrame.appendOwn_agreed, conn.Conn.recv]
    rw [hproto', hacc, hro, hcore.early_eq, hcore.recv_buffer_eq, hcore.recv_next_eq, hcore.recv_irs_eq]
    exact hrm0.recv_early_bytes hft (fun h => hnss' (hss_iff.mpr h))
  case early_above_next =>
    intro _
    dsimp only [conn.Conn.recv]
    rw [hcore.early_eq, hcore.recv_next_eq]
    exact hrm0.early_above_next hft
  case kept_fin_backed =>
    intro _ hks'
    rw [hkf] at hks'
    dsimp only [conn.Conn.recv_cold]
    rw [hcore.early_eq, hcore.recv_cold_eq]
    exact hrm0.kept_fin_backed hft hks'

end TouchedFields

/-! ## Section 5: `<SYN,ACK>` Timestamps Readback & `IncReopens` (`SynAckTsAndReopens`) -/

section SynAckTsAndReopens

/-- On any `<SYN,ACK>` segment (`SYN ≠ 0 ∧ ACK ≠ 0`), `output.Conn.options` sets
`options.timestamps.isSome` to `(match c.incarnation.agreed.stamps with | .On => true | .Off => false)`. -/
theorem options_ts_of_syn_ack {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (flags : U8) (has_text : Bool)
    (opts : fictionet_proto_tcp.segment.Summary)
    (hsyn : (flags &&& arrive.SYN) ≠ 0#u8)
    (hack : (flags &&& arrive.ACK) ≠ 0#u8)
    (h : output.Conn.options bR bM eR eM c flags has_text = ok opts) :
    opts.timestamps.isSome = (match c.incarnation.agreed.stamps with | .On => true | .Off => false) := by
  unfold output.Conn.options at h
  obtain ⟨opts0, hopts0, h⟩ := bind_ok_inv h
  have hts0 : opts0.timestamps = none := by
    unfold fictionet_proto_tcp.segment.Summary.absent at hopts0
    rw [← ok_inj hopts0]
  obtain ⟨⟨s, stamps_on⟩, hst, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair, lift, bind_ok] at h
  have hst_eq : stamps_on = (match c.incarnation.agreed.stamps with | .On => true | .Off => false) := by
    cases hc : c.incarnation.agreed.stamps <;> rw [hc] at hst <;>
      exact (Prod.mk.inj (ok_inj hst)).2.symm
  obtain ⟨b, _, h⟩ := bind_ok_inv h
  have hsyn_ne : ((flags &&& arrive.SYN) != 0#u8) = true := bne_iff_ne.mpr hsyn
  have hack_ne : decide ((flags &&& arrive.ACK) = 0#u8) = false := decide_eq_false hack
  obtain ⟨opts1, hopts1, h⟩ := bind_ok_inv h
  have hts1 : opts1.timestamps.isSome = stamps_on := by
    simp only [hsyn_ne, hack_ne, Bool.and_false, Bool.false_and, Bool.or_false] at hopts1
    cases stamps_on with
    | true =>
      simp only [↓reduceIte] at hopts1
      obtain ⟨_, _, hopts1⟩ := bind_ok_inv hopts1
      obtain ⟨_, _, hopts1⟩ := bind_ok_inv hopts1
      rw [← ok_inj hopts1]; rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hopts1
      rw [← ok_inj hopts1, hts0]; rfl
  rw [hsyn_ne] at h
  simp only [↓reduceIte, lift, bind_ok] at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  split at h
  · rw [← ok_inj h]; exact hts1.trans hst_eq
  · rw [← ok_inj h]; exact hts1.trans hst_eq

/-- On any `<SYN,ACK>`, `output.Conn.outgoing` preserves `options.timestamps.isSome = stamps_on`. -/
theorem outgoing_ts_of_syn_ack {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (pl : output.Plan) (win : U16)
    (o : fictionet_proto_tcp.segment.Outgoing)
    (hsyn : (pl.flags &&& arrive.SYN) ≠ 0#u8)
    (hack : (pl.flags &&& arrive.ACK) ≠ 0#u8)
    (h : output.Conn.outgoing bR bM eR eM c pl win = ok o) :
    o.options.timestamps.isSome = (match c.incarnation.agreed.stamps with | .On => true | .Off => false) := by
  unfold output.Conn.outgoing at h
  simp only [lift, bind_ok] at h
  obtain ⟨⟨self1, ack⟩, hs1, h1⟩ := bind_ok_inv h; simp only [uncurry_apply_pair, lift, bind_ok] at h1
  have hs1_eq : self1 = c := by
    split at hs1
    · obtain ⟨_, _, hs1⟩ := bind_ok_inv hs1; exact (Prod.mk.inj (ok_inj hs1)).1.symm
    · exact (Prod.mk.inj (ok_inj hs1)).1.symm
  subst hs1_eq
  obtain ⟨⟨e, _⟩, _, h2⟩ := bind_ok_inv h1; simp only [uncurry_apply_pair] at h2
  obtain ⟨⟨e1, _⟩, _, h3⟩ := bind_ok_inv h2; simp only [uncurry_apply_pair] at h3
  obtain ⟨⟨s, _⟩, _, h4⟩ := bind_ok_inv h3; simp only [uncurry_apply_pair] at h4
  obtain ⟨⟨_, _⟩, _, h5⟩ := bind_ok_inv h4; simp only [uncurry_apply_pair] at h5
  obtain ⟨_, _, h6⟩ := bind_ok_inv h5
  obtain ⟨opts, hopts, h7⟩ := bind_ok_inv h6
  have hts := options_ts_of_syn_ack bR bM eR eM _ pl.flags (pl.text > 0#u64) opts hsyn hack hopts
  rw [← ok_inj h7]
  exact hts

private theorem tsValues_optsOf_isEmpty (s : fictionet_proto_tcp.segment.Summary) :
    (!((TcpSegmentRfc.optsOf s).filterMap (fun | TcpOption.timestamps v e => some (v, e) | _ => none)).isEmpty) =
      s.timestamps.isSome := by
  unfold TcpSegmentRfc.optsOf
  simp only [List.filterMap_append]
  cases s.mss <;> cases s.window_scale <;> cases s.sack_permitted <;> cases s.timestamps <;>
    (split <;> simp)

/-- **Unconditional `<SYN,ACK>` Timestamps option readback** from `output.Conn.write` and `Encodes`:
for any `<SYN,ACK>` segment written by `output.Conn.write`, `(!seg.tsValues.isEmpty)` equals
`(match c.incarnation.agreed.stamps with | .On => true | .Off => false)`. -/
theorem write_syn_ack_ts_iff {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (b : output.Built) (len : Usize) (out out' : Slice U8)
    (seg : TcpProtoSpec.Segment)
    (ready : PreparedRowReady iR iM eR eM c b len)
    (hspan : TcpLayerSegmentFin.PlanTextSpan c b.plan)
    (_hbuf : ∃ st, iR.as_ref c.send_buffer.storage = ok st)
    (hwr : output.Conn.write iR iM eR eM c b out = ok (true, out'))
    (hencs : TcpProtoSpec.Encodes (rowNet c.ends.network) seg (tcpOcts out'.val))
    (hsyn_bit : seg.header.flags.syn = b.plan.flags.val.testBit 1)
    (hack_iff : seg.header.flags.ack = true ↔ (b.plan.flags &&& arrive.ACK) ≠ 0#u8)
    (hsa : seg.isSynAck = true) :
    (!seg.tsValues.isEmpty) = (match c.incarnation.agreed.stamps with | .On => true | .Off => false) := by
  have hsyn_t : seg.header.flags.syn = true := by
    unfold Segment.isSynAck at hsa; simp only [Bool.and_eq_true] at hsa; exact hsa.1
  have hack_t : seg.header.flags.ack = true := by
    unfold Segment.isSynAck at hsa; simp only [Bool.and_eq_true] at hsa; exact hsa.2
  have hb1 : b.plan.flags.val.testBit 1 = true := hsyn_bit.symm.trans hsyn_t
  have hsyn_ne : (b.plan.flags &&& arrive.SYN) ≠ 0#u8 := by
    intro h0
    have hv := congrArg UScalar.val h0; rw [UScalar.val_and] at hv
    have hs2 : arrive.SYN.val = 2 ^ 1 := by unfold arrive.SYN; decide
    rw [hs2, Nat.and_two_pow, hb1] at hv; simp at hv
  have hack_ne : (b.plan.flags &&& arrive.ACK) ≠ 0#u8 := hack_iff.mp hack_t
  have htxt_le : b.plan.text.val ≤ 65535 := by
    obtain ⟨_, htot_le, _, _, _⟩ :=
      build_header_and_len iR iM eR eM c b.plan b ready.cold_tx_sound ready.tx_ok ready.built_ok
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
  obtain ⟨w, hw, h⟩ := bind_ok_inv h
  have hsyn_cond : (b.plan.flags &&& arrive.SYN) != 0#u8 := bne_iff_ne.mpr hsyn_ne
  have hw_true : w = true := by
    unfold output.Conn.needs_full_header at hw
    simp only [lift, bind_ok] at hw
    rw [hsyn_cond, Bool.true_or] at hw
    exact (ok_inj hw).symm
  split at h
  · obtain ⟨⟨s1, back⟩, hs1, h⟩ := bind_ok_inv h
    obtain ⟨⟨s1', back'⟩, hs1', _, hs1l, hback⟩ := ok_of_spec
      (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec { «end» := b.header } out
        (by show b.header.val ≤ out.length; omega))
    rw [Slice.index_mut_SliceIndexRangeToUsizeSliceInst, hs1'] at hs1
    obtain ⟨e1, e2⟩ := Prod.mk.inj (ok_inj hs1); subst e1 e2
    obtain ⟨⟨osum, s2⟩, hbeg, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
    split at h
    · simp at h
    rename_i sum
    unfold output.Conn.begin_syn at hbeg
    obtain ⟨o, ho, hbeg⟩ := bind_ok_inv hbeg; simp only [lift, bind_ok] at hbeg
    have hts_o := outgoing_ts_of_syn_ack iR iM eR eM c b.plan b.window o hsyn_ne hack_ne ho
    have hemp : ((Std.Array.empty U8).to_slice).val = [] := by simp [Std.Array.empty]
    obtain ⟨r0, hr0, hp0⟩ := ok_of_spec (TcpSegmentRfc.begin_spec c.ends.network o
      (Std.Array.empty U8).to_slice s1' text)
    rw [hbeg] at hr0; obtain rfl := ok_inj hr0; simp only [hemp] at hp0
    obtain ⟨hhl, hs2v, hhs⟩ := hp0
    -- Reconstruct `s4` and `seg = WireRoundTrip.sent _ (segOf o [] s4.val)`
    have hs2l : s2.val.length = b.header.val := by
      rw [hs2v, TcpLayerSegmentOut.hdrR_length _ _ _ (by
        simp only [TcpSegmentRfc.HlOut, Slice.len_val] at hhl; simp only [List.length_nil]; omega)]
      exact hs1l
    have hout1_base : (back' s2).val = s2.val ++ out.val.drop b.header.val := by
      rw [hback]; unfold List.setSlice!
      simp only [List.take_zero, List.nil_append, Nat.zero_add]
      rw [show min s2.val.length (out.val.length - 0) = b.header.val by simp only [Slice.length] at hol; omega,
        List.take_of_length_le (by omega)]
    obtain ⟨⟨out1, sum1⟩, hmid, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
    have hmid_f : ∃ (s4 : Slice U8), out1.val = s2.val ++ s4.val ∧ s4.val.length = text.val ∧
        sum1 = s4.val.foldl CodecMeaning.ibyte sum := by
      split at hmid
      · obtain ⟨i2, _, hmid⟩ := bind_ok_inv hmid
        obtain ⟨⟨s3, back1⟩, hs3, hmid⟩ := bind_ok_inv hmid
        obtain ⟨⟨s3', back1'⟩, hs3', hs3v, _, hback1⟩ := ok_of_spec
          (core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut.step_spec { start := b.header }
            (back' s2) (by show b.header.val ≤ (back' s2).val.length; rw [hout1_base]; simp; omega))
        rw [Slice.index_mut_SliceIndexRangeFromUsizeSliceInst, hs3'] at hs3
        obtain ⟨e1, e2⟩ := Prod.mk.inj (ok_inj hs3); subst e1 e2
        obtain ⟨⟨sum', s6⟩, hcp, hmid⟩ := bind_ok_inv hmid; simp only [uncurry_apply_pair] at hmid
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hmid)
        have hlen3 : s3'.val.length = text.val := by
          have : s3'.val = (back' s2).val.drop b.header.val := by simpa using hs3v
          rw [this, hout1_base, List.drop_left' hs2l]; simp only [List.length_drop, Slice.length] at hol ⊢; omega
        obtain ⟨_, _, _, hlen6, hfold6⟩ :=
          TcpLayerSegmentOut.copy_text_facts iR iM eR eM c sum _ s3' sum' s6 (by show s3'.val.length + 8 ≤ Usize.max; omega) hcp
        have hlen6' : s6.val.length = text.val := hlen6.trans hlen3
        refine ⟨s6, ?_, hlen6', hfold6⟩
        rw [hback1, hout1_base]; unfold List.setSlice!; dsimp only
        rw [List.take_left' hs2l, show min s6.val.length ((s2.val ++ out.val.drop b.header.val).length - b.header.val) = text.val by
          simp only [List.length_append, List.length_drop, Slice.length] at hol ⊢; omega,
          List.take_of_length_le (by omega),
          List.drop_eq_nil_of_le (by simp only [List.length_append, List.length_drop, Slice.length] at hol ⊢; omega),
          List.append_nil]
      · rename_i hle0
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hmid)
        have ht0 : text.val = 0 := by
          have : ¬ (0 < text.val) := by simpa [TcpLayerTopTimersTickRow.uscalar_gt_iff] using hle0
          omega
        refine ⟨(Std.Array.empty U8).to_slice, ?_, by rw [hemp]; simp [ht0], by rw [hemp]; rfl⟩
        rw [hemp, List.append_nil, hout1_base, List.drop_eq_nil_of_le (by simp only [Slice.length] at hol; omega),
          List.append_nil]
    obtain ⟨s4, hout2, hs4len, hsum1⟩ := hmid_f
    obtain ⟨⟨s5, back2⟩, hs5, h⟩ := bind_ok_inv h
    obtain ⟨⟨s5', back2'⟩, hs5', hs5v, _, hback2⟩ := ok_of_spec
      (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec { «end» := b.header } out1
        (by show b.header.val ≤ out1.val.length; rw [hout2]; simp; omega))
    rw [Slice.index_mut_SliceIndexRangeToUsizeSliceInst, hs5'] at hs5
    obtain ⟨e1, e2⟩ := Prod.mk.inj (ok_inj hs5); subst e1 e2
    have hs52 : s5' = s2 := by
      apply Slice.ext; have : s5'.val = out1.val.slice 0 b.header.val := hs5v
      rw [this, hout2, List.slice]; simp only [List.drop_zero, Nat.sub_zero]; rw [List.take_left' hs2l]
    obtain ⟨s6, hs6, h⟩ := bind_ok_inv h; rw [hs52] at hs6
    have hbh_ge : 20 ≤ b.header.val := by
      have hhl0 := hhl
      simp only [TcpSegmentRfc.HlOut, Slice.len_val, Slice.length] at hhl0
      have hs1l' : s1'.val.length = b.header.val := hs1l
      rw [hs1l'] at hhl0
      omega
    have hs6l : s6.val.length = b.header.val :=
      (TcpLayerSegmentOut.seal_length _ _ _ (by show 18 ≤ s2.val.length; rw [hs2l]; omega) hs6).trans hs2l
    obtain ⟨-, rfl⟩ := Prod.mk.inj (ok_inj h)
    have hout3 : (back2' s6).val = s6.val ++ s4.val := by
      rw [hback2, hout2]; unfold List.setSlice!
      simp only [List.take_zero, List.nil_append, Nat.zero_add, List.length_append]
      rw [show min s6.val.length (s2.val.length + s4.val.length - 0) = b.header.val by omega,
        List.take_of_length_le (by omega), List.drop_left' hs2l]
    have hh3 := CodecMeaning.holds_foldl s4.val _ _ hhs; rw [← hsum1] at hh3
    obtain ⟨csum, hcsum_ok, hcsum_val⟩ := ok_of_spec (CodecMeaning.value_holds _ _ hh3)
    obtain ⟨sealed, hseal_ok, hseal_val⟩ := ok_of_spec
      (TcpSegmentRfc.put16_spec s2 16#usize csum (by show 16 + 2 ≤ s2.val.length; rw [hs2l]; omega))
    have hseal_eq : fictionet_proto_tcp.segment.seal s2 sum1 = ok sealed := by
      unfold fictionet_proto_tcp.segment.seal; rw [hcsum_ok, bind_ok]; exact hseal_ok
    rw [hs6] at hseal_eq; obtain rfl := ok_inj hseal_eq
    have hhl' := hhl; simp only [TcpSegmentRfc.HlOut, Slice.len_val] at hhl'
    obtain ⟨hs_sack, hL_opt, hlen_opt, hmax_opt⟩ := hhl'
    have hnet_eq : TcpSegmentRfc.netOf c.ends.network = rowNet c.ends.network := by cases c.ends.network <;> rfl
    have henc : tcpOcts (s6.val ++ s4.val) =
        TcpProtoSpec.WireRoundTrip.encode (rowNet c.ends.network) (TcpSegmentRfc.segOf o [] s4.val) := by
      have hx0 : TcpSegmentRfc.tb ([] : List U8) = TcpProtoSpec.WireRoundTrip.optionBytes [] := rfl
      change TcpSegmentRfc.tb (s6.val ++ s4.val) = _
      rw [← hnet_eq, hseal_val, hcsum_val, hs2v, show (16#usize : Usize).val = 16 from rfl, ← hs4len]
      unfold TcpSegmentRfc.hdrR
      exact TcpSegmentRfc.encode_eq c.ends.network o [] [] s4.val hx0 hs_sack (by simpa using hL_opt)
        s1'.length (by simpa using hlen_opt)
    have hencs_s : TcpProtoSpec.Encodes (rowNet c.ends.network)
        (TcpProtoSpec.WireRoundTrip.sent (rowNet c.ends.network) (TcpSegmentRfc.segOf o [] s4.val))
        (tcpOcts (back2' s6).val) := by
      rw [hout3, henc]
      have hal := TcpSegmentRfc.area_length o [] [] rfl hs_sack; simp only [List.append_nil, List.length_nil] at hal
      apply TcpProtoSpec.WireRoundTrip.encode_encodes
      · refine ⟨fun x hxm => by simp only [TcpSegmentRfc.segOf, List.append_nil] at hxm; exact TcpSegmentRfc.optsOf_encodable _ hs_sack x hxm,
          by simp only [TcpSegmentRfc.segOf, List.append_nil]; rw [hal]; omega⟩
      · simp only [TcpSegmentRfc.segOf, List.append_nil, TcpSegmentRfc.tb_length, TcpProtoSpec.fixedHeaderLen]
        rw [hal, hs4len, ← hnet_eq]; exact Nat.le_trans (by omega) hmax_opt
    have hseg_eq : seg = TcpProtoSpec.WireRoundTrip.sent (rowNet c.ends.network) (TcpSegmentRfc.segOf o [] s4.val) :=
      Except.ok.inj (hencs.1.symm.trans hencs_s.1)
    rw [hseg_eq]
    have hts_sent : (TcpProtoSpec.WireRoundTrip.sent (rowNet c.ends.network) (TcpSegmentRfc.segOf o [] s4.val)).tsValues =
        (TcpSegmentRfc.segOf o [] s4.val).tsValues := rfl
    rw [hts_sent]
    unfold Segment.tsValues TcpSegmentRfc.segOf
    simp only [List.append_nil]
    exact (tsValues_optsOf_isEmpty o.options).trans hts_o
  · rename_i hnot_or
    exact absurd hw_true hnot_or

/-- **`RowEmitStepResidual.syn_ack_ts` discharge**: unconditionally proves retransmitted `<SYN,ACK>`
consistency from `write_syn_ack_ts_iff` + `RowMatchesInc.agreed_sync` + `AgreedOk`, reducing
only the first passive `<SYN,ACK>` (`none` branch) to `inc.agreed.tsOk = (passiveSynOffer ... && !syn.tsValues.isEmpty)`. -/
theorem syn_ack_ts_after_emit {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn B E} {inc : Inc Msg}
    {b : output.Built} {len : Usize} {out out' : Slice U8} {seg : TcpProtoSpec.Segment}
    (ready : PreparedRowReady bR bM eR eM row b len)
    (hspan : TcpLayerSegmentFin.PlanTextSpan row b.plan)
    (hrm0 : RowMatchesInc lwB lwE l nm row inc)
    (hwr : output.Conn.write bR bM eR eM row b out = ok (true, out'))
    (hencs : TcpProtoSpec.Encodes (rowNet row.ends.network) seg (tcpOcts out'.val))
    (hsyn_bit : seg.header.flags.syn = b.plan.flags.val.testBit 1)
    (hack_iff : seg.header.flags.ack = true ↔ (b.plan.flags &&& arrive.ACK) ≠ 0#u8)
    (_hff : PlanFlagFacts row b.plan)
    (hprev_ts : ∀ first, (txs inc.proto).find? (fun u => u.seg.isSynAck) = some first →
      (!first.seg.tsValues.isEmpty) = inc.agreed.tsOk)
    (hfirst_ts : (txs inc.proto).find? (fun u => u.seg.isSynAck) = none →
      seg.isSynAck = true → (ourSyns inc.proto).any (·.isInitialSyn) = false →
      ∀ syn, peerInitialSyn inc.proto = some syn →
        inc.agreed.tsOk = (passiveSynOffer inc.agreed (entries inc.log) inc.start.isReopened && !syn.tsValues.isEmpty)) :
    seg.isSynAck = true → (ourSyns inc.proto).any (·.isInitialSyn) = false →
      ∀ syn, peerInitialSyn inc.proto = some syn →
        (!seg.tsValues.isEmpty) =
          (match (txs inc.proto).find? (fun u => u.seg.isSynAck) with
           | some first => !first.seg.tsValues.isEmpty
           | none => passiveSynOffer inc.agreed (entries inc.log) inc.start.isReopened &&
               !syn.tsValues.isEmpty) := by
  intro hsa noInitial syn hsyn_peer
  have hbuf : ∃ st, bR.as_ref row.send_buffer.storage = ok st := ⟨_, lwB.as_ref row.send_buffer.storage⟩
  have hts_row := write_syn_ack_ts_iff bR bM eR eM row b len out out' seg ready hspan hbuf
    hwr hencs hsyn_bit hack_iff hsa
  have hnss : row.state ≠ .SynSent := by
    intro hss
    have hno_ack : b.plan.flags.val.testBit 1 = true → False := by
      intro _
      have := hrm0.syn_sent_syns hss
      -- In `SynSent`, `plan` calls `plan_syn arrive.SYN` (which has ACK = false) or `plan_ack` (which has SYN = false)!
      have hps_none : peerSyn inc.proto = none := by
        have hp := hrm0.phase_eq; unfold rowPhase at hp; rw [hss] at hp
        unfold phase at hp
        cases hp0 : peerSyn inc.proto with
        | none => rfl
        | some ps =>
          rw [hp0] at hp
          simp only [Option.isSome_some, Bool.true_and, ↓reduceIte] at hp
          split at hp <;> split at hp <;> cases hp
      unfold peerInitialSyn at hsyn_peer
      unfold peerSyn at hps_none
      cases hf : (rxs inc.proto).find? (fun r => r.seg.isSyn && r.d.action == .process) with
      | none =>
        have hmem := List.mem_of_find?_eq_some (Option.map_eq_some_iff.mp hsyn_peer).choose_spec.1
        have hpred := List.find?_some (Option.map_eq_some_iff.mp hsyn_peer).choose_spec.1
        have hnone := List.find?_eq_none.mp hf _ hmem
        simp only [Bool.and_eq_true, beq_iff_eq, Segment.isInitialSyn] at hpred
        simp only [Bool.and_eq_true, beq_iff_eq, not_and] at hnone
        exact hnone hpred.1.1 hpred.2
      | some _ => rw [hf] at hps_none; cases hps_none
    exact hno_ack (hsyn_bit.symm.trans (by unfold Segment.isSynAck at hsa; exact (Bool.and_eq_true .. |>.mp hsa).1))
  have hag_ts : inc.agreed.tsOk = (match row.agreed.stamps with | .On => true | .Off => false) :=
    (hrm0.agreed_sync ready.live hnss).2.2.2.1
  rw [hts_row, ← hag_ts]
  cases hfind : (txs inc.proto).find? (fun u => u.seg.isSynAck) with
  | some first => exact (hprev_ts first hfind).symm
  | none => exact hfirst_ts hfind hsa noInitial syn hsyn_peer

/-- `IncReopens` of a record ending in `prev, inc`: the reopening of `inc` from `prev`. -/
theorem incReopens_last_pair {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret}
    {tolPpm : Nat} : ∀ (xs : List (Inc Msg)) (prev inc : Inc Msg),
    IncReopens cfgOf secret tolPpm (xs ++ [prev, inc]) → inc.start = .reopened →
    ∀ net, network prev.pair = some net →
      ReopenOkUntimed cfgOf secret net tolPpm prev.agreed prev.proto inc.agreed inc.proto
        (proj (entries (resumedOwn (([] : List (Inc Msg)).map Inc.toConn))))
  | [], _, _, h, hreop, net, hnet => h.1 hreop net hnet
  | [_], prev, inc, h, hreop, net, hnet =>
    incReopens_last_pair [] prev inc h.2 hreop net hnet
  | _ :: y :: ys, prev, inc, h, hreop, net, hnet =>
    incReopens_last_pair (y :: ys) prev inc h.2 hreop net hnet

/-- **`RowEmitStepResidual.reopens_ok` discharge**: preserves `IncReopens` across
`[.entry (.sent tx more)]` unconditionally whenever `inc.start ≠ .reopened ∧ inc.start.isResumed = false`
OR `tx.seg.isSyn = false ∨ (sndState inc.agreed inc.proto).iss.isSome = true`, isolating ONLY
`ReopenIsnOk` when `inc.start = .reopened ∧ tx.seg.isSyn = true ∧ (sndState inc.agreed inc.proto).iss = none`. -/
theorem reopens_ok_after_emit {config : memory.Config} {key : Std.Array U8 32#usize}
    {init : List (Inc Msg)} {inc : Inc Msg} {tx : Tx} {more : SendMore}
    (hre0 : IncReopens (tcpLocalConfigOf config.receive_bytes) key 0 (init ++ [inc]))
    (hlinked : Linked none ((init ++ [inc]).map Inc.toConn))
    (hpairs : PairsLinked (init ++ [inc]))
    (hpt : ∀ d ∈ init, ∀ ev ∈ d.proto, ev.time ≤ tx.t)
    (_hno_rst : tx.seg.header.flags.rst = false)
    (hvalid' : ∀ net, network inc.pair = some net →
      ValidTraceUntimed (tcpLocalConfigOf config.receive_bytes) key net 0 inc.agreed (inc.proto ++ [.sent tx]))
    (hreop_first_syn : inc.start = .reopened → tx.seg.isSyn = true →
      (sndState inc.agreed inc.proto).iss = none →
      ∀ prev, init.getLast? = some prev →
        ReopenIsnOk prev.agreed prev.proto tx.seg.header.seq) :
    IncReopens (tcpLocalConfigOf config.receive_bytes) key 0
      (init ++ [Inc.appendOwn inc [.entry (.sent tx more)]]) := by
  let inc2 := Inc.appendOwn inc [.entry (.sent tx more)]
  have hproto2 : inc2.proto = inc.proto ++ [.sent tx] := by rw [appendOwn_proto]; rfl
  by_cases hreop : inc.start = .reopened
  · by_cases hfirst : tx.seg.isSyn = true ∧ (sndState inc.agreed inc.proto).iss = none
    · -- `inc.start = .reopened` AND first `<SYN>` (`iss = none` → `some tx.seg.header.seq`)
      have haux : ∀ (xs : List (Inc Msg)),
          IncReopens (tcpLocalConfigOf config.receive_bytes) key 0 (xs ++ [inc]) →
          PairsLinked (xs ++ [inc]) →
          (∀ prev, xs.getLast? = some prev → ReopenIsnOk prev.agreed prev.proto tx.seg.header.seq) →
          IncReopens (tcpLocalConfigOf config.receive_bytes) key 0 (xs ++ [inc2]) := by
        intro xs
        induction xs with
        | nil => intro _ _ _; trivial
        | cons a rest ih =>
          intro hre_x hpl_x hri_x
          cases rest with
          | nil =>
            simp only [List.cons_append, List.nil_append, IncReopens] at hre_x ⊢
            simp only [List.cons_append, List.nil_append, PairsLinked] at hpl_x
            refine ⟨fun hst net hnet => ?_, trivial⟩
            have hpair_eq : inc.pair = a.pair := by
              rcases hpl_x.1 with h | ⟨h1 | h2, _⟩
              · exact h
              · rw [hreop] at h1; cases h1
              · rw [hreop] at h2; cases h2
            have hro := hre_x.1 hreop net hnet
            have hvc' := hvalid' net (by rw [hpair_eq]; exact hnet)
            have hlast_a : ([a] : List (Inc Msg)).getLast? = some a := rfl
            have hres0 := reopenOkUntimed_snoc_sent_opened hro hvc'
              (fun _ _ _ => hri_x a hlast_a)
            have hag2 : inc2.agreed = inc.agreed := rfl
            simpa only [hproto2, hag2, List.map_nil, resumedOwn, entries, proj, List.filterMap_nil] using hres0
          | cons b rest' =>
            simp only [List.cons_append, IncReopens] at hre_x ⊢
            simp only [List.cons_append, PairsLinked] at hpl_x
            refine ⟨fun hst net hnet => ?_, ih hre_x.2 hpl_x.2 (fun prev hp => hri_x prev (by simpa using hp))⟩
            have hown_eq : resumedOwn ((rest' ++ [inc2]).map Inc.toConn) =
                resumedOwn ((rest' ++ [inc]).map Inc.toConn) := by
              cases rest' with
              | nil =>
                simp only [List.nil_append, List.map_cons, List.map_nil, resumedOwn]
                have h1 : inc2.toConn.start = inc.start := rfl
                have h2 : inc.toConn.start = inc.start := rfl
                rw [h1, h2, hreop]; rfl
              | cons _ _ => rfl
            have := hre_x.1 hst net hnet
            rwa [hown_eq]
      exact haux init hre0 hpairs (hreop_first_syn hreop hfirst.1 hfirst.2)
    · -- `inc.start = .reopened` AND `iss` is unchanged (`syn = false ∨ iss.isSome = true`)
      have hiss_eq : (sndState inc.agreed (inc.proto ++ proj (entries ([Ev.entry (Entry.sent tx more)] : List (Ev Msg))))).iss =
          (sndState inc.agreed inc.proto).iss := by
        have hp : proj (entries ([Ev.entry (Entry.sent tx more)] : List (Ev Msg))) = [.sent tx] := rfl
        rw [hp, TcpLayerTopTimersSendRfc.sndState_snoc_sent]
        unfold sndStep; dsimp only
        split
        · rfl
        · cases hiss : (sndState inc.agreed inc.proto).iss with
          | some _ => rfl
          | none =>
            have hsf : tx.seg.isSyn = false := by
              cases hs : tx.seg.isSyn
              · rfl
              · exact absurd ⟨hs, hiss⟩ hfirst
            rw [hsf]; simp only [Bool.false_eq_true, ↓reduceIte, hiss]
      have hext_eq : TcpLayerTopDataOnTime.extendOwn inc [.entry (.sent tx more)] =
          Inc.appendOwn inc [.entry (.sent tx more)] := rfl
      rw [← hext_eq]
      exact TcpLayerTopDataGeneralGoReadsReopens.incReopens_extendOwn_live hre0 hlinked hpairs hpt
        (fun ev hev => by
          have hp : proj (entries ([Ev.entry (Entry.sent tx more)] : List (Ev Msg))) = [.sent tx] := rfl
          rw [hp, List.mem_singleton] at hev; subst hev; rfl)
        (fun z hz => by
          have hp : proj (entries ([Ev.entry (Entry.sent tx more)] : List (Ev Msg))) = [.sent tx] := rfl
          rw [hp] at hz; simp at hz)
        (fun t0 ht0 => by
          have hp : proj (entries ([Ev.entry (Entry.sent tx more)] : List (Ev Msg))) = [.sent tx] := rfl
          rw [hp] at ht0; simp at ht0)
        hiss_eq
        (fun net hnet => by rw [hext_eq, hproto2]; exact hvalid' net hnet)
  · by_cases hres : inc.start.isResumed = false
    · exact TcpLayerTopHandshakeHostReadsSwap.incReopens_replace_last
        (tcpLocalConfigOf config.receive_bytes) key 0 inc inc2 rfl hreop hres init hre0
    · -- `inc.start.isResumed = true`: handle directly via `Linked` + `PairsLinked` + `hvalid'` (never needs `hiss`)
      have hres_t : inc.start.isResumed = true := by cases h : inc.start.isResumed <;> simp_all
      cases hcs : inc.start with
      | fresh | listen | reopened => rw [hcs] at hres_t; cases hres_t
      | resumed r =>
        have haux_res : ∀ (prev : Option (Conn Msg)) (xs : List (Inc Msg)),
            IncReopens (tcpLocalConfigOf config.receive_bytes) key 0 (xs ++ [inc]) →
            Linked prev ((xs ++ [inc]).map Inc.toConn) →
            PairsLinked (xs ++ [inc]) →
            (∀ d ∈ xs, ∀ ev ∈ d.proto, ev.time ≤ tx.t) →
            IncReopens (tcpLocalConfigOf config.receive_bytes) key 0 (xs ++ [inc2]) := by
          intro prev xs
          induction xs generalizing prev with
          | nil => intro _ _ _ _; trivial
          | cons a rest ih =>
            intro hre_x hlk_x hpl_x hpt_x
            cases rest with
            | nil =>
              simp only [List.cons_append, List.nil_append, IncReopens] at hre_x ⊢
              exact ⟨fun hst => absurd hst hreop, trivial⟩
            | cons b rest' =>
              cases rest' with
              | nil =>
                simp only [List.cons_append, List.nil_append, IncReopens] at hre_x ⊢
                simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, Linked] at hlk_x
                simp only [List.cons_append, List.nil_append, PairsLinked] at hpl_x
                refine ⟨fun hst_b net hnet => ?_, ih (some a.toConn) hre_x.2 hlk_x.2 hpl_x.2
                  (fun u hu => hpt_x u (List.mem_cons_of_mem a hu))⟩
                have hro := hre_x.1 hst_b net hnet
                have hpair_ba : b.pair = a.pair := by
                  rcases hpl_x.1 with h | ⟨h1 | h2, _⟩
                  · exact h
                  · rw [hst_b] at h1; cases h1
                  · rw [hst_b] at h2; cases h2
                have hpair_cb : inc.pair = b.pair := by
                  rcases hpl_x.2.1 with h | ⟨h1 | h2, _⟩
                  · exact h
                  · rw [hcs] at h1; cases h1
                  · rw [hcs] at h2; cases h2
                have hfol_ab := hlk_x.1
                have hfol_bc := hlk_x.2.1
                have hbc_car := hfol_bc.2.2
                rw [hcs] at hbc_car
                obtain ⟨a', ha'_eq, hc_car, hc_ag, _⟩ := hbc_car
                obtain rfl : a' = a.toConn := Option.some.inj ha'_eq.symm
                have hab_car := hfol_ab.2.2
                rw [hst_b] at hab_car
                obtain ⟨x0, y0, m0, ha_last, _⟩ := hab_car
                have hvalid_c' : ValidTraceUntimed (tcpLocalConfigOf config.receive_bytes) key net 0 a.agreed
                    (a.proto.dropLast ++ proj (entries inc2.own)) := by
                  have h1 := hvalid' net (by rw [hpair_cb, hpair_ba]; exact hnet)
                  rw [hc_ag] at h1
                  have hpeq : inc.proto ++ [.sent tx] =
                      a.proto.dropLast ++ proj (entries inc2.own) := by
                    rw [← hproto2]
                    show proj (entries (inc.carried ++ (inc.own ++ [.entry (.sent tx more)]))) =
                      (proj (entries (a.carried ++ a.own))).dropLast ++ proj (entries (inc.own ++ [.entry (.sent tx more)]))
                    rw [hc_car, TcpLayerTopDataRfc.entries_append, TcpLayerTopDataRfc.proj_append,
                      TcpProtoSpec.resumeCarried_proj,
                      TcpLayerTopDataGeneralGoReadsReopens.proj_entries_dropLast_of_received ha_last]
                    rfl
                  rwa [hpeq] at h1
                obtain ⟨hva, hvb, hopen, hisn, hret, hTie⟩ := hro
                refine ⟨hva, hvb, hopen, hisn, fun hlast => ?_, hTie⟩
                refine ⟨by simpa [resumedOwn, inc2, Inc.appendOwn, hcs, Start.isResumed] using hvalid_c', ?_⟩
                intro last hgl ev hev
                have hst' : inc2.toConn.start = .resumed r := hcs
                simp only [List.map_cons, List.map_nil, resumedOwn, hst', Start.isResumed,
                  ↓reduceIte] at hev
                have hown_mem : ev ∈ proj (entries inc.own) ∨ ev = .sent tx := by
                  have h1 : proj (entries inc2.own) = proj (entries inc.own) ++ [.sent tx] := by
                    show proj (entries (inc.own ++ [.entry (.sent tx more)])) = _
                    rw [TcpLayerTopDataRfc.entries_append, TcpLayerTopDataRfc.proj_append]; rfl
                  rw [h1, List.mem_append, List.mem_singleton] at hev
                  exact hev
                rcases hown_mem with h1 | rfl
                · exact (hret hlast).2 last hgl ev
                    (by simpa [resumedOwn, hcs, Start.isResumed] using h1)
                · exact hpt_x b (List.mem_cons_of_mem a List.mem_cons_self) last
                    (List.mem_of_getLast? hgl)
              | cons c rest'' =>
                simp only [List.cons_append, IncReopens] at hre_x ⊢
                simp only [List.cons_append, List.map_cons, Linked] at hlk_x
                simp only [List.cons_append, PairsLinked] at hpl_x
                exact ⟨hre_x.1, ih (some a.toConn) hre_x.2 hlk_x.2 hpl_x.2
                  (fun u hu => hpt_x u (List.mem_cons_of_mem a hu))⟩
        exact haux_res none init hre0 hlinked hpairs hpt

end SynAckTsAndReopens

/-! ## Section 6: `ValidTraceUntimed`, `SentEndpointObl`, Minimal Residual, & Assembly (`ValidSentAndMinimalResidual`) -/

section ValidSentAndMinimalResidual

/-- **100% unconditional `IsnClockOk`** for `tcpLocalConfigOf`'s 250 counts/ms ISN clock. -/
theorem isnClockOk_tcp (rb : Usize) (key : Std.Array U8 32#usize) :
    IsnClockOk (tcpLocalConfigOf rb key).isnClock 0 := by
  refine ⟨by decide, fun t₁ t₂ h => ?_, fun t₁ t₂ h => ?_⟩
  · change 250 * t₁ < 250 * t₂; omega
  · change let counts := 250 * t₂ - 250 * t₁
      let ideal := isnCountsPerMs * (t₂ - t₁)
      counts * 1000000 ≤ ideal * 1000000 + 1000000 + 0 * ideal ∧
      ideal * 1000000 ≤ counts * 1000000 + 1000000 + 0 * ideal
    have hrate : isnCountsPerMs = 250 := rfl
    have heq : 250 * t₂ - 250 * t₁ = 250 * (t₂ - t₁) := by omega
    rw [hrate]; dsimp only; rw [heq]; omega

/-- **`RowEmitStepResidual.valid_sent` producer** via `TcpLayerTopTimersSendRfc.validTraceUntimed_snoc_sent`:
auto-discharges `ConnectionPortsOk`, `maxSndWndCap = none`, `TimesOk`, `IsnClockOk`,
`ended = false`, `pendingAbort = false`, and `¬ (lastAck ∧ ourFinAcked)`, isolating ONLY
`TsClockOk`, `IsnKeyedOk`, `ackAllowance` credit, `AgreedOk`, `TIME-WAIT` non-expiry, and `SendOk`. -/
theorem valid_sent_of_minimal {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn}
    {inc : Inc Msg} {tx : Tx} {more : SendMore}
    (hft : HasFourTuple row.state)
    (hrm0 : RowMatchesInc lwB lwE l nm row inc)
    (hvu0 : ValidTraceUntimed (tcpLocalConfigOf config.receive_bytes) key
      (rowNet row.ends.network) 0 inc.agreed inc.proto)
    (hports0 : ∀ y ∈ inc.proto.filterMap (fun e => match e with
        | .sent t => some (t.seg.header.srcPort, t.seg.header.dstPort)
        | .received r => some (r.seg.header.dstPort, r.seg.header.srcPort)
        | _ => none),
      y = (tx.seg.header.srcPort, tx.seg.header.dstPort))
    (ht : ∀ ev ∈ inc.proto, ev.time ≤ tx.t)
    (hts : (txs (inc.proto ++ [.sent tx])).any
        (fun t => t.seg.tsValues.any (fun q => !t.seg.header.flags.rst || q.1 != 0)) = true →
      TsClockOk (tcpLocalConfigOf config.receive_bytes key).clock 0
        (bytesSent (inc.proto ++ [.sent tx])) mslMs)
    (hack_allow : bareAck inc.agreed inc.proto tx.seg = true →
      windowUpdate inc.agreed inc.proto tx.seg = false →
      0 < (ackAllowance inc.agreed inc.proto).1)
    (hag' : AgreedOk (rowNet row.ends.network).version
      (tcpLocalConfigOf config.receive_bytes key).rcvShiftWanted (inc.proto ++ [.sent tx]) inc.agreed)
    (hntw : timeWait inc.agreed inc.proto = true → tx.t < twAnchor inc.agreed inc.proto + 2 * mslMs)
    (hsend : SendOk (rowNet row.ends.network) (tcpLocalConfigOf config.receive_bytes key)
      inc.agreed inc.proto tx) :
    ValidTraceUntimed (tcpLocalConfigOf config.receive_bytes) key (rowNet row.ends.network) 0
      inc.agreed (proj (entries inc.log ++ [Entry.sent tx more])) := by
  rw [TcpLayerTopHandshakeSynRecvRstObsEnd.proj_snoc_sent]
  have hnla : ¬ (lastAck inc.agreed inc.proto = true ∧ ourFinAcked inc.agreed inc.proto = true) := by
    rintro ⟨hla, hofa⟩
    obtain ⟨_, _, h1, h2⟩ := hrm0.state_sync hft
    rw [hla] at h1; rw [hofa] at h2
    cases hs : row.state <;> simp [hs] at h1 h2
  exact TcpLayerTopTimersSendRfc.validTraceUntimed_snoc_sent
    (tcpLocalConfigOf config.receive_bytes) key (rowNet row.ends.network) 0
    inc.agreed inc.proto tx hvu0 hports0
    (fun _ h => by cases h) ht hts
    (fun _ => ⟨isnClockOk_tcp config.receive_bytes key,
      TcpLayerTopTimersRowEmitActive.isnKeyedOk_tcp config.receive_bytes⟩)
    hack_allow hag' hrm0.not_ended hrm0.not_pending_abort hnla
    (fun ⟨htw, hge⟩ => absurd hge (Nat.not_le.mpr (hntw htw)))
    hsend

/-- Stream-specific `SentEndpointObl` clauses isolated when `streamSend = true`
(every non-stream send discharges 19 of 22 `SentEndpointObl` fields automatically via
`emit_sentObl_nonStream`, and even on stream sends `open_local_addr`, `open_source_sel`,
`ipFields_new`, `locAddr_new`, and `finAfter_new` are auto-discharged!). -/
structure EmitStreamOblResidual {M : Type} (net : Network) (lcfg : LocalConfig)
    (cfg : EndpointConfig) (a : Agreed) (tr : List (Entry M)) (x : Tx) (m : SendMore) : Prop where
  retxTim_new :
    let q := proj tr
    fastRetransmit a tr x = false →
    ∀ y, retransmits a q x.seg y = true →
      ((lossEpisode a tr).1.isSome = true ∧ episodeRetransmitted a tr y = false ∧
        (sackIsLost a tr y = true ∨
         (x.seg.firstDataSeq = (sndState a q).una ∧
           (3 ≤ dupAcks a tr ∨
            ∃ j r m', j < tr.length ∧ tr[j]? = some (.received r m') ∧
              (lossEpisode a (tr.take j)).1.isSome = true ∧
              acksNew a (proj (tr.take j)) r = true ∧
              (sndState a (proj (tr.take (j + 1)))).una = (sndState a q).una)))) ∨
      (∃ t0 r0, lastSend cfg.rto a tr y = some (t0, r0) ∧ (t0 : Rat) + r0 ≤ x.t ∧
        (isProbe a q x.seg = false →
          ∃ k e, k < tr.length ∧ tr[k]? = some e ∧ t0 ≤ e.time ∧
            (match e with | .timerExpired _ => True | _ => False) ∧
            ∀ j, k < j → j < tr.length → ∀ s m', tr[j]? = some (.sent s m') →
              occupies s.seg y = false ∨ streamSend a (proj (tr.take j)) s.seg = false)) ∨
      (∃ j t n, tr[j]? = some (.wire (.pathMtuReduced t n)) ∧
        inResponse tr j tr.length = true ∧
        ∃ s, lastTxOf a tr y = some s ∧ n < s.bytes.length + s.loc.ipOptionSize)
  timResend_new :
    ∀ i t, i < tr.length → tr[i]? = some (.timerExpired t) →
      earliestOutstanding a (proj (tr.take i)) ≠ none →
      let nxt₀ := (sndState a (proj (tr.take i))).nxt
      (rxs (proj (tr.take i))).any (fun r => !r.seg.sackValues.isEmpty) = true →
      (∀ k, i < k → k < tr.length → ∀ r m', tr[k]? = some (.received r m') →
        r.d.action = .process → r.seg.sackValues = []) →
      lt32 (sndState a (proj tr)).una nxt₀ = true →
      x.seg.data ≠ [] →
      retransmits a (proj tr) x.seg x.seg.firstDataSeq = true →
      ∀ z, inRange32 (sndState a (proj tr)).una
          (x.seg.firstDataSeq - (sndState a (proj tr)).una).toNat z = true →
        ∃ k y n, i < k ∧ k < tr.length ∧ tr[k]? = some (.sent y n) ∧
          streamSend a (proj (tr.take k)) y.seg = true ∧ occupies y.seg z = true
  r1_ok : R1Ok cfg a (tr ++ [Entry.sent x m])
  r2_new :
    ∀ y, occupies x.seg y = true →
      outstanding (sndState a (proj tr)) y = true →
      ∀ r2, (thresholds cfg a tr y).2 = some r2 →
        (match r2 with
         | .count n => (effectiveTransmissions a tr y).1 < n
         | .elapsed _ | .timeouts _ | .timeoutsAndElapsed _ _ | .both _ _ => reached a tr y x.t r2 = false) ∨
        probesAnswered a (proj tr) = true
  congRec_new_tim :
    ∀ i t, i < tr.length → tr[i]? = some (.timerExpired t) →
      established a (proj (tr.take i)) = true →
      (congestionNow (tr.take i)).isSome = true →
      earliestOutstanding a (proj (tr.take i)) ≠ none →
      x.seg.data ≠ [] →
      ∃ k t' c, i < k ∧ k < tr.length ∧ tr[k]? = some (.congestion t' c) ∧
        c.cwnd ≤ c.smss ∧
        (resentByTimer a (tr.take i) = false →
          c.ssthresh ≤ lossThresholdFor (cubicOn (tr.take i)) (flightSize a (proj (tr.take i))) c.smss)
  congRec_new_ack :
    ∀ i r m', i < tr.length → tr[i]? = some (.received r m') →
      acksNew a (proj (tr.take i)) r = true →
      inRecovery a (tr.take i) = true →
      (lossEpisode a (tr.take i)).1.isNone = true →
      ∀ pc, congestionNow (tr.take i) = some pc →
      x.seg.data ≠ [] →
      ∃ k t c, i < k ∧ k < tr.length ∧ tr[k]? = some (.congestion t c) ∧
        c.cwnd ≤ pc.ssthresh
  congRec_new_pmtu :
    ∀ i t limit, i < tr.length → tr[i]? = some (.wire (.pathMtuReduced t limit)) →
      ∀ pc, congestionNow (tr.take i) = some pc →
      smssCap lcfg net a (tr.take (i + 1)) < pc.smss →
      x.seg.data ≠ [] →
      ∃ k t' c, i < k ∧ k < tr.length ∧ tr[k]? = some (.congestion t' c)
  cwndBnd_new :
    let p := proj tr
    let st := sndState a p
    x.seg.data ≠ [] → established a p = true →
    ∃ c, congestionNow tr = some c ∧ x.seg.data.length ≤ c.smss ∧
      (firstDataAcked a p = false → recoveryEntered a tr = false → 0 < newOctets a p x.seg →
        let iwSegs := if synLost p then 1 else initialWindowSegments c.smss
        (((withPrefix p).filter fun q => match q.2 with
          | .sent t => established a q.1 && streamSend a q.1 t.seg && 0 < newOctets a q.1 t.seg
          | _ => false).length) < iwSegs) ∧
      let sackUsed := (rxs p).any (fun r => !r.seg.sackValues.isEmpty) || sackAgreed p
      let limited := decide (1 ≤ dupAcks a tr ∧ dupAcks a tr ≤ 2) && !inRecovery a tr &&
        (!sackUsed || newSackInfo p)
      let rwnd := ((peerAckWindow a p).map (·.2)).getD 0
      ∀ i < x.seg.data.length,
        let y := x.seg.firstDataSeq + UInt32.ofNat i
        (y - st.una).toNat < min c.cwnd rwnd ∨
        (rwnd = 0 ∧ (y - st.una).toNat = 0) ∨
        (sentBefore a p y = true ∧ OrigInWindow a p y ∧ (y - st.una).toNat < c.cwnd) ∨
        (limited = true ∧ sentBefore a p y = false ∧ (y - st.una).toNat < c.cwnd + 2 * c.smss ∧
          (y - st.una).toNat < rwnd)
  eceTim_new :
    ∀ i r m', i < tr.length → tr[i]? = some (.received r m') → r.d.action = .process →
      r.seg.header.flags.ece = true → ecnMayMark (proj (tr.take i)) = true →
      reducedThisWindow a (tr.take i) = false →
      ∀ c, congestionNow (tr.take i) = some c → c.cwnd ≤ c.smss →
      0 < newOctets a (proj tr) x.seg →
      ∃ k t, i < k ∧ k < tr.length ∧ tr[k]? = some (.timerExpired t) ∧
        (r.t : Rat) + rtoAtReaction cfg.rto a tr i ≤ (t : Rat)
  ecnResp_new :
    ∀ i r m' pc, i < tr.length → tr[i]? = some (.received r m') → r.d.action = .process →
      r.seg.header.flags.ece = true → established a (proj (tr.take i)) = true →
      ecnMayMark (proj (tr.take i)) = true → congestionNow (tr.take i) = some pc →
      reducedThisWindow a (tr.take i) = false →
      x.seg.data ≠ [] →
      ∃ k t c, i < k ∧ k < tr.length ∧ tr[k]? = some (.congestion t c) ∧
        c.cwnd ≤ (if cubicOn (tr.take i) then max (7 * flightSize a (proj (tr.take i)) / 10) c.smss
          else max (pc.cwnd / 2) c.smss) ∧
        c.ssthresh ≤ lossThresholdFor (cubicOn (tr.take i)) (flightSize a (proj (tr.take i))) c.smss
  cwndRed_new_cong :
    ∀ i t c pc, i < tr.length → tr[i]? = some (.congestion t c) →
      congestionNow (tr.take i) = some pc → c.cwnd < pc.cwnd →
      isRecoveryDeflation a (tr.take i) = false → ectEver (proj (tr.take i)) = true →
      x.seg.header.flags.syn = false → newData a (proj tr) x.seg = true →
      isProbe a (proj tr) x.seg = false →
      ∃ k t', i < k ∧ k < tr.length ∧ tr[k]? = some (.wire (.cwndReduced t'))
  cwndRed_new_tim :
    ∀ i t, i < tr.length → tr[i]? = some (.timerExpired t) →
      established a (proj (tr.take i)) = true → ectEver (proj (tr.take i)) = true →
      x.seg.header.flags.syn = false → newData a (proj tr) x.seg = true →
      isProbe a (proj tr) x.seg = false →
      ∃ k t', i < k ∧ k < tr.length ∧ tr[k]? = some (.wire (.cwndReduced t'))
  cwndRed_new_ece :
    ∀ i r m' pc, i < tr.length → tr[i]? = some (.received r m') → r.d.action = .process →
      r.seg.header.flags.ece = true → established a (proj (tr.take i)) = true →
      ecnMayMark (proj (tr.take i)) = true → ectEver (proj (tr.take i)) = true →
      congestionNow (tr.take i) = some pc →
      pc.cwnd ≤ pc.smss → reducedThisWindow a (tr.take i) = false →
      x.seg.header.flags.syn = false → newData a (proj tr) x.seg = true →
      isProbe a (proj tr) x.seg = false →
      ∃ k t', i < k ∧ k < tr.length ∧ tr[k]? = some (.wire (.cwndReduced t'))
  open_refused :
    ∀ i t l b r e, i < tr.length → tr[i]? = some (.refused t (.openActive l b r) e) →
      (b = true ∨ net.remoteInvalid = true) →
      x.seg.isInitialSyn = true →
      ∃ k t' l' b' r', k < tr.length ∧ tr[k]? = some (.user t' (.openActive l' b' r'))
  push_new :
    cfg.pushFlags = false →
    0 < newOctets a (proj tr) x.seg →
    queued a (tr ++ [Entry.sent x m]) = 0 →
    x.seg.header.flags.psh = true
  recovery_round_ok : RecoveryRoundOk a (tr ++ [Entry.sent x m]) cfg.rto
  lossRec7_ok :
    ∀ i s n ep r, (tr ++ [Entry.sent x m])[i]? = some (.sent s n) →
      streamSend a (proj ((tr ++ [Entry.sent x m]).take i)) s.seg = true →
      (lossEpisode a ((tr ++ [Entry.sent x m]).take i)).1 = some ep →
      minRttSample ((tr ++ [Entry.sent x m]).take i) = some r →
      (((List.range (tr ++ [Entry.sent x m]).length).filter fun k =>
        decide (i ≤ k) &&
        match (tr ++ [Entry.sent x m])[k]? with
        | some (Entry.sent w _) =>
            decide (w.t < s.t + r) &&
            streamSend a (proj ((tr ++ [Entry.sent x m]).take k)) w.seg &&
              decide (0 < w.seg.segLen) &&
              (lossEpisode a ((tr ++ [Entry.sent x m]).take k)).1.isSome
        | _ => false).length ≤ max (ep.segments / 2) 1)
  sendData_new :
    let p := proj tr
    ∀ i < x.seg.data.length, sentBefore a p (x.seg.firstDataSeq + UInt32.ofNat i) = false →
      (sendStream tr)[sentNew a tr + newIndex a p x.seg i]? = some (x.seg.data.getD i 0)
  first_syn_isn :
    x.seg.header.flags.syn = true → (sndState a (proj tr)).iss = none →
      x.seg.header.seq = UInt32.ofNat (lcfg.isnClock x.t +
        lcfg.isnOffset net x.seg.header.srcPort x.seg.header.dstPort)

/-- **Per-arm `SentEndpointObl` producer**:
* on non-stream sends (`streamSend = false`, covering pure ACK and keep-alive), calls
  `emit_sentObl_nonStream` directly (discharging 19/22 fields automatically);
* on stream sends (`streamSend = true`), auto-discharges `open_local_addr`, `open_source_sel`,
  `ipFields_new`, `locAddr_new`, `finAfter_new` (via `emit_finAfter_obl`), non-first-SYN
  `isn_new` (via `emit_isn_non_first_syn`), and inactive `sendUrg_new` (via
  `emit_sendUrg_of_inactive`)! -/
theorem sent_obl_of_minimal {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    {pl : output.Plan} {tx : Tx}
    (hft : HasFourTuple row.state)
    (hrm0 : RowMatchesInc lwB lwE l nm row inc)
    (hfinOk : TcpLayerSegmentFin.FinOk row pl)
    (hseq_le_max : pl.seq.val ≤ row.incarnation.send.max.val)
    (hbuf_lt : pl.flags.val.testBit 0 = true → row.send_buffer.len.val < 2147483648)
    (hnet : network inc.pair = some (rowNet row.ends.network))
    (hloc : tx.loc = emitSendLocal inc.agreed inc.proto row pl.seq tx.seg)
    (hno_rst : tx.seg.header.flags.rst = false)
    (hseq : tx.seg.header.seq = UInt32.ofNat pl.seq.val)
    (hdlen : tx.seg.data.length = pl.text.val)
    (hsyn_bit : tx.seg.header.flags.syn = pl.flags.val.testBit 1)
    (hfin_bit : tx.seg.header.flags.fin = pl.flags.val.testBit 0)
    (hR1 : R1Ok tcpEndpointConfig inc.agreed (entries inc.log))
    (hLR : LossRecoveryOk inc.agreed (entries inc.log) tcpEndpointConfig.rto)
    (hno_wild : ∀ t b r, Entry.user t (.openActive none b r) ∉ entries inc.log)
    (hroute_free : userRoute (entries inc.log) = none ∧ returnRoutes (entries inc.log) = [])
    (hloc_cons :
      (∀ i y n, i < (entries inc.log).length → (entries inc.log)[i]? = some (.sent y n) →
        n.localAddress = (rowNet row.ends.network).localAddress) ∧
      (∀ i y n, i < (entries inc.log).length → (entries inc.log)[i]? = some (.received y n) →
        n.localAddress = (rowNet row.ends.network).localAddress))
    (hfin_cursor : tx.seg.header.flags.fin = true →
      row.incarnation.send.iss.val < row.incarnation.send.una.val ∨
      (pl.text.val = 0 ∧ row.send_buffer.len.val = 0 ∧
        textStart row ≤ row.incarnation.send.max.val))
    (hka : keepAliveForm (sndState inc.agreed inc.proto) tx.seg = true →
      (keepAliveNow tcpEndpointConfig (entries inc.log)).1 = true ∧
      (∀ r, ((rxs inc.proto).filter (fun r => r.d.action == .process)).getLast? = some r →
        r.t + (keepAliveNow tcpEndpointConfig (entries inc.log)).2 ≤ tx.t) ∧
      ∀ tk, lastKeepAliveTime inc.agreed inc.proto = some tk →
        (tk : Rat) + (rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log)).rto ≤ (tx.t : Rat))
    (hwu : bareAck inc.agreed inc.proto tx.seg = true →
      windowUpdate inc.agreed inc.proto tx.seg = true →
      (ackAllowance inc.agreed inc.proto).1 = 0 →
      ∀ j t n, j < (entries inc.log).length → (entries inc.log)[j]? = some (.sent t n) →
        t.seg.header.flags.ack = true → t.seg.header.flags.syn = false →
        t.seg.header.flags.rst = false →
        (∀ k, j < k → k < (entries inc.log).length → ∀ y o, (entries inc.log)[k]? = some (.sent y o) →
          !(y.seg.header.flags.ack && !y.seg.header.flags.syn && !y.seg.header.flags.rst)) →
        (receivedStream ((entries inc.log).take j)).length < (receivedStream (entries inc.log)).length)
    (hurg_active : row.incarnation.send_cold.urgent_active = true →
      tx.seg.header.flags.rst = false → tx.seg.header.flags.syn = false →
      keepAliveForm (sndState inc.agreed inc.proto) tx.seg = false →
      ∀ iss, (sndState inc.agreed inc.proto).iss = some iss →
        match urgentEndOffset (entries inc.log) with
        | none => tx.loc.sndUp = none
        | some off =>
          let segOff := segStreamOffset inc.agreed inc.proto tx.seg.header.seq
          if ackedStreamOffset inc.agreed inc.proto < off ∧ segOff < off then
            if off - segOff < 2 ^ 31 then tx.loc.sndUp = some (iss + 1 + UInt32.ofNat off)
            else
              ∃ up, tx.loc.sndUp = some up ∧
                lt32 tx.seg.header.seq up = true ∧ 65536 ≤ (up - tx.seg.header.seq).toNat
          else tx.loc.sndUp = none)
    (hstream_obl : streamSend inc.agreed inc.proto tx.seg = true →
      EmitStreamOblResidual (rowNet row.ends.network) (tcpLocalConfigOf config.receive_bytes key)
        tcpEndpointConfig inc.agreed (entries inc.log) tx (rowSendMore row inc.pair)) :
    SentEndpointObl (rowNet row.ends.network) (tcpLocalConfigOf config.receive_bytes key)
      tcpEndpointConfig inc.agreed (entries inc.log) tx (rowSendMore row inc.pair) := by
  have hopen_loc := emit_open_local_addr row inc.pair (rowNet row.ends.network) hnet
  have hipf := emit_ipFields_of_routeFree hrm0 ⟨hroute_free.2, hroute_free.1⟩
  have hlocAddr := emit_locAddr_of_consistent row inc.pair (rowNet row.ends.network)
    (entries inc.log) hnet hloc_cons.1 hloc_cons.2
  have hurg : tx.seg.header.flags.rst = false → tx.seg.header.flags.syn = false →
      keepAliveForm (sndState inc.agreed inc.proto) tx.seg = false →
      ∀ iss, (sndState inc.agreed inc.proto).iss = some iss →
        match urgentEndOffset (entries inc.log) with
        | none => tx.loc.sndUp = none
        | some off =>
          let segOff := segStreamOffset inc.agreed inc.proto tx.seg.header.seq
          if ackedStreamOffset inc.agreed inc.proto < off ∧ segOff < off then
            if off - segOff < 2 ^ 31 then tx.loc.sndUp = some (iss + 1 + UInt32.ofNat off)
            else
              ∃ up, tx.loc.sndUp = some up ∧
                lt32 tx.seg.header.seq up = true ∧ 65536 ≤ (up - tx.seg.header.seq).toNat
          else tx.loc.sndUp = none := by
    cases hua : row.incarnation.send_cold.urgent_active
    · exact emit_sendUrg_of_inactive hft hrm0 hua hloc
    · exact hurg_active hua
  by_cases hs : streamSend inc.agreed inc.proto tx.seg = true
  · have hso := hstream_obl hs
    exact
      { retxTim_new := hso.retxTim_new
        timResend_new := hso.timResend_new
        r1_ok := hso.r1_ok
        r2_new := fun _ => hso.r2_new
        keepAlive_new := hka
        congRec_new_tim := fun i t hi ht he hc ho _ hd => hso.congRec_new_tim i t hi ht he hc ho hd
        congRec_new_ack := fun i r m' hi hr ha hir hln pc hpc _ hd => hso.congRec_new_ack i r m' hi hr ha hir hln pc hpc hd
        congRec_new_pmtu := fun i t lim hi hp pc hpc hlt _ hd => hso.congRec_new_pmtu i t lim hi hp pc hpc hlt hd
        cwndBnd_new := fun _ hd he => hso.cwndBnd_new hd he
        eceTim_new := hso.eceTim_new
        ecnResp_new := fun i r m' pc hi hr hp hece he hm hpc hnr _ hd =>
          hso.ecnResp_new i r m' pc hi hr hp hece he hm hpc hnr hd
        cwndRed_new_cong := hso.cwndRed_new_cong
        cwndRed_new_tim := hso.cwndRed_new_tim
        cwndRed_new_ece := hso.cwndRed_new_ece
        sendUrg_new := hurg
        winUpd_new := hwu
        open_local_addr := hopen_loc
        open_source_sel := emit_open_source_sel_of_no_wildcard (rowNet row.ends.network)
          (entries inc.log) tx (rowSendMore row inc.pair) hno_wild
        open_refused := hso.open_refused
        push_new := hso.push_new
        ipFields_new := hipf
        recovery_round_ok := hso.recovery_round_ok
        lossRec7_ok := hso.lossRec7_ok
        locAddr_new := hlocAddr
        sendData_new := fun _ => hso.sendData_new
        isn_new := fun hsyn hiss => hso.first_syn_isn hsyn hiss
        finAfter_new := fun hfin hrst =>
          emit_finAfter_obl hft hrm0 hfinOk hseq_le_max (hbuf_lt (hfin_bit.symm.trans hfin))
            hseq hdlen hsyn_bit hfin_bit (hfin_cursor hfin) hfin hrst }
  · have hns : streamSend inc.agreed inc.proto tx.seg = false := Bool.eq_false_iff.mpr hs
    exact emit_sentObl_nonStream (rowNet row.ends.network) (tcpLocalConfigOf config.receive_bytes key)
      tcpEndpointConfig inc.agreed (entries inc.log) tx (rowSendMore row inc.pair)
      hns hno_rst hR1 hLR hopen_loc hno_wild hipf hlocAddr hka hwu hurg

/-- `hfin_cursor` of an emitted segment with the FIN bit: either our SYN is
acknowledged, or (SND.UNA = ISS) no text is queued or planned and the text start
ISS + 1 is at or below SND.MAX. At SND.UNA = ISS the row is SYN-SENT, SYN-RECEIVED,
FIN-WAIT-1 or CLOSING (`RowsInv.syn_una_iss_sync`); SYN-SENT plans no FIN
(`PlanFlagFacts.synSent_only`); the send buffer is empty in SYN-RECEIVED (`hsr`), in
FIN-WAIT-1 (`RowMatchesInc.syn_unacked_no_text`) and in CLOSING
(`RowReads.closing_no_text`), so `FinOk` leaves no text. A queued FIN goes at
SND.NXT, past ISS (`PlanFlagFacts.fin_queued_at_next`); a sent FIN goes again at its
own position (`hres`), which is the text start (`slot_wf`); either way at or below
SND.MAX (`seq_le_max`). -/
theorem emitStep_hfin_cursor {B E : Type} {row : conn.Conn B E} {pl : output.Plan}
    (hff : PlanFlagFacts row pl)
    (hfinOk : TcpLayerSegmentFin.FinOk row pl)
    (hseq_max : pl.seq.val ≤ row.incarnation.send.max.val)
    (hiss_una : row.send.iss.val ≤ row.send.una.val)
    (huna_nxt : row.send.una.val ≤ row.send.next.val)
    (hfin_at : ∀ at' : U64, row.send.fin = conn.Fin.Sent at' →
      row.send.una.val ≤ at'.val → at'.val = textStart row + row.send_buffer.len.val)
    (hsync : row.send.una = row.send.iss →
      row.state = .SynSent ∨ row.state = .SynReceived ∨ row.state = .FinWait1 ∨
        row.state = .Closing)
    (hsr : row.state = .SynReceived → row.send.una = row.send.iss →
      pl.flags.val.testBit 0 = true → row.send_buffer.len = 0#usize)
    (hfw : row.state = .FinWait1 → row.send.una = row.send.iss →
      row.send_buffer.len = 0#usize)
    (hcl : TcpLayerTopRowReads.ClosingNoText row)
    (hres : ∀ at0, row.incarnation.send.fin = conn.Fin.Sent at0 →
      pl.flags.val.testBit 0 = true → pl.seq.val + pl.text.val = at0.val) :
    pl.flags.val.testBit 0 = true →
    row.incarnation.send.iss.val < row.incarnation.send.una.val ∨
    (pl.text.val = 0 ∧ row.send_buffer.len.val = 0 ∧
      textStart row ≤ pl.seq.val ∧ pl.seq.val ≤ row.incarnation.send.max.val) := by
  intro hbit
  by_cases hu : row.send.una = row.send.iss
  · right
    have huv : row.send.una.val = row.send.iss.val := congrArg UScalar.val hu
    have hlen : row.send_buffer.len = 0#usize := by
      rcases hsync hu with h | h | h | h
      · have h0 := (hff.synSent_only h).2.1
        rw [h0] at hbit; cases hbit
      · exact hsr h hu hbit
      · exact hfw h hu
      · exact hcl h hu
    have hlenv : row.send_buffer.len.val = 0 := by rw [hlen]; rfl
    obtain ⟨hnone, -, huna_seq, -, hpos⟩ := hfinOk hbit
    have huna_seq' : row.send.una.val ≤ pl.seq.val := huna_seq
    have htext : pl.text.val = 0 := by
      by_contra hne
      have h1 : pl.seq.val + pl.text.val ≤ row.send.una.val + row.send_buffer.len.val :=
        hpos (Nat.pos_of_ne_zero hne)
      omega
    have hiss_seq : row.send.iss.val + 1 ≤ pl.seq.val := by
      cases hf : row.incarnation.send.fin with
      | None => exact absurd hf hnone
      | Queued =>
        obtain ⟨hseq, hne⟩ := hff.fin_queued_at_next hbit hf
        have hseqv : pl.seq.val = row.send.next.val := by rw [hseq]
        have hne' : row.send.next.val ≠ row.send.iss.val := fun h =>
          hne (UScalar.eq_of_val_eq h)
        omega
      | Sent at0 =>
        have h1 := hres at0 hf hbit
        have h2 := hfin_at at0 hf (by omega)
        unfold textStart at h2
        omega
    refine ⟨htext, hlenv, ?_, hseq_max⟩
    unfold textStart
    show max row.send.una.val (row.send.iss.val + 1) ≤ pl.seq.val
    omega
  · left
    have hne : row.send.una.val ≠ row.send.iss.val := fun h => hu (UScalar.eq_of_val_eq h)
    show row.send.iss.val < row.send.una.val
    omega

/-- **Ultra-minimal per-step residual** after discharging `PlanFlagFacts`/`no_rst_bit`, `SentPost`,
`ChangedRows`, `ChangedNotBefore`, `ChangedDue`, 45/62 `RowMatchesInc` fields (via
`rowMatchesInc_frame`), `write_syn_ack_ts_iff` + retransmitted `<SYN,ACK>`, `IncReopens`
(non-reopened and non-first-SYN), `IsnClockOk`, `ValidTraceUntimed` scaffolding, and
non-stream + stream-header `SentEndpointObl` fields! -/
structure RowEmitMinimalStep {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (config : memory.Config) (key : Std.Array U8 32#usize)
    (s' s'' : Tcp M Bf Rn Rw Ow) (cs : Nat → List (Inc Msg))
    (l : List (CallsEv Msg)) (at_ : Usize) (row row' : conn.Conn Bf Rn)
    (init : List (Inc Msg)) (inc : Inc Msg)
    (hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit))
    (out' : Slice U8) (seg : TcpProtoSpec.Segment) (end1 : U64) : Prop where
  -- 1. Planner / wire bit facts not yet carried by `RowEmitInputs`:
  win_le : seg.header.flags.ack = true →
    (if seg.isSyn then seg.header.window.toNat
     else seg.header.window.toNat * 2 ^ rcvShiftNow inc.agreed inc.proto) ≤
      row'.incarnation.recv.edge.val - row.incarnation.recv.next.val
  seq_ge : row.incarnation.send.una.val ≤ s'.built.plan.seq.val ∨
    s'.built.plan.seq.val + 1 = row.incarnation.send.una.val
  sr_fin_buf : row.state = .SynReceived → row.send.una = row.send.iss →
    s'.built.plan.flags.val.testBit 0 = true → row.send_buffer.len = 0#usize
  fin_resent_at : ∀ at0, row.incarnation.send.fin = conn.Fin.Sent at0 →
    s'.built.plan.flags.val.testBit 0 = true →
    s'.built.plan.seq.val + s'.built.plan.text.val = at0.val
  early_fin_bound : row.recv_cold.early_fin = seq.FAR ∨ row.recv_cold.early_fin.val < row.recv.edge.val
  send_buf_lt : ∀ at' : U64, row.send.fin = conn.Fin.Sent at' → row.send.una.val ≤ at'.val →
    row.send_buffer.len.val < 2147483648
  -- 2. Crisp `ChangedRows` / `ChangedDue` side conditions:
  send_ceiling : row.send.max.val < end1.val →
    end1.val < seq.LIMIT.val ∧ end1.val - row.send.una.val ≤ 1073741826
  closing_no_queued : row.state = .Closing → row.send.una = row.send.iss →
    row.send.fin ≠ conn.Fin.Queued
  unacked_rx_le :
    (s'.built.plan.flags &&& arrive.ACK) ≠ 0#u8 →
    ∀ idx rx q, idx < inc.proto.length →
      inc.proto[idx]? = some (.received rx) →
      TcpProtoSpec.needsAck inc.agreed (inc.proto.take idx) rx = true →
      TcpProtoSpec.receiveArrival inc.agreed (inc.proto.take idx)
        (TcpProtoSpec.receiveState inc.agreed (inc.proto.take idx)) rx = some q →
      (∀ k t, idx < k → k < inc.proto.length → inc.proto[k]? = some (.sent t) →
        TcpProtoSpec.acksRx inc.agreed (inc.proto.take idx) rx t = false) →
      le32 q.next (UInt32.ofNat row.incarnation.recv.next.val) = true
  -- 4. First passive `<SYN,ACK>` / reopen initial `<SYN>` clauses:
  hprev_syn_ack_ts : ∀ first, (txs inc.proto).find? (fun u => u.seg.isSynAck) = some first →
    (!first.seg.tsValues.isEmpty) = inc.agreed.tsOk
  hfirst_syn_ack_ts : (txs inc.proto).find? (fun u => u.seg.isSynAck) = none →
    seg.isSynAck = true → (ourSyns inc.proto).any (·.isInitialSyn) = false →
    ∀ syn, peerInitialSyn inc.proto = some syn →
      inc.agreed.tsOk = (passiveSynOffer inc.agreed (entries inc.log) inc.start.isReopened && !syn.tsValues.isEmpty)
  -- 5. Irreducible `ValidTraceUntimed` core:
  hts_clock :
    let tx : Tx :=
      { t := s'.clock.val, seg := seg, bytes := tcpOcts out'.val,
        ect := ((hd.requested.tos.val % 4 == 2) || (hd.requested.tos.val % 4 == 1)),
        dontFragment := true, loc := emitSendLocal inc.agreed inc.proto row s'.built.plan.seq seg }
    (txs (inc.proto ++ [.sent tx])).any
      (fun t => t.seg.tsValues.any (fun q => !t.seg.header.flags.rst || q.1 != 0)) = true →
    TsClockOk (tcpLocalConfigOf config.receive_bytes key).clock 0
      (bytesSent (inc.proto ++ [.sent tx])) mslMs
  hack_allow : bareAck inc.agreed inc.proto seg = true →
    windowUpdate inc.agreed inc.proto seg = false →
    0 < (ackAllowance inc.agreed inc.proto).1
  hag' :
    let tx : Tx :=
      { t := s'.clock.val, seg := seg, bytes := tcpOcts out'.val,
        ect := ((hd.requested.tos.val % 4 == 2) || (hd.requested.tos.val % 4 == 1)),
        dontFragment := true, loc := emitSendLocal inc.agreed inc.proto row s'.built.plan.seq seg }
    AgreedOk (rowNet row.ends.network).version
      (tcpLocalConfigOf config.receive_bytes key).rcvShiftWanted (inc.proto ++ [.sent tx]) inc.agreed
  hntw : timeWait inc.agreed inc.proto = true → s'.clock.val < twAnchor inc.agreed inc.proto + 2 * mslMs
  hsend :
    let tx : Tx :=
      { t := s'.clock.val, seg := seg, bytes := tcpOcts out'.val,
        ect := ((hd.requested.tos.val % 4 == 2) || (hd.requested.tos.val % 4 == 1)),
        dontFragment := true, loc := emitSendLocal inc.agreed inc.proto row s'.built.plan.seq seg }
    SendOk (rowNet row.ends.network) (tcpLocalConfigOf config.receive_bytes key)
      inc.agreed inc.proto tx
  -- 6. Irreducible `SentEndpointObl` core (3 non-stream + stream-specific):
  hka : keepAliveForm (sndState inc.agreed inc.proto) seg = true →
    (keepAliveNow tcpEndpointConfig (entries inc.log)).1 = true ∧
    (∀ r, ((rxs inc.proto).filter (fun r => r.d.action == .process)).getLast? = some r →
      r.t + (keepAliveNow tcpEndpointConfig (entries inc.log)).2 ≤ s'.clock.val) ∧
    ∀ tk, lastKeepAliveTime inc.agreed inc.proto = some tk →
      (tk : Rat) + (rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log)).rto ≤ (s'.clock.val : Rat)
  hwu : bareAck inc.agreed inc.proto seg = true →
    windowUpdate inc.agreed inc.proto seg = true →
    (ackAllowance inc.agreed inc.proto).1 = 0 →
    ∀ j t n, j < (entries inc.log).length → (entries inc.log)[j]? = some (.sent t n) →
      t.seg.header.flags.ack = true → t.seg.header.flags.syn = false →
      t.seg.header.flags.rst = false →
      (∀ k, j < k → k < (entries inc.log).length → ∀ y o, (entries inc.log)[k]? = some (.sent y o) →
        !(y.seg.header.flags.ack && !y.seg.header.flags.syn && !y.seg.header.flags.rst)) →
      (receivedStream ((entries inc.log).take j)).length < (receivedStream (entries inc.log)).length
  hurg_active :
    let loc := emitSendLocal inc.agreed inc.proto row s'.built.plan.seq seg
    row.incarnation.send_cold.urgent_active = true →
    seg.header.flags.rst = false → seg.header.flags.syn = false →
    keepAliveForm (sndState inc.agreed inc.proto) seg = false →
    ∀ iss, (sndState inc.agreed inc.proto).iss = some iss →
      match urgentEndOffset (entries inc.log) with
      | none => loc.sndUp = none
      | some off =>
        let segOff := segStreamOffset inc.agreed inc.proto seg.header.seq
        if ackedStreamOffset inc.agreed inc.proto < off ∧ segOff < off then
          if off - segOff < 2 ^ 31 then loc.sndUp = some (iss + 1 + UInt32.ofNat off)
          else
            ∃ up, loc.sndUp = some up ∧
              lt32 seg.header.seq up = true ∧ 65536 ≤ (up - seg.header.seq).toNat
        else loc.sndUp = none
  hstream_obl :
    let tx : Tx :=
      { t := s'.clock.val, seg := seg, bytes := tcpOcts out'.val,
        ect := ((hd.requested.tos.val % 4 == 2) || (hd.requested.tos.val % 4 == 1)),
        dontFragment := true, loc := emitSendLocal inc.agreed inc.proto row s'.built.plan.seq seg }
    streamSend inc.agreed inc.proto seg = true →
    EmitStreamOblResidual (rowNet row.ends.network) (tcpLocalConfigOf config.receive_bytes key)
      tcpEndpointConfig inc.agreed (entries inc.log) tx (rowSendMore row inc.pair)
  -- 7. Irreducible `RowMatchesInc` touched fields (17 of 62; other 45 discharged via `rowMatchesInc_frame`!):
  touched_res :
    let nm := slotRecordId at_ row
    let tx : Tx :=
      { t := s'.clock.val, seg := seg, bytes := tcpOcts out'.val,
        ect := ((hd.requested.tos.val % 4 == 2) || (hd.requested.tos.val % 4 == 1)),
        dontFragment := true, loc := emitSendLocal inc.agreed inc.proto row s'.built.plan.seq seg }
    let more := rowSendMore row inc.pair
    let evs := emitCallsEvs nm inc.pair s'.clock.val tx more emitAuxNil
    let inc2 := Inc.appendOwn inc [.entry (.sent tx more)]
    EmitTouchedResidual (bufLaw laws) (runsLaw laws) (l ++ evs) nm row' inc2

/-- Host-wide minimal residual quantified over prepared row emit steps. -/
structure RowEmitMinimalResidual {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (config : memory.Config) (key : Std.Array U8 32#usize) : Prop where
  step :
    ∀ {s' s'' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
      {l : List (CallsEv Msg)} {at_ : Usize}
      {row row' : conn.Conn Bf Rn} {init : List (Inc Msg)} {inc : Inc Msg}
      {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
      {out out' : Slice U8} {seg : TcpProtoSpec.Segment} {end1 : U64},
      let nm := slotRecordId at_ row
      let net := rowNet row.ends.network
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      RowsInv mem laws config key s' cs l →
      NotBeforeInv mem laws s' cs l →
      DueInv mem laws s' cs l →
      SlotSome mem s' at_ row →
      SlotSome mem s'' at_ row' →
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s''.rows =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.count s'.rows →
      (∀ j, j ≠ at_ → mem.fictionet_corelayerRowsSelf_RowsConnInst.row s''.rows j =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows j) →
      s''.clock = s'.clock →
      s''.reports_owed = s'.reports_owed →
      s''.advice_owed = s'.advice_owed →
      PreparedRowReady mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row s'.built hd.len →
      TcpLayerSegmentFin.FinOk row s'.built.plan →
      TcpLayerSegmentFin.PlanTextSpan row s'.built.plan →
      row.now = s'.clock →
      output.Conn.write mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row s'.built out = ok (true, out') →
      output.Conn.sent mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row s'.built s'.clock = ok row' →
      SentCorePreserved row row' →
      SentCursor row s'.built.plan row' end1 →
      SentPost (bufLaw laws) row row' s'.built s'.clock end1 →
      cs nm = init ++ [inc] →
      RowMatchesInc (bufLaw laws) (runsLaw laws) l nm row inc →
      TcpProtoSpec.Encodes net seg (tcpOcts out'.val) →
      seg.header.seq = UInt32.ofNat s'.built.plan.seq.val →
      (seg.header.flags.ack = true → seg.header.ack = UInt32.ofNat row.incarnation.recv.next.val) →
      seg.data.length = s'.built.plan.text.val →
      seg.header.flags.syn = s'.built.plan.flags.val.testBit 1 →
      seg.header.flags.fin = s'.built.plan.flags.val.testBit 0 →
      (∃ h, TcpLayerTopInv.TcpTopRel mem laws config key s' l h) →
      (∃ (s0 : Tcp M Bf Rn Rw Ow) (now0 : U64),
        (tcpTakes mem).LayerInst.prepare s0 now0 = ok (some hd, s')) →
      s'.prepared = .Row at_ →
      RowEmitMinimalStep mem laws config key s' s'' cs l at_ row row' init inc hd out' seg end1

/-- **Build `RowEmitStepResidual` from `RowEmitMinimalStep`**, composing `SentPost`, `PostSlot`,
`rowMatchesInc_after_emit_of_minimal` (`rowMatchesInc_frame`), `syn_ack_ts_after_emit`,
`reopens_ok_after_emit`, `valid_sent_of_minimal`, and `sent_obl_of_minimal`! -/
theorem rowEmitStepResidual_of_minimal {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s' s'' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {at_ : Usize} {row row' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg}
    {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
    {out out' : Slice U8} {seg : TcpProtoSpec.Segment} {end1 : U64}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s' cs l)
    (hNB : NotBeforeInv mem laws s' cs l)
    (hDue : DueInv mem laws s' cs l)
    (hslot : SlotSome mem s' at_ row)
    (hslot'' : SlotSome mem s'' at_ row')
    (hclk : s''.clock = s'.clock)
    (ready : PreparedRowReady mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row s'.built hd.len)
    (hfinOk : TcpLayerSegmentFin.FinOk row s'.built.plan)
    (hspan : TcpLayerSegmentFin.PlanTextSpan row s'.built.plan)
    (hnow : row.now = s'.clock)
    (hwr : output.Conn.write mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row s'.built out = ok (true, out'))
    (hsent : output.Conn.sent mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row s'.built s'.clock = ok row')
    (hcore : SentCorePreserved row row')
    (hcur : SentCursor row s'.built.plan row' end1)
    (hpost : SentPost (bufLaw laws) row row' s'.built s'.clock end1)
    (hcs_nm : cs (slotRecordId at_ row) = init ++ [inc])
    (hrm0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    (hencs : TcpProtoSpec.Encodes (rowNet row.ends.network) seg (tcpOcts out'.val))
    (hseq : seg.header.seq = UInt32.ofNat s'.built.plan.seq.val)
    (hack : seg.header.flags.ack = true → seg.header.ack = UInt32.ofNat row.incarnation.recv.next.val)
    (hdlen : seg.data.length = s'.built.plan.text.val)
    (hsyn : seg.header.flags.syn = s'.built.plan.flags.val.testBit 1)
    (hfin : seg.header.flags.fin = s'.built.plan.flags.val.testBit 0)
    (hrelE : ∃ h, TcpLayerTopInv.TcpTopRel mem laws config key s' l h)
    (hprep : ∃ (s0 : Tcp M Bf Rn Rw Ow) (now0 : U64),
      (tcpTakes mem).LayerInst.prepare s0 now0 = ok (some hd, s'))
    (hsel : s'.prepared = .Row at_)
    (hmin : RowEmitMinimalStep mem laws config key s' s'' cs l at_ row row' init inc hd out' seg end1)
    (hreads : RowReads row inc) :
    RowEmitStepResidual mem laws config key s' s'' cs l at_ row row' init inc hd out' seg := by
  let nm := slotRecordId at_ row
  let loc := emitSendLocal inc.agreed inc.proto row s'.built.plan.seq seg
  let tx : Tx :=
    { t := s'.clock.val, seg := seg, bytes := tcpOcts out'.val,
      ect := ((hd.requested.tos.val % 4 == 2) || (hd.requested.tos.val % 4 == 1)),
      dontFragment := true, loc := loc }
  let more := rowSendMore row inc.pair
  let evs := emitCallsEvs nm inc.pair s'.clock.val tx more emitAuxNil
  let inc2 := Inc.appendOwn inc [.entry (.sent tx more)]
  have hft : HasFourTuple row.state := ready.live
  have hff : PlanFlagFacts row s'.built.plan := by
    obtain ⟨s0, now0, hp0⟩ := hprep
    exact prepare_row_flag_facts laws now0 hd at_ row hp0 hsel hslot
  obtain ⟨_, hrel⟩ := hrelE
  have hclkInv := hrel.clock_inv
  have hroute_free : userRoute (entries inc.log) = none ∧ returnRoutes (entries inc.log) = [] := by
    obtain ⟨hr1, hr2⟩ := TcpLayerTopRouteFree.routeFree_of_kept hrel.kept.below hrel.kept.above hR
      hrm0.in_names inc (by rw [hcs_nm]; simp)
    exact ⟨hr2, hr1⟩
  have hno_wild : ∀ t b r, Entry.user t (.openActive none b r) ∉ entries inc.log :=
    TcpLayerTopRouteFree.noWildOpen_of_kept hrel.kept.below hrel.kept.above hR
      hrm0.in_names inc (by rw [hcs_nm]; simp)
  have hht_le : ∀ y ∈ entries inc.log, y.time ≤ s'.clock.val :=
    TcpLayerTopDataRelOnTime.inc_entries_time_le_of_host_le hR hclkInv.host_time_le
      hrm0.in_names inc (by rw [hcs_nm]; simp)
  have hpt_init : ∀ d ∈ init, ∀ ev ∈ d.proto, ev.time ≤ s'.clock.val := fun d hdm =>
    TcpLayerTopDataRelOnTime.inc_proto_time_le_of_host_le hR hclkInv.host_time_le
      hrm0.in_names d (by rw [hcs_nm]; exact List.mem_append_left _ hdm)
  have hpair_eq := hrm0.pair_eq hft
  have hbuf : ∃ st, mem.coreconvertAsRefSelf_BufferSliceU8Inst.as_ref row.send_buffer.storage = ok st :=
    ⟨_, (bufLaw laws).as_ref row.send_buffer.storage⟩
  obtain ⟨hsrcP, hdstP, hrst_bit, hack_bit⟩ := emit_ports_from_pair mem.coreconvertAsRefSelf_BufferSliceU8Inst
    mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
    mem.coreconvertAsMutSelf_RunsSliceRunInst row s'.built hd.len out out' seg inc.pair
    ready hspan hbuf hpair_eq hwr hencs
  have hack_iff : seg.header.flags.ack = true ↔ (s'.built.plan.flags &&& arrive.ACK) ≠ 0#u8 := by
    rw [hack_bit]
    have masked :
        (s'.built.plan.flags &&& arrive.ACK).val =
          if s'.built.plan.flags.val.testBit 4 then 16 else 0 := by
      rw [UScalar.val_and, show arrive.ACK.val = 2 ^ 4 by unfold arrive.ACK; decide, Nat.and_two_pow]
      cases s'.built.plan.flags.val.testBit 4 <;> rfl
    constructor
    · intro bit zero
      have value := congrArg UScalar.val zero
      rw [masked, bit] at value
      exact (by decide : (16 : Nat) ≠ 0) value
    · intro nonzero
      cases bit : s'.built.plan.flags.val.testBit 4
      · exfalso
        apply nonzero
        apply UScalar.eq_of_val_eq
        rw [masked, bit]; rfl
      · rfl
  have hno_rst : seg.header.flags.rst = false := hrst_bit.trans hff.no_rst
  have hnet_eq : network inc.pair = some (rowNet row.ends.network) := by
    rw [← hpair_eq]
    unfold endsToPair rowNet network
    cases row.incarnation.ends.network <;> rfl
  have htr0 : EndpointTraceUntimed (tcpLocalConfigOf config.receive_bytes) key
      (rowNet row.ends.network) 0 tcpEndpointConfig inc.agreed (entries inc.log)
      inc.start.isReopened := by
    have hrec0 := hR.1 nm hrm0.in_names
    rw [hcs_nm] at hrec0
    obtain ⟨net0, hnet0, _, htr⟩ := hrec0.2.2.2.2.2.2.2.2 inc (by simp)
    obtain rfl : net0 = rowNet row.ends.network := Option.some.inj (hnet0.symm.trans hnet_eq)
    exact htr
  rcases id htr0 with
    ⟨_, _, _, _, hvu0,
     _, _, _, _, _,
     hR1, _, _, _, _,
     _, _, _, _, _,
     _, _, _, _, _,
     _, _, _, _, hLR,
     _, _, _, _, _,
     _, _, _, _, _,
     _, _, _, _, _, _, _⟩
  have hports_mem := TcpLayerTopRecoverable.hostReads_entries_ports_localAddr hR hrm0.in_names inc
    (by rw [hcs_nm]; simp)
  have hports0 : ∀ y ∈ inc.proto.filterMap (fun e => match e with
      | .sent t => some (t.seg.header.srcPort, t.seg.header.dstPort)
      | .received r => some (r.seg.header.dstPort, r.seg.header.srcPort)
      | _ => none),
      y = (seg.header.srcPort, seg.header.dstPort) := by
    intro q hq
    rw [hsrcP, hdstP]
    obtain ⟨e, he, hfe⟩ := List.mem_filterMap.mp hq
    obtain ⟨en, hen, hev⟩ := List.mem_filterMap.mp he
    cases en with
    | sent y n =>
      simp [Entry.event?] at hev; subst hev
      simp only [Option.some.injEq] at hfe
      have h1 := hports_mem.1 y n hen; rw [← hfe, h1.1, h1.2.1]
    | received y n =>
      simp [Entry.event?] at hev; subst hev
      simp only [Option.some.injEq] at hfe
      have h1 := hports_mem.2 y n hen; rw [← hfe, h1.1, h1.2.1]
    | wire w =>
      simp [Entry.event?] at hev; subst hev
      have hsh := htr0.1 (.wire w) hen
      cases w <;> simp at hsh hfe
    | user _ uc =>
      cases uc <;> simp [Entry.event?] at hev
      subst hev; simp at hfe
    | _ => simp [Entry.event?] at hev
  have hloc_eq : inc.pair.localSocket.address = (rowNet row.ends.network).localAddress := by
    rw [← hpair_eq]
    unfold endsToPair rowNet
    cases row.incarnation.ends.network <;> rfl
  have hloc_cons :
      (∀ i y n, i < (entries inc.log).length → (entries inc.log)[i]? = some (.sent y n) →
        n.localAddress = (rowNet row.ends.network).localAddress) ∧
      (∀ i y n, i < (entries inc.log).length → (entries inc.log)[i]? = some (.received y n) →
        n.localAddress = (rowNet row.ends.network).localAddress) := by
    refine ⟨fun i y n _ hi => ?_, fun i y n _ hi => ?_⟩
    · rw [← hloc_eq]; exact (hports_mem.1 y n (List.mem_of_getElem? hi)).2.2
    · rw [← hloc_eq]; exact (hports_mem.2 y n (List.mem_of_getElem? hi)).2.2
  have ht_proto : ∀ ev ∈ inc.proto, ev.time ≤ tx.t := by
    intro ev hev
    obtain ⟨e, he, hproj⟩ := List.mem_filterMap.mp hev
    have hte : ev.time = e.time := by
      cases e with
      | wire w => simp [Entry.event?] at hproj; subst hproj; rfl
      | sent x m => simp [Entry.event?] at hproj; subst hproj; rfl
      | received x m => simp [Entry.event?] at hproj; subst hproj; rfl
      | user t c =>
        cases c <;> simp [Entry.event?] at hproj
        subst hproj; rfl
      | _ => simp [Entry.event?] at hproj
    rw [hte]; exact hht_le e he
  have hvalid_sent : ValidTraceUntimed (tcpLocalConfigOf config.receive_bytes) key
      (rowNet row.ends.network) 0 inc.agreed (proj (entries inc.log ++ [Entry.sent tx more])) :=
    valid_sent_of_minimal hft hrm0 hvu0 hports0 ht_proto hmin.hts_clock
      hmin.hack_allow hmin.hag' hmin.hntw hmin.hsend
  have hvu' : ValidTraceUntimed (tcpLocalConfigOf config.receive_bytes) key
      (rowNet row.ends.network) 0 inc.agreed (inc.proto ++ [.sent tx]) := by
    change ValidTraceUntimed (tcpLocalConfigOf config.receive_bytes) key
      (rowNet row.ends.network) 0 inc.agreed (proj (entries inc.log) ++ [.sent tx])
    rw [← TcpLayerTopHandshakeSynRecvRstObsEnd.proj_snoc_sent]; exact hvalid_sent
  have hwf0 := hRows.slot_wf at_ row hslot
  have hend_span : end1.val - row.incarnation.send.una.val ≤ 1073741826 := by
    by_cases hgt : row.send.max.val < end1.val
    · exact (hmin.send_ceiling hgt).2
    · have hsp := (hwf0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft).2.2.2.2.2.1
      change row.incarnation.send.max.val - row.incarnation.send.una.val ≤ 1073741826 at hsp
      change ¬ row.incarnation.send.max.val < end1.val at hgt
      omega
  -- With the FIN bit planned the whole queue lies below the segment's end
  -- (`FinOk`), and the end is within `hend_span` of SND.UNA.
  have hbuf_fin : s'.built.plan.flags.val.testBit 0 = true →
      row.send_buffer.len.val < 2147483648 := by
    intro hbit0
    obtain ⟨-, -, -, hend_ge, -⟩ := hfinOk hbit0
    have hev := hcur.end_val
    split_ifs at hev <;> omega
  have hbuf_lt := hmin.send_buf_lt
  have hfin_cur2 : seg.header.flags.fin = true →
      row.incarnation.send.iss.val < row.incarnation.send.una.val ∨
      (s'.built.plan.text.val = 0 ∧ row.send_buffer.len.val = 0 ∧
        textStart row ≤ s'.built.plan.seq.val ∧
        s'.built.plan.seq.val ≤ row.incarnation.send.max.val) := by
    intro hf
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, w_ft⟩ := hwf0
    obtain ⟨_, f_iss_una, f_una_nxt, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, f_fin_slot, _⟩ := w_ft hft
    exact emitStep_hfin_cursor hff hfinOk ready.plan_facts.seq_le_max f_iss_una f_una_nxt
      (fun at' hf' hle => (f_fin_slot at' hf').1 hle)
      ((hRows.syn_una_iss_sync at_ row hslot hft).2) hmin.sr_fin_buf
      (fun h1 h2 => hrm0.syn_unacked_no_text hft h2 h1) hreads.closing_no_text hmin.fin_resent_at
      (hfin.symm.trans hf)
  have hfin_cursor : seg.header.flags.fin = true →
      row.incarnation.send.iss.val < row.incarnation.send.una.val ∨
      (s'.built.plan.text.val = 0 ∧ row.send_buffer.len.val = 0 ∧
        textStart row ≤ row.incarnation.send.max.val) := fun hf =>
    (hfin_cur2 hf).imp id (fun h => ⟨h.1, h.2.1, h.2.2.1.trans h.2.2.2⟩)
  have hsent_obl : SentEndpointObl (rowNet row.ends.network) (tcpLocalConfigOf config.receive_bytes key)
      tcpEndpointConfig inc.agreed (entries inc.log) tx more :=
    sent_obl_of_minimal hft hrm0 hfinOk ready.plan_facts.seq_le_max hbuf_fin hnet_eq rfl hno_rst
      hseq hdlen hsyn hfin hR1 hLR hno_wild hroute_free hloc_cons
      hfin_cursor hmin.hka hmin.hwu hmin.hurg_active hmin.hstream_obl
  have hsyn_ack_ts : seg.isSynAck = true → (ourSyns inc.proto).any (·.isInitialSyn) = false →
      ∀ syn, peerInitialSyn inc.proto = some syn →
        (!seg.tsValues.isEmpty) =
          (match (txs inc.proto).find? (fun u => u.seg.isSynAck) with
           | some first => !first.seg.tsValues.isEmpty
           | none => passiveSynOffer inc.agreed (entries inc.log) inc.start.isReopened &&
               !syn.tsValues.isEmpty) :=
    syn_ack_ts_after_emit ready hspan hrm0 hwr hencs hsyn hack_iff hff
      hmin.hprev_syn_ack_ts hmin.hfirst_syn_ack_ts
  have hrec := hR.1 nm hrm0.in_names
  rw [hcs_nm] at hrec
  have hreop_first : inc.start = .reopened → seg.isSyn = true →
      (sndState inc.agreed inc.proto).iss = none →
      ∀ prev, init.getLast? = some prev →
        ReopenIsnOk prev.agreed prev.proto seg.header.seq := by
    intro hreop hsynSeg hissNone prev hprev
    -- Our SYN is unsent in the log: SND.MAX = ISS on the row, no SYN of ours, SYN not acknowledged.
    have hmaxiss : row.send.max.val = row.send.iss.val := by
      by_cases hlt : row.send.iss.val < row.send.max.val
      · have h := (hrm0.snd_sync hft hlt).1
        rw [hissNone] at h; cases h
      · have h1 := ready.iss_una
        have h2 := ready.una_max
        omega
    have hnoSyns : ourSyns inc.proto = [] := (hrm0.unsent_syn_no_syns hft hmaxiss).1
    have hnotAcked := sndState_synAcked_false_of_ourSyns_nil inc.agreed inc.proto hnoSyns
    have hvalid0 : ValidTraceUntimed (tcpLocalConfigOf config.receive_bytes) key
        (rowNet row.ends.network) 0 inc.agreed inc.proto := htr0.2.2.2.2.1
    have hnoFin : ourFinSeq inc.proto = none := by
      cases hf : ourFinSeq inc.proto with
      | none => rfl
      | some f =>
        have h := TcpProtoSpec.SendStream.iss_isSome_of_ourFinSeq hvalid0.2.2.2.2.2.2.2.2.2.2 hf
        rw [hissNone] at h; cases h
    have hnotSync : phase inc.agreed inc.proto ≠ .synchronized := by
      intro h
      unfold phase at h
      rw [ite_eq_right (by simp [established, hnotAcked, hnoFin])] at h
      split at h
      · cases h
      · split at h <;> cases h
    -- So the row is in SYN-RECEIVED: SYN-SENT with nothing sent is phase `start`, which a
    -- reopened log never is.
    have hst : row.state = .SynReceived := by
      have hph := hrm0.phase_eq
      cases hs : row.state
      case SynReceived => rfl
      case SynSent =>
        have hstart : phase inc.agreed inc.proto = .start := by
          rw [hph]; simp [rowPhase, hs, hmaxiss]
        have hnr := TcpLayerTopTimersRowEmit.not_reopened_of_early_phase hrec
          (show (init ++ [inc])[init.length]? = some inc by simp) (Or.inl hstart)
        rw [hreop] at hnr; cases hnr
      all_goals first
        | exact absurd hft (by rw [hs]; exact id)
        | exact absurd (show phase inc.agreed inc.proto = .synchronized by
            rw [hph]; simp [rowPhase, hs]) hnotSync
    have hftw : row.reopen.from_tw = true := hrm0.syn_recv_reopened hst hreop
    have hne_cl : row.state ≠ .Closed := by rw [hst]; exact fun h => by cases h
    have hlast0 : (cs (slotRecordId at_ row)).getLast? = some inc := by rw [hcs_nm]; simp
    have hact0 : ActiveRowInc mem laws s' cs l at_ row inc := ⟨hslot, hne_cl, hlast0, hrm0⟩
    obtain ⟨-, -, sv, pre, prev', -, hcs_split, hbody, hseat⟩ :=
      hRows.reopen_saved_sync at_ row inc hact0 hftw
    have hsplit : init ++ [inc] = pre ++ [prev', inc] := hcs_nm.symm.trans hcs_split
    have hinit : init = pre ++ [prev'] := by
      have h1 : init ++ [inc] = (pre ++ [prev']) ++ [inc] := by
        rw [hsplit]; simp [List.append_assoc]
      exact List.append_inj_left' h1 rfl
    have hprev_eq : prev = prev' := by
      have h := hprev
      rw [hinit] at h
      simp at h
      exact h.symm
    subst hprev_eq
    -- The saved TIME-WAIT log: SND.NXT = the saved SND.MAX before the reopening SYN.
    unfold TcpLayerTopTimersTickSlot.ReopenBody at hbody
    dsimp only at hbody
    obtain ⟨hpair, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hpm, -, hisslt, -, -, -, -, -,
      hnxt, -⟩ := hbody
    -- The last event of that log is the reopening SYN, which leaves the send state alone.
    have hre : IncReopens (tcpLocalConfigOf config.receive_bytes) key 0 (pre ++ [prev, inc]) := by
      have h := hrec.2.2.2.1
      rw [hsplit] at h
      exact h
    have hlastPair := incReopens_last_pair pre prev inc hre hreop (rowNet row.ends.network)
      (by rw [hpair]; exact hnet_eq)
    obtain ⟨x, _, _, hlast, hxreop, _⟩ := hlastPair.2.2.1
    have hproto : prev.proto = prev.proto.dropLast ++ [.received x] := by
      obtain ⟨ys, hys⟩ := List.getLast?_eq_some_iff.mp hlast
      rw [hys]; simp
    have hnxt' : (sndState prev.agreed prev.proto).nxt = UInt32.ofNat row.reopen.prev_max.val := by
      have hsnoc : sndState prev.agreed (prev.proto.dropLast ++ [.received x]) =
          sndState prev.agreed prev.proto.dropLast := by
        rw [TcpProtoSpec.ZeroWindow.sndState_append]
        unfold sndStep
        simp [hxreop]
      rw [hproto, hsnoc, hpm]; exact hnxt
    -- The ISS was seated above the saved SND.MAX - 1 (`ReopenSeatIss`; the prepared row's SYN
    -- is not still to be seated).
    have hlt : lt32 (UInt32.ofNat ((row.reopen.prev_max.val - 1) % 4294967296))
        (UInt32.ofNat row.send.iss.val) = true := by
      unfold TcpLayerTopInv.ReopenSeatIss at hseat
      rcases hseat with ⟨hdue, hmx⟩ | hlt
      · exact (ready.syn_seated ⟨hdue, Or.inr hst, hmx⟩).elim
      · exact hlt
    have hbit : s'.built.plan.flags.val.testBit 1 = true := by
      rw [← hsyn]; exact hsynSeg
    rw [hseq, (hff.syn_at_iss hbit).1]
    exact TcpLayerTopTimersRowEmitActive.reopenIsnOk_of_reopen_seat
      (by rw [hpm]; omega) hnxt' hlt
  have hreopens : IncReopens (tcpLocalConfigOf config.receive_bytes) key 0 (init ++ [inc2]) :=
    reopens_ok_after_emit hrec.2.2.2.1 hrec.2.1 hrec.2.2.1 hpt_init hno_rst
      (fun net hnet => by rw [hnet_eq] at hnet; obtain rfl := Option.some.inj hnet; exact hvu')
      hreop_first
  have hecn : Fld.holds (bufLaw laws) (runsLaw laws) (l ++ evs) nm row' inc2 .ecn_sync := by
    obtain ⟨s0, now0, prep⟩ := hprep
    exact row_ecn_after_emit_of_prepared hRows hslot prep hsel ready hspan hfinOk hff hrm0
      hwr hsent hcore hcur hpost hencs hseq hdlen hsyn hfin hno_rst rfl htr0
      hmin.hsend hend_span hbuf_lt hmin.closing_no_queued hfin_cursor hmin.fin_resent_at
  have hsyn_sack : seg.isSyn = true → row.agreed.sack = conn.Sack.On →
      seg.hasSackPermitted = true := by
    intro hsyn_t hon
    have hbit1 : s'.built.plan.flags.val.testBit 1 = true := by
      unfold Segment.isSyn at hsyn_t
      rwa [hsyn] at hsyn_t
    have hor : s'.built.plan.flags = arrive.SYN ∨ s'.built.plan.flags = arrive.SYN ||| arrive.ACK := by
      rw [hff.syn_flags hbit1]
      cases row.incarnation.state <;> simp
    have hbits : s'.built.plan.flags.val.testBit 5 = false ∧
        s'.built.plan.flags.val.testBit 6 = false ∧ s'.built.plan.flags.val.testBit 7 = false := by
      rcases hor with e | e <;> rw [e]
      · unfold arrive.SYN; decide
      · rw [UScalar.val_or]; unfold arrive.SYN arrive.ACK; decide
    obtain ⟨_, _, hsp, _⟩ := TcpLayerTopTimersRowEmitActive.write_wire_facts _ _ _ _ row s'.built
      hd.len out out' seg ready hspan hbits.1 hbits.2.1 hbits.2.2 hwr hencs
    have hon' : row.incarnation.agreed.sack = conn.Sack.On := hon
    rw [hsp, hbit1, hon']
    simp
  have hsss : Fld.holds (bufLaw laws) (runsLaw laws) (l ++ evs) nm row' inc2 .syn_sent_syns := by
    dsimp only [Fld.holds]
    intro hss'
    have hss0 : row.state = .SynSent := by
      have h : row'.incarnation.state = .SynSent := hss'
      rcases hcore.state_step with e | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩
      · exact e.symm.trans h
      · rw [e] at h; cases h
      · rw [e] at h; cases h
      · rw [e] at h; cases h
    have hfl : s'.built.plan.flags = arrive.SYN := by
      rw [hff.syn_flags (hff.synSent_only hss0).2.2]
      have h0 : row.incarnation.state = .SynSent := hss0
      simp only [h0]
    have hb4 : s'.built.plan.flags.val.testBit 4 = false := by rw [hfl]; unfold arrive.SYN; decide
    have hb5 : s'.built.plan.flags.val.testBit 5 = false := by rw [hfl]; unfold arrive.SYN; decide
    have hb6 : s'.built.plan.flags.val.testBit 6 = false := by rw [hfl]; unfold arrive.SYN; decide
    have hb7 : s'.built.plan.flags.val.testBit 7 = false := by rw [hfl]; unfold arrive.SYN; decide
    have hoff : TcpLayerUser.connSynTimestampOffer row' = TcpLayerUser.connSynTimestampOffer row := by
      unfold TcpLayerUser.connSynTimestampOffer
      simp only [conn.Conn.send_cold, conn.Conn.offer_timestamps, hcore.send_cold_active_ts_offer_eq,
        hcore.settings_eq]
    have hempty : row.state = .SynSent → row.recv_buffer.len.val = 0 := fun hss => by
      rw [((hRows.pre_sync_clean at_ row hslot).2.2 hss).2.1]; rfl
    exact TcpLayerTopTimersRowEmitActive.syn_sent_syns_after_emit (tx := tx) (more := more)
      hrm0 hcore ready hspan hbuf hwf0.1 hempty (fun hss => (hreads.syn_sent hss).stamps_off)
      (fun _ => hb4) hsyn hack_bit hb5 hb6 hb7 hwr hencs hoff hss'
  have htext_acked : 0 < s'.built.plan.text.val →
      row.incarnation.send.iss.val < row.incarnation.send.una.val := by
    intro hpos
    obtain ⟨_, f_iss_una, _⟩ := hwf0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft
    dsimp only [conn.Conn.send] at f_iss_una
    by_contra hle
    have hu : row.send.una = row.send.iss := UScalar.eq_of_val_eq (by
      show row.incarnation.send.una.val = row.incarnation.send.iss.val
      omega)
    obtain ⟨hsu, hse, _⟩ := hspan hpos
    have hlen0 : row.send_buffer.len.val = 0 := by
      rcases (hRows.syn_una_iss_sync at_ row hslot hft).2 hu with h | h | h | h
      · have h0 := (hff.synSent_only h).1
        rw [h0] at hpos
        simp at hpos
      · have h0 := hff.synRecv_no_text h
        rw [h0] at hpos
        simp at hpos
      · rw [hrm0.syn_unacked_no_text hft hu h]; rfl
      · rw [hreads.closing_no_text h hu]; rfl
    omega
  have hfw2 : row.state = .FinWait2 →
      ∃ at' : U64, row.send.fin = .Sent at' ∧ at'.val < row.send.una.val := fun h =>
    (TcpLayerTopDataGeneralGoTakesText.finWait2_una_eq_max hR hRows hslot hcs_nm hrm0 h).2.2
  have hrm' : RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ evs) nm row' inc2 :=
    rowMatchesInc_after_emit_of_minimal hRows hslot ready hfinOk hnow hsent hcore hcur hpost
      hff hrm0 rfl rfl hno_rst hseq hdlen hsyn hfin hack_iff hack hmin.win_le
      hmin.seq_ge hend_span hmin.sr_fin_buf hmin.fin_resent_at hmin.early_fin_bound
      htr0 hht_le hvu' hsent_obl hsyn_ack_ts
      (TcpLayerTopTimersRowEmit.openedActively_of_initial_send hrm0 ready.live hrec
        (show (init ++ [inc])[init.length]? = some inc by simp) hvalid_sent)
      (write_syn_ack_ts_iff _ _ _ _ row s'.built hd.len out out' seg ready hspan hbuf hwr hencs hsyn
        hack_iff) hecn hsyn_sack hsss hspan htext_acked hfin_cur2 hfw2 hreads.recv_fin_state hmin.touched_res
  exact
    { no_rst_bit := hff.no_rst
      valid_sent := hvalid_sent
      sent_obl := hsent_obl
      syn_ack_ts := hsyn_ack_ts
      reopens_ok := hreopens
      touched_holds := fun f _ => TcpLayerTopFrame.rowMatchesInc_field hrm' f
      post_slot := fun hrm_in =>
        post_slot_after_emit hRows hNB hDue hslot hslot'' hclk
          (hclkInv.row_ecn_hold_clock at_ row hslot) ready hfinOk hspan hnow hsent
          hcore hcur hpost hff hcs_nm hrm0 hrm_in hno_rst hack_iff.mpr hack
          hmin.send_ceiling hmin.closing_no_queued hmin.unacked_rx_le }

/-- **Build `RowEmitStepResidual` from `RowEmitMinimalResidual`** for one prepared row emit
(producing `SentCursor` via `sent_cursor` and `SentPost` via `sent_post_spec`), given the row's
`RowReads` (from `RowsInvPlus`). -/
theorem rowEmitStep_of_minimal {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    (res : RowEmitMinimalResidual mem laws config key)
    {s' s'' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {at_ : Usize} {row row' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg}
    {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
    {out out' : Slice U8} {seg : TcpProtoSpec.Segment}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s' cs l)
    (hNB : NotBeforeInv mem laws s' cs l)
    (hDue : DueInv mem laws s' cs l)
    (hslot : SlotSome mem s' at_ row)
    (hslot'' : SlotSome mem s'' at_ row')
    (hcnt : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s''.rows =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s'.rows)
    (hother : ∀ j, j ≠ at_ → mem.fictionet_corelayerRowsSelf_RowsConnInst.row s''.rows j =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows j)
    (hclk : s''.clock = s'.clock)
    (hro : s''.reports_owed = s'.reports_owed)
    (hao : s''.advice_owed = s'.advice_owed)
    (ready : PreparedRowReady mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row s'.built hd.len)
    (hfinOk : TcpLayerSegmentFin.FinOk row s'.built.plan)
    (hspan : TcpLayerSegmentFin.PlanTextSpan row s'.built.plan)
    (hnow : row.now = s'.clock)
    (hwr : output.Conn.write mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row s'.built out = ok (true, out'))
    (hsent : output.Conn.sent mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row s'.built s'.clock = ok row')
    (hcore : SentCorePreserved row row')
    (hcs_nm : cs (slotRecordId at_ row) = init ++ [inc])
    (hrm0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    (hencs : TcpProtoSpec.Encodes (rowNet row.ends.network) seg (tcpOcts out'.val))
    (hseq : seg.header.seq = UInt32.ofNat s'.built.plan.seq.val)
    (hack : seg.header.flags.ack = true → seg.header.ack = UInt32.ofNat row.incarnation.recv.next.val)
    (hdlen : seg.data.length = s'.built.plan.text.val)
    (hsyn : seg.header.flags.syn = s'.built.plan.flags.val.testBit 1)
    (hfin : seg.header.flags.fin = s'.built.plan.flags.val.testBit 0)
    (hrelE : ∃ h, TcpLayerTopInv.TcpTopRel mem laws config key s' l h)
    (hprep : ∃ (s0 : Tcp M Bf Rn Rw Ow) (now0 : U64),
      (tcpTakes mem).LayerInst.prepare s0 now0 = ok (some hd, s'))
    (hsel : s'.prepared = .Row at_)
    (hreads : RowReads row inc) :
    RowEmitStepResidual mem laws config key s' s'' cs l at_ row row' init inc hd out' seg := by
  have hft : HasFourTuple row.state := ready.live
  have hwf0 := hRows.slot_wf at_ row hslot
  obtain ⟨w_rb, _, _, _, _, _, _, _, _, _, _, _, _, _, _, w_ft0⟩ := hwf0
  obtain ⟨_, _, _, _, _, _, _, _, _, f_rsh, _, _, f_nxt_ed, f_ed_1g, f_ed_sh, f_ed_lim,
    _, _, _, _, _, _, _, _, _, _, _, f_ed_rm, _, _, _, _, _⟩ := w_ft0 hft
  have hka_off : row.settings.keep_alive_ms = seq.FAR → row.incarnation.keep_alive_owed = conn.KeepAlive.No :=
    (hNB.idle_deadlines_exact at_ row hslot).2.1
  obtain ⟨end1, hcur, hpost⟩ := sent_post_spec (bufLaw laws) (runsLaw laws) row row' s'.built hd.len s'.clock
    ready (hRows.cold_mask_sound at_ row hslot) w_rb f_rsh f_ed_rm f_ed_1g f_ed_sh
    f_nxt_ed f_ed_lim hka_off hspan hsent
  have hmin := res.step hR hRows hNB hDue hslot hslot'' hcnt hother hclk hro hao
    ready hfinOk hspan hnow hwr hsent hcore hcur hpost hcs_nm hrm0 hencs hseq hack hdlen hsyn hfin hrelE hprep hsel
  exact rowEmitStepResidual_of_minimal hR hRows hNB hDue hslot hslot'' hclk ready hfinOk hspan
    hnow hwr hsent hcore hcur hpost hcs_nm hrm0 hencs hseq hack hdlen hsyn hfin hrelE hprep hsel hmin
    hreads

/-- **`RecordsInv` (`RowsInvPlus`) preservation across `Layer.emit`**, automatically discharging
`path_mss_eq`, `congestion.mss` preservation (`SentPost`), `RowPathCong`, `RowSackCong`, and
`ReopenKept` (`reopenKept_after_emit`). -/
theorem recordsInv_after_emit_of_sent {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {s' s'' : Tcp M Bf Rn Rw Ow} {cs cs' : Nat → List (Inc Msg)}
    {l evs : List (CallsEv Msg)} {tq : Nat} {at_ : Usize}
    {row row' : conn.Conn Bf Rn} {init : List (Inc Msg)} {inc : Inc Msg}
    {b : output.Built} {now end1 : U64} {tx : Tx} {more : SendMore}
    (H : SlotStep mem laws s' s'' cs cs' l evs tq at_ row row' init inc
      (Inc.appendOwn inc [.entry (.sent tx more)]))
    (hold : RecordsInv laws s' cs)
    (hcore : SentCorePreserved row row')
    (hpost : SentPost (bufLaw laws) row row' b now end1)
    (hmax : row.send.max.val ≤ row'.send.max.val)
    (hrec_new : RowRecovery row inc →
      TcpLayerTopRowRecovery.KarnAfter row' (Inc.appendOwn inc [.entry (.sent tx more)]) →
      RowRecovery row' (Inc.appendOwn inc [.entry (.sent tx more)]))
    (hstate : row'.state = row.state) (seq : Nat)
    (hkarn : (seq < row.send.max.val ∧ row'.karn.active = false) ∨
      (row.send.max.val ≤ seq ∧ (row'.karn = row.karn ∨ row.karn.active = false)))
    (hmarkEnd : row.karn.active = true → row.karn.seq.val ≤ row.send.max.val)
    (hnewMark : row.karn.active = false → row'.karn.active = true →
      row.send.max.val ≤ row'.karn.seq.val - 1 ∧ row'.karn.seq.val - 1 < row'.send.max.val)
    (hfresh : ∀ k z mz, k < (entries inc.log).length → (entries inc.log)[k]? = some (.sent z mz) →
      ∀ y : Nat, row.send.max.val ≤ y → y < row'.send.max.val →
        occupies z.seg (UInt32.ofNat y) = false)
    (hnewOnly : row.send.max.val ≤ seq → ∀ y : Nat, row'.send.una.val ≤ y → y < row'.send.max.val →
      occupies tx.seg (UInt32.ofNat y) = true → seq ≤ y)
    (hrd_new : RowReads row inc →
      RowReads row' (Inc.appendOwn inc [.entry (.sent tx more)])) :
    RecordsInv laws s'' cs' :=
  recordsInv_after_emit H hold hcore hmax hpost.path_mss_eq
    (congrArg congestion.Congestion.mss hpost.congestion_eq)
    hrec_new hstate seq hkarn hmarkEnd hnewMark hfresh hnewOnly hrd_new
    (reopenKept_after_emit hcore hpost)

end ValidSentAndMinimalResidual

#print axioms plan_ack_no_rst_bit
#print axioms plan_ack_flag_facts
#print axioms emit_win_le_nonSyn
#print axioms emit_crossingSyns_of_snoc
#print axioms plan_flag_facts
#print axioms plan_no_rst_bit
#print axioms plan_row_flag_facts
#print axioms plan_row_no_rst_bit
#print axioms prepare_row_flag_facts
#print axioms finAcked_cannot_arm
#print axioms prepare_row_no_rst_bit
#print axioms ready_text_no_rst_bit
#print axioms sent_post_spec
#print axioms changedRows_after_emit
#print axioms changedNotBefore_after_emit
#print axioms changedDue_after_emit
#print axioms post_slot_after_emit
#print axioms emitRealChangedParts_same
#print axioms emit_obs_kept_all
#print axioms rtoAfter_snoc_sent
#print axioms lastSend_snoc_sent
#print axioms ackedStreamOffset_snoc_sent
#print axioms reopenKept_after_emit
#print axioms rto_sync_after_emit
#print axioms last_send_rto_after_emit
#print axioms finSent_lt_max
#print axioms prepare_row_tx_tos
#print axioms prepare_row_tx_ect
#print axioms rcv_sync_after_emit
#print axioms rowMatchesInc_after_emit_of_minimal
#print axioms options_ts_of_syn_ack
#print axioms outgoing_ts_of_syn_ack
#print axioms write_syn_ack_ts_iff
#print axioms syn_ack_ts_after_emit
#print axioms reopens_ok_after_emit
#print axioms isnClockOk_tcp
#print axioms valid_sent_of_minimal
#print axioms sent_obl_of_minimal
#print axioms rowEmitStepResidual_of_minimal
#print axioms rowEmitStep_of_minimal
#print axioms recordsInv_after_emit_of_sent

end TcpLayerTopTimersRowEmitResidual
