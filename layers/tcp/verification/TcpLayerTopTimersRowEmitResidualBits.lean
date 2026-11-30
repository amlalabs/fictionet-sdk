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

/-! # TcpLayerTopTimersRowEmitResidual: PlanFlagFacts and the flag-bit lemmas -/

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

theorem fin_goes_sent_le {B E : Type}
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

theorem ack_bit1_false : arrive.ACK.val.testBit 1 = false := by
  unfold arrive.ACK; decide

theorem psh_bit1_false : arrive.PSH.val.testBit 1 = false := by
  unfold arrive.PSH; decide

theorem fin_bit1_false : arrive.FIN.val.testBit 1 = false := by
  unfold arrive.FIN; decide

theorem syn_bit0_false : arrive.SYN.val.testBit 0 = false := by
  unfold arrive.SYN; decide

theorem ack_bit0_false : arrive.ACK.val.testBit 0 = false := by
  unfold arrive.ACK; decide

theorem psh_bit0_false : arrive.PSH.val.testBit 0 = false := by
  unfold arrive.PSH; decide

theorem or_bit_false {a b : U8} {k : Nat} (ha : a.val.testBit k = false)
    (hb : b.val.testBit k = false) : (a ||| b).val.testBit k = false := by
  rw [UScalar.val_or, Nat.testBit_or, ha, hb]; rfl

theorem ack_bit4_true : arrive.ACK.val.testBit 4 = true := by
  unfold arrive.ACK; decide

theorem syn_bit1_true : arrive.SYN.val.testBit 1 = true := by
  unfold arrive.SYN; decide

theorem fin_ack_bit4_true : (arrive.FIN ||| arrive.ACK).val.testBit 4 = true := by
  unfold arrive.FIN arrive.ACK; decide

theorem syn_ack_bit4_true : (arrive.SYN ||| arrive.ACK).val.testBit 4 = true := by
  unfold arrive.SYN arrive.ACK; decide

theorem or_bit_true_left {a b : U8} {k : Nat} (ha : a.val.testBit k = true) :
    (a ||| b).val.testBit k = true := by
  rw [UScalar.val_or, Nat.testBit_or, ha]; rfl

theorem ack_no_syn_fin : (arrive.ACK &&& (arrive.SYN ||| arrive.FIN)) = 0#u8 := by
  unfold arrive.ACK arrive.SYN arrive.FIN; decide

theorem syn_bit2_false : arrive.SYN.val.testBit 2 = false := by
  unfold arrive.SYN; decide

theorem ack_bit2_false : arrive.ACK.val.testBit 2 = false := by
  unfold arrive.ACK; decide

theorem psh_bit2_false : arrive.PSH.val.testBit 2 = false := by
  unfold arrive.PSH; decide

theorem fin_bit2_false : arrive.FIN.val.testBit 2 = false := by
  unfold arrive.FIN; decide

theorem or_bit2_false {a b : U8} (ha : a.val.testBit 2 = false)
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

end PlanNoRst

#print axioms plan_ack_no_rst_bit

end TcpLayerTopTimersRowEmitResidual
