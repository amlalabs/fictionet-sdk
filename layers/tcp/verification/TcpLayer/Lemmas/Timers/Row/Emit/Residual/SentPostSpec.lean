import TcpLayer.Lemmas.Timers.Row.Emit.Inputs
import TcpLayer.Lemmas.Data.General.Go.Reads.Reopens
import TcpLayer.Lemmas.Data.Send
import TcpLayer.Lemmas.Handshake.Host.ReadsSwap
import TcpLayer.Lemmas.Timers.Emit.Row
import TcpLayer.Lemmas.Handshake.Conn.Specs
import TcpLayer.Lemmas.Handshake.Conn.Ops
import TcpLayer.Lemmas.Handshake.SynRecv.Rst.Obs
import TcpLayer.Lemmas.Handshake.SynRecv.Crossing.Agreed
import TcpLayer.Lemmas.Handshake.SynRecv.Rst.Obs.End
import TcpLayer.Lemmas.Handshake.SynRecv.Rst.Trace
import TcpLayer.Lemmas.Handshake.SynSent.Drop.Row
import TcpLayer.Lemmas.Timers.Tick.Shared
import TcpLayer.Lemmas.Timers.Row.Emit.Active
import TcpLayer.Lemmas.Row.PeerFinSynAcked
import TcpProtoSpec.Progress
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.Bits
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Cursor
/-! # TcpLayerTopTimersRowEmitResidual: SentPost, the extended post-state of output.Conn.sent, and sent_post_spec (one module: the spec restates SentPost's matches) -/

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
open TcpLayerTopTimersBurstSent (SentTup tupToConn sentTupChanged)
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

/-! ## Section 2: Extended `output.Conn.sent` Post-State Specification (`SentPostSpec`) -/

section SentPostSpec

open Classical in
noncomputable def sentCwrAfter {B E : Type} (row : conn.Conn B E) (plan : output.Plan) (prevMax : U64) : Bool :=
  if row.incarnation.ecn.cwr_owed = true ∧ row.incarnation.agreed.ecn = conn.Ecn.On ∧
    (plan.flags &&& arrive.SYN) = 0#u8 ∧ 0 < plan.text.val ∧
    prevMax.val < min (plan.seq.val + plan.text.val) seq.FAR.val ∧
    0 < row.incarnation.send.window.val
  then false
  else row.incarnation.ecn.cwr_owed

/-- The Timestamps byte count of `sent` (RFC 7323 section 5.4): with Timestamps on, the text
of `pl` is counted in the millisecond `now`; otherwise the count is kept. -/
def TsSent {B E : Type} (pl : output.Plan) (now : U64) (x y : conn.Conn B E) : Prop :=
  (x.incarnation.agreed.stamps = conn.Stamps.On → 0 < pl.text.val →
    (x.incarnation.send_cold.ts_bytes_at.val < now.val →
      y.incarnation.send_cold.ts_bytes_at = now ∧
      y.incarnation.send_cold.ts_bytes = UScalar.cast .U32 pl.text) ∧
    (now.val ≤ x.incarnation.send_cold.ts_bytes_at.val →
      y.incarnation.send_cold.ts_bytes_at = x.incarnation.send_cold.ts_bytes_at ∧
      y.incarnation.send_cold.ts_bytes =
        core.num.U32.saturating_add x.incarnation.send_cold.ts_bytes (UScalar.cast .U32 pl.text))) ∧
  (x.incarnation.agreed.stamps = conn.Stamps.Off ∨ pl.text = 0#u64 →
    y.incarnation.send_cold.ts_bytes = x.incarnation.send_cold.ts_bytes ∧
    y.incarnation.send_cold.ts_bytes_at = x.incarnation.send_cold.ts_bytes_at)

/-- `TsSent` reads only the stamps and byte count of its first row and the byte count of its second. -/
theorem tsSent_congr {B E : Type} {pl : output.Plan} {now : U64} {x y x' y' : conn.Conn B E}
    (h : TsSent pl now x y) (hst : x'.incarnation.agreed.stamps = x.incarnation.agreed.stamps)
    (hb : x'.incarnation.send_cold.ts_bytes = x.incarnation.send_cold.ts_bytes)
    (ha : x'.incarnation.send_cold.ts_bytes_at = x.incarnation.send_cold.ts_bytes_at)
    (hb' : y'.incarnation.send_cold.ts_bytes = y.incarnation.send_cold.ts_bytes)
    (ha' : y'.incarnation.send_cold.ts_bytes_at = y.incarnation.send_cold.ts_bytes_at) :
    TsSent pl now x' y' := by
  unfold TsSent at h ⊢
  rw [hst, hb, ha, hb', ha']
  exact h

/-- With no text, `TsSent` keeps the count. -/
theorem tsSent_text0 {B E : Type} {pl : output.Plan} {now : U64} {x y : conn.Conn B E}
    (h0 : pl.text = 0#u64) (hb : y.incarnation.send_cold.ts_bytes = x.incarnation.send_cold.ts_bytes)
    (ha : y.incarnation.send_cold.ts_bytes_at = x.incarnation.send_cold.ts_bytes_at) :
    TsSent pl now x y :=
  ⟨fun _ hp => by rw [h0] at hp; exact absurd hp (by decide), fun _ => ⟨hb, ha⟩⟩

/-- The zero-window probe mark of `sent` (RFC 9293 section 3.8.6.1, `sent_zwp`): a segment with
text and no SYN sent into a zero send window sets `probe_answered` to `No` (outside SYN-SENT,
where `COLD_TX` is set); any other segment keeps it. -/
def ProbeSent {B E : Type} (pl : output.Plan) (x y : conn.Conn B E) : Prop :=
  (¬ (x.incarnation.send.window = 0#u64 ∧ (pl.flags &&& arrive.SYN) = 0#u8 ∧ 0 < pl.text.val) →
    y.incarnation.probe_answered = x.incarnation.probe_answered) ∧
  (x.incarnation.send.window = 0#u64 →
    (match x.incarnation.state with | .Closed | .Listen | .SynSent => false | _ => true) = true →
    (pl.flags &&& arrive.SYN) = 0#u8 → 0 < pl.text.val →
    y.incarnation.probe_answered = conn.Answered.No)

/-- `ProbeSent` reads the window, state and mark of its first row and the mark of its second. -/
theorem probeSent_congr {B E : Type} {pl : output.Plan} {x y x' y' : conn.Conn B E}
    (h : ProbeSent pl x y) (hw : x'.incarnation.send.window = x.incarnation.send.window)
    (hst : (match x'.incarnation.state with | .Closed | .Listen | .SynSent => false | _ => true) =
      (match x.incarnation.state with | .Closed | .Listen | .SynSent => false | _ => true))
    (hpa : x'.incarnation.probe_answered = x.incarnation.probe_answered)
    (hpa' : y'.incarnation.probe_answered = y.incarnation.probe_answered) :
    ProbeSent pl x' y' := by
  unfold ProbeSent at h ⊢
  rw [hw, hst, hpa, hpa']
  exact h

/-- With no text, `ProbeSent` keeps the mark. -/
theorem probeSent_text0 {B E : Type} {pl : output.Plan} {x y : conn.Conn B E}
    (h0 : pl.text = 0#u64)
    (hpa : y.incarnation.probe_answered = x.incarnation.probe_answered) : ProbeSent pl x y := by
  have hv : pl.text.val = 0 := by rw [h0]; rfl
  exact ⟨fun _ => hpa, fun _ _ _ hp => absurd hp (by omega)⟩

/-- The persist probe position across `sent` (`sent_zwp`): kept, or, for a one-octet non-SYN,
non-FIN send at SND.UNA with nothing outstanding (`prevMax` = SND.UNA) into a zero send window,
set to SND.UNA. -/
def ProbeAtSent {B E : Type} (pl : output.Plan) (prevMax : U64) (x y : conn.Conn B E) : Prop :=
  y.incarnation.retrans.probe_at = x.incarnation.retrans.probe_at ∨
  (x.incarnation.send.window = 0#u64 ∧ (pl.flags &&& arrive.SYN) = 0#u8 ∧
    prevMax = x.incarnation.send.una ∧ pl.seq = prevMax ∧ pl.text = 1#u64 ∧
    (pl.flags &&& arrive.FIN) = 0#u8 ∧ y.incarnation.retrans.probe_at = prevMax)

theorem probeAtSent_of_cold {B E : Type} {pl : output.Plan} {prevMax : U64} {x y : conn.Conn B E}
    (h : y.incarnation.retrans.probe_at = x.incarnation.retrans.probe_at ∨
      (x.incarnation.send.window = 0#u64 ∧ (pl.flags &&& arrive.SYN) = 0#u8 ∧
        y.incarnation.retrans.probe_at =
          TcpLayerTopTimersEmitSent.probeAtAfter x.incarnation pl prevMax)) :
    ProbeAtSent pl prevMax x y := by
  rcases h with h | ⟨hw, hs, h⟩
  · exact Or.inl h
  · unfold TcpLayerTopTimersEmitSent.probeAtAfter at h
    split at h
    · rename_i hc
      exact Or.inr ⟨hw, hs, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2, h⟩
    · exact Or.inl h

theorem probeAtSent_right {B E : Type} {pl : output.Plan} {prevMax : U64} {x y z : conn.Conn B E}
    (h : ProbeAtSent pl prevMax x y)
    (hz : z.incarnation.retrans.probe_at = y.incarnation.retrans.probe_at) :
    ProbeAtSent pl prevMax x z := by
  unfold ProbeAtSent at *
  rw [hz]; exact h

theorem probeAtSent_left {B E : Type} {pl : output.Plan} {prevMax : U64} {x x' y : conn.Conn B E}
    (h : ProbeAtSent pl prevMax x y)
    (hw : x'.incarnation.send.window = x.incarnation.send.window)
    (hu : x'.incarnation.send.una = x.incarnation.send.una)
    (hp : x'.incarnation.retrans.probe_at = x.incarnation.retrans.probe_at) :
    ProbeAtSent pl prevMax x' y := by
  unfold ProbeAtSent at *
  rw [hw, hu, hp]; exact h

/-- Exact post-state properties of `output.Conn.sent` beyond `SentCorePreserved` and `SentCursor`. -/
structure SentPost {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    (lwB : PoolProofs.Lawful bR bM)
    (c c1 : conn.Conn B E) (b : output.Built) (now end1 : U64) : Prop where
  cold_mask_sound : ColdMaskSound c1
  congestion_eq : c1.incarnation.congestion = c.incarnation.congestion
  cc_eq : c1.incarnation.cc = c.incarnation.cc
  ts_offset_eq : c1.incarnation.send_cold.ts_offset = c.incarnation.send_cold.ts_offset
  ts_sent : TsSent b.plan now c c1
  probe_sent : ProbeSent b.plan c c1
  path_mss_eq : c1.incarnation.send_cold.path_mss = c.incarnation.send_cold.path_mss
  -- a SYN,ACK sent clears the owed first SYN,ACK
  first_syn_ack_eq : c1.incarnation.send_cold.first_syn_ack =
    if (b.plan.flags &&& arrive.ACK) ≠ 0#u8 ∧
        ((b.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) ≠ 0#u8 then
      conn.FirstSynAck.Gone
    else c.incarnation.send_cold.first_syn_ack
  r2_syn_ms_eq : c1.incarnation.retrans.r2_syn_ms = c.incarnation.retrans.r2_syn_ms
  probe_at_sent : ProbeAtSent b.plan c.incarnation.send.max c c1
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
          (c.incarnation.recv.next.val + b.window.val * 2 ^ c.incarnation.agreed.receive_shift.val)) ∧
    ((((b.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) ≠ 0#u8) →
      c1.incarnation.recv.edge.val =
        max c.incarnation.recv.edge.val (c.incarnation.recv.next.val + b.window.val))
  ack_clear : (b.plan.flags &&& arrive.ACK) = 0#u8 →
    c1.incarnation.ack_owed = c.incarnation.ack_owed ∧
    c1.incarnation.last_ack_sent = c.incarnation.last_ack_sent ∧
    c1.incarnation.timers.ack = c.incarnation.timers.ack ∧
    c1.incarnation.recv.unacknowledged = c.incarnation.recv.unacknowledged ∧
    c1.incarnation.recv.edge = c.incarnation.recv.edge
  persist_eq :
    let u1 := c1.send_buffer.len.val - (c1.incarnation.send.next.val - c1.incarnation.send.una.val)
    (u1 = 0 ∨ c1.incarnation.send.max ≠ c1.incarnation.send.una → c1.incarnation.timers.persist = seq.FAR) ∧
    (0 < u1 ∧ c1.incarnation.send.max = c1.incarnation.send.una →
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
          2 ^ c.incarnation.agreed.receive_shift.val < seq.LIMIT.val - 1 ∧
      c.incarnation.recv.next.val + min w.val 65535 < seq.LIMIT.val - 1 := by
  have hsh_lt : c.incarnation.agreed.receive_shift.val < UScalarTy.U64.numBits := by
    simp [UScalarTy.numBits]; omega
  have hpow : 2 ^ c.incarnation.agreed.receive_shift.val ≤ 2 ^ 14 :=
    Nat.pow_le_pow_right (by decide) hsh
  have hlim' : seq.LIMIT.val = 4611686018427387904 := by simp [seq.LIMIT]
  have h65sh : 65535 ≤ 65535 * 2 ^ c.incarnation.agreed.receive_shift.val :=
    Nat.le_mul_of_pos_right _ Nat.one_le_two_pow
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
    exact ⟨_, rfl, by rw [hkept_val]; exact hedge_room, hkept_ok, by rw [hkept_val]; omega⟩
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
          exact ⟨UScalar.cast .U64 rm, rfl, hrm_le, by omega, by rw [hj0_eq] at hj1v; omega⟩
        · rename_i hge_lim
          have hge_v : ¬ (core.num.U64.saturating_add c.incarnation.recv.next j1).val < j3.val := hge_lim
          rw [TcpLayerTopTimersTickRow.u64_sat_add_val] at hge_v
          have hfar : seq.FAR.val = 18446744073709551615 := TcpLayerTopTimersTickRow.seq_FAR_nat
          have hlim : seq.LIMIT.val = 4611686018427387904 := by simp [seq.LIMIT]
          have hj3_eq : j3.val = seq.LIMIT.val - 1 := by
            have : (1#u64 : U64).val = 1 := rfl; omega
          have hlim2 : (2#u64 : U64).val ≤ seq.LIMIT.val := by simp [seq.LIMIT]
          obtain ⟨j4, hj4, hj4v⟩ := ok_of_spec (UScalar.sub_spec (x := seq.LIMIT) (y := 2#u64) hlim2)
          have h2 : (2#u64 : U64).val = 2 := rfl
          obtain ⟨j5, hj5, hj5v⟩ := ok_of_spec (UScalar.sub_spec (x := j4) (y := c.incarnation.recv.next) (by
            omega))
          rw [hj4, bind_ok]
          have hj1_le : j1.val ≤ (UScalar.cast .U64 rm).val := by rw [hj1v]; exact Nat.min_le_left _ _
          have hj5_eq : j5.val = seq.LIMIT.val - 2 - c.incarnation.recv.next.val := by omega
          have hsh_w := hsh_le_self j5.val
          have hmin_w : min j5.val 65535 ≤ j5.val := Nat.min_le_left _ _
          exact ⟨j5, hj5, by omega, by omega, by omega⟩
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
        exact ⟨UScalar.cast .U64 rm, rfl, hrm_le, by omega, by omega⟩
    · simp only [hge, ↓reduceIte]
      exact ⟨_, rfl, by rw [hkept_val]; exact hedge_room, hkept_ok, by rw [hkept_val]; omega⟩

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
  obtain ⟨w, hw, hw_room, hw_lim, -⟩ :=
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
  obtain ⟨w, hw, hw_room, hw_lim, -⟩ :=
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

/-- For a built segment with SYN, the window field (`window_offered`, at most 65535,
unscaled: output.rs `window_field`) obeys every receive-window invariant. -/
private theorem build_syn_window_bounds {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful bR bM)
    (c : conn.Conn B E) (pl : output.Plan) (b : output.Built)
    (hsyn : (pl.flags &&& arrive.SYN) ≠ 0#u8)
    (hwf_rb : RingWf lwB c.recv_buffer)
    (hrx_sh : c.incarnation.agreed.receive_shift.val ≤ 14)
    (hedge_1g : c.incarnation.recv.edge.val - c.incarnation.recv.next.val ≤ 1073741824)
    (hedge_room : c.incarnation.recv.edge.val - c.incarnation.recv.next.val ≤
      (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (hnxt_le : c.incarnation.recv.next.val ≤ c.incarnation.recv.edge.val)
    (hedge_lt : c.incarnation.recv.edge.val < seq.LIMIT.val - 1)
    (hb : output.Conn.build bR bM eR eM c pl = ok (some b)) :
    b.window.val ≤ (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val ∧
    b.window.val ≤ 1073741824 ∧
    b.window.val ≤ 65535 * 2 ^ c.incarnation.agreed.receive_shift.val ∧
    c.incarnation.recv.next.val + b.window.val < seq.LIMIT.val - 1 := by
  have hwf_eq := TcpLayerTopTimersRowEmitInputs.build_window bR bM eR eM c pl b hb
  unfold output.Conn.window_field at hwf_eq
  have hsb : ((pl.flags &&& arrive.SYN) != 0#u8) = true := bne_iff_ne.mpr hsyn
  simp only [lift, bind_ok, hsb, ↓reduceIte] at hwf_eq
  obtain ⟨w, hw, hw_room, -, hw_syn⟩ :=
    window_offered_bounds bR bM eR eM lwB c hwf_rb.2.1 hrx_sh hedge_1g hedge_room hnxt_le hedge_lt
  rw [hw, bind_ok] at hwf_eq
  obtain ⟨fld, hfld, hfldv⟩ := TcpLayerTopTimersTickRow.seq_min64_spec w 65535#u64
  rw [hfld, bind_ok] at hwf_eq
  have hbw_eq : b.window = UScalar.cast .U16 fld := (ok_inj hwf_eq).symm
  rw [hbw_eq]
  have h65 : (65535#u64 : U64).val = 65535 := rfl
  have hf_eq : (UScalar.cast .U16 fld).val = min w.val 65535 := by
    rw [UScalar.cast_val_eq, hfldv, h65]
    exact Nat.mod_eq_of_lt (by
      show min w.val 65535 < 2 ^ 16
      have : (2 : Nat) ^ 16 = 65536 := by norm_num
      omega)
  have h65sh : 65535 ≤ 65535 * 2 ^ c.incarnation.agreed.receive_shift.val :=
    Nat.le_mul_of_pos_right _ Nat.one_le_two_pow
  rw [hf_eq]
  exact ⟨by omega, by omega, by omega, hw_syn⟩

theorem syn_fin_syn_eq (flags : U8) :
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

theorem syn_fin_fin_eq (flags : U8) :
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
  (y.incarnation.send_cold.path_mss, y.incarnation.send_cold.first_syn_ack) = (x.incarnation.send_cold.path_mss, x.incarnation.send_cold.first_syn_ack) ∧
  y.settings = x.settings ∧ y.owes = x.owes ∧ y.reset = x.reset ∧
  y.send_buffer = x.send_buffer ∧ y.recv_buffer = x.recv_buffer ∧
  ((x.incarnation.retrans.probe_since = seq.FAR ∨ x.incarnation.retrans.probe_since.val ≤ now.val) →
    (y.incarnation.retrans.probe_since = seq.FAR ∨ y.incarnation.retrans.probe_since.val ≤ now.val)) ∧
  (y.incarnation.probe_answered = conn.Answered.Yes → x.incarnation.probe_answered = conn.Answered.Yes) ∧
  y.incarnation.retrans.first_handoff = x.incarnation.retrans.first_handoff

private structure PreparedSendRowKept {B E : Type} (x a : conn.Conn B E) : Prop where
  state : a.incarnation.state = x.incarnation.state
  reopen : a.reopen = x.reopen
  send : a.incarnation.send = x.incarnation.send
  recv : a.incarnation.recv = x.incarnation.recv
  agreed : a.incarnation.agreed = x.incarnation.agreed
  congestion : a.incarnation.congestion = x.incarnation.congestion
  cc : a.incarnation.cc = x.incarnation.cc
  rtt : a.incarnation.rtt = x.incarnation.rtt
  ecn : a.incarnation.ecn = x.incarnation.ecn
  timers : a.incarnation.timers = x.incarnation.timers
  retrans : a.incarnation.retrans = x.incarnation.retrans
  idle : a.incarnation.idle = x.incarnation.idle
  ack_owed : a.incarnation.ack_owed = x.incarnation.ack_owed
  last_ack_sent : a.incarnation.last_ack_sent = x.incarnation.last_ack_sent
  keep_alive_owed : a.incarnation.keep_alive_owed = x.incarnation.keep_alive_owed
  probes_unanswered : a.incarnation.probes_unanswered = x.incarnation.probes_unanswered
  keep_alive_from : a.incarnation.keep_alive_from = x.incarnation.keep_alive_from
  outstanding_since : a.incarnation.outstanding_since = x.incarnation.outstanding_since
  keep_alive_at : a.incarnation.keep_alive_at = x.incarnation.keep_alive_at
  user_timeout_at : a.incarnation.user_timeout_at = x.incarnation.user_timeout_at
  probe_answered : a.incarnation.probe_answered = x.incarnation.probe_answered
  settings : a.settings = x.settings
  owes : a.owes = x.owes
  reset : a.reset = x.reset
  send_buffer : a.send_buffer = x.send_buffer
  recv_buffer : a.recv_buffer = x.recv_buffer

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
      (a.incarnation.send_cold.path_mss, a.incarnation.send_cold.first_syn_ack) = (x.incarnation.send_cold.path_mss, x.incarnation.send_cold.first_syn_ack) →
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
        (sc0.path_mss, sc0.first_syn_ack) = (r2.incarnation.send_cold.path_mss, r2.incarnation.send_cold.first_syn_ack) ∧
        sc0.urgent_active = r2.incarnation.send_cold.urgent_active ∧
        sc0.prev_loss_end = r2.incarnation.send_cold.prev_loss_end := by
      obtain ⟨t0, ht0, htf, _⟩ := TcpLayerTopTimersEmitSent.timer_resent_end_spec
        r2.incarnation.send_cold r2.incarnation.send.una r2.incarnation.send.iss pl.seq prev_max end1
        r2.incarnation.send.window (pl.flags &&& arrive.SYN) _
      obtain rfl := ok_inj (ht0.symm.trans hsc0)
      exact ⟨by rw [htf], by rw [htf], by rw [htf], by rw [htf]⟩
    obtain ⟨_, _, hz⟩ := bind_ok_inv hz
    obtain ⟨sc1, hsc1, hz⟩ := bind_ok_inv hz
    have hsc1_f : sc1.ts_offset = sc0.ts_offset ∧ (sc1.path_mss, sc1.first_syn_ack) = (sc0.path_mss, sc0.first_syn_ack) ∧
        sc1.urgent_active = sc0.urgent_active ∧ sc1.prev_loss_end = sc0.prev_loss_end := by
      split at hsc1
      · obtain ⟨_, rfl⟩ := TcpLayerTopTimersEmitSent.round_sent_ok hsc1; exact ⟨rfl, rfl, rfl, rfl⟩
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
        sc_fin.ts_offset = sc1.ts_offset → (sc_fin.path_mss, sc_fin.first_syn_ack) = (sc1.path_mss, sc1.first_syn_ack) →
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
      have ha_eqs : PreparedSendRowKept x a := by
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
        f1.trans (e1.trans ha_eqs.state), f2.trans (e2.trans ha_eqs.reopen),
        f3.trans (e3.trans ha_eqs.send), f4.trans (e4.trans ha_eqs.recv),
        hag2_id.trans (f5.trans (e5.trans ha_eqs.agreed)),
        hcg_id.trans (f6.trans (e6.trans ha_eqs.congestion)),
        f7.trans (e7.trans ha_eqs.cc),
        f8.trans (e8.trans ha_eqs.rtt),
        f9.trans (by rw [e9, ha_eqs.ecn]),
        f10.trans (by rw [e9, ha_eqs.ecn]),
        f11.trans (by rw [e9, ha_eqs.ecn]),
        f12.trans (e10.trans ha_eqs.timers),
        (congrArg conn.RetransLimits.r2_syn_ms f13).trans (e11.trans (congrArg conn.RetransLimits.r2_syn_ms ha_eqs.retrans)),
        (congrArg conn.RetransLimits.una_since f13).trans (e12.trans (congrArg conn.RetransLimits.una_since ha_eqs.retrans)),
        f14.trans (e13.trans ha_eqs.idle),
        f15.trans (e14.trans ha_eqs.ack_owed),
        f16.trans (e15.trans ha_eqs.last_ack_sent),
        f17.trans (e16.trans ha_eqs.keep_alive_owed),
        f18.trans (e17.trans ha_eqs.probes_unanswered),
        f19.trans (e18.trans ha_eqs.keep_alive_from),
        f20.trans (e19.trans ha_eqs.outstanding_since),
        f21.trans (e20.trans ha_eqs.keep_alive_at),
        f22.trans (e21.trans ha_eqs.user_timeout_at),
        htso'.trans (hsc1_f.1.trans (hsc0_f.1.trans ((congrArg conn.SendCold.ts_offset f24).trans ((congrArg conn.SendCold.ts_offset e22).trans htso)))),
        hpm'.trans (hsc1_f.2.1.trans (hsc0_f.2.1.trans
          ((congrArg (fun q : conn.SendCold => (q.path_mss, q.first_syn_ack)) f24).trans
            ((congrArg (fun q : conn.SendCold => (q.path_mss, q.first_syn_ack)) e22).trans hpm)))),
        f25.trans (e23.trans ha_eqs.settings),
        f26.trans (e24.trans ha_eqs.owes),
        f27.trans (e25.trans ha_eqs.reset),
        f28.trans (e26.trans ha_eqs.send_buffer),
        f29.trans (e27.trans ha_eqs.recv_buffer),
        fun hp => by rw [f13]; exact e28 (by rw [ha_eqs.retrans]; exact hp),
        fun hp => by rw [← ha_eqs.probe_answered]; exact e29 (f23 ▸ hp),
        by rw [f13, eHandoff, ha_eqs.retrans]⟩
    split at hz
    · split at hz
      · exact hdone _ (ok_inj hz).symm rfl rfl rfl hi4_nz
      · exact hdone _ (ok_inj hz).symm rfl rfl rfl hi4_nz
    · exact hdone _ (ok_inj hz).symm rfl rfl rfl hi4_nz
  have hsc_lim :
      let sc := TcpLayerTopTimersEmitSent.scLimited x pl prev_max
      sc.ts_offset = x.incarnation.send_cold.ts_offset ∧
      (sc.path_mss, sc.first_syn_ack) = (x.incarnation.send_cold.path_mss, x.incarnation.send_cold.first_syn_ack) ∧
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
    if (unsent = 0#u64) || (self6.incarnation.send.max != self6.incarnation.send.una) then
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

private theorem sent_cold_ts {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (x y : conn.Conn B E) (pl : output.Plan) (prev_max end1 now : U64)
    (hcmsx : ColdMaskSound x)
    (hy : output.Conn.sent_cold bR bM eR eM x pl prev_max end1 now = ok y) :
    TsSent pl now x y := by
  obtain ⟨y', hy', _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hts1, hts0, _⟩ :=
    TcpLayerTopTimersEmitSent.sent_cold_spec bR bM eR eM x pl prev_max end1 now hcmsx
  obtain rfl := ok_inj (hy.symm.trans hy')
  exact ⟨hts1, hts0⟩

private theorem sent_cold_probe {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (x y : conn.Conn B E) (pl : output.Plan) (prev_max end1 now : U64)
    (hcmsx : ColdMaskSound x)
    (hy : output.Conn.sent_cold bR bM eR eM x pl prev_max end1 now = ok y) :
    ProbeSent pl x y := by
  obtain ⟨y', hy', _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hp1, hp2⟩ :=
    TcpLayerTopTimersEmitSent.sent_cold_spec bR bM eR eM x pl prev_max end1 now hcmsx
  obtain rfl := ok_inj (hy.symm.trans hy')
  refine ⟨hp1, fun hw hst hs ht => hp2 hw hs ht ?_⟩
  have hct : coldTx x = true := by
    unfold coldTx
    simp [conn.Conn.send, conn.Conn.state, hw]
    exact Or.inl (Or.inl (Or.inr hst))
  exact hcmsx.1 hct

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
  (s.incarnation.send_cold.path_mss, s.incarnation.send_cold.first_syn_ack) = (self5.incarnation.send_cold.path_mss, self5.incarnation.send_cold.first_syn_ack) ∧
  s.settings = self5.settings ∧ s.owes = self5.owes ∧ s.reset = self5.reset ∧
  s.send_buffer = self5.send_buffer ∧ s.recv_buffer = self5.recv_buffer ∧
  (self5.incarnation.retrans.una_since.val ≤ now.val → s.incarnation.retrans.una_since.val ≤ now.val) ∧
  ((self5.incarnation.retrans.probe_since = seq.FAR ∨ self5.incarnation.retrans.probe_since.val ≤ now.val) →
    (s.incarnation.retrans.probe_since = seq.FAR ∨ s.incarnation.retrans.probe_since.val ≤ now.val)) ∧
  (s.incarnation.probe_answered = conn.Answered.Yes → self5.incarnation.probe_answered = conn.Answered.Yes) ∧
  (s.incarnation.retrans.first_handoff = .None ∨
    s.incarnation.retrans.first_handoff = self5.incarnation.retrans.first_handoff) ∧
  s.incarnation.ecn.cwr_owed = sentCwrAfter self5 pl prev_max ∧
  TsSent pl now self5 s ∧
  ProbeSent pl self5 s ∧
  ProbeAtSent pl prev_max self5 s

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
    g17, g18, g19, g20, g21, g22, g23, g24, g25, g26, g27, g28, g29, g30, g31, g32, g33, g34, g35, midHandoff, midCwr,
    midTs, midPr, midPat⟩
  have probeAtKept : self6.incarnation.retrans.probe_at = s_in.incarnation.retrans.probe_at := by
    have run := hs6
    split at run
    · split at run
      · rename_i noText
        split at run
        · rcases TcpLayerTopTimersEmitSent.sent_cold_probe_at bR bM eR eM s_in self6 pl prev_max end1 now run
            with h | ⟨-, -, h⟩
          · exact h
          · rw [h]; unfold TcpLayerTopTimersEmitSent.probeAtAfter
            rw [ite_eq_right (fun hc => by rw [noText] at hc; exact absurd hc.2.2.1 (by decide))]
        · obtain rfl := ok_inj run; rfl
      · obtain rfl := ok_inj run; rfl
    · obtain rfl := ok_inj run; rfl
  have probeKept : self6.incarnation.probe_answered = s_in.incarnation.probe_answered := by
    have run := hs6
    split at run
    · split at run
      · rename_i noText
        split at run
        · exact (sent_cold_probe bR bM eR eM s_in self6 pl prev_max end1 now hcms_in run).1
            (fun h => by rw [noText] at h; exact absurd h.2.2 (by decide))
        · obtain rfl := ok_inj run; rfl
      · obtain rfl := ok_inj run; rfl
    · obtain rfl := ok_inj run; rfl
  have tsKept : self6.incarnation.send_cold.ts_bytes = s_in.incarnation.send_cold.ts_bytes ∧
      self6.incarnation.send_cold.ts_bytes_at = s_in.incarnation.send_cold.ts_bytes_at := by
    have run := hs6
    split at run
    · split at run
      · rename_i noText
        split at run
        · exact (sent_cold_ts bR bM eR eM s_in self6 pl prev_max end1 now hcms_in run).2 (Or.inr noText)
        · obtain rfl := ok_inj run; exact ⟨rfl, rfl⟩
      · obtain rfl := ok_inj run; exact ⟨rfl, rfl⟩
    · obtain rfl := ok_inj run; exact ⟨rfl, rfl⟩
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
      by rw [coldHandoff]; exact midHandoff, cwrKept.trans midCwr,
      tsSent_congr midTs rfl rfl rfl tsKept.1 tsKept.2,
      probeSent_congr midPr rfl rfl rfl probeKept, probeAtSent_right midPat probeAtKept⟩,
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
        c1.incarnation.send.max ≠ c1.incarnation.send.una → c1.incarnation.timers.persist = seq.FAR) ∧
     (0 < c1.send_buffer.len.val - (c1.incarnation.send.next.val - c1.incarnation.send.una.val) ∧
        c1.incarnation.send.max = c1.incarnation.send.una →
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
      (u6.val = 0 ∨ self6.incarnation.send.max ≠ self6.incarnation.send.una → i27 = seq.FAR) ∧
      (0 < u6.val ∧ self6.incarnation.send.max = self6.incarnation.send.una →
        (i27 = c.incarnation.timers.persist ∧ c.incarnation.timers.persist ≠ seq.FAR ∧ pl.text = 0#u64) ∨
        i27.val = min (now.val + TcpLayerTopTimersEmitRow.persistDelay self6) seq.FAR.val) ∧
      (tc2 = false → i27 = self6.incarnation.timers.persist ∧ tc1 = false) := by
    by_cases hclr : u6.val = 0 ∨ self6.incarnation.send.max ≠ self6.incarnation.send.una
    · have hb : ((decide (u6 = 0#u64)) || (self6.incarnation.send.max != self6.incarnation.send.una)) = true := by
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
    · have hpos : 0 < u6.val ∧ self6.incarnation.send.max = self6.incarnation.send.una := by
        constructor
        · by_contra hc; exact hclr (Or.inl (by omega))
        · by_contra hc; exact hclr (Or.inr hc)
      have hb : ¬ (((decide (u6 = 0#u64)) || (self6.incarnation.send.max != self6.incarnation.send.una)) = true) := by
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

private def sentTupStep {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (self5 : conn.Conn B E) (plan : output.Plan) (end1 prev_max now : U64) (tc_in : Bool) :
    Result (SentTup B E) :=
  if ((plan.text > 0#u64) || ((end1 != plan.seq) &&
    ((self5.incarnation.timers.retransmit = seq.FAR) ||
    (prev_max = self5.incarnation.send.una)))) ||
    (((end1 != plan.seq) && (plan.seq = self5.incarnation.send.una)) &&
    (plan.seq < prev_max))
  then do
    let rto ← conn.Conn.rto_ms iR iM eR eM self5
    let (s4, b8, i27, r9, ka1, i28, i29, b9, i30, i31, i32, e1, i33, i34, a2,
      «at», i35, i36, i37, i38, i39, s5, r10, c2, t1, minRtt, tc1, o2, i40, i41,
      a3, b10, i42, i43, iLka, i44, i45, i46, o3, rl1, kr1, cl1, es1, sc1, rc1, c3, isnChosenAt, rexB,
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
          self6.incarnation.min_rtt_sample, self6.incarnation.rtt_config, self6.incarnation.opened,
          self6.incarnation.isn, self6.incarnation.probes_unanswered,
          self6.incarnation.probe_answered, self6.incarnation.tw_at_far, self6.incarnation.last_heard,
          self6.incarnation.keep_alive_from, self6.incarnation.last_keep_alive, self6.incarnation.outstanding_since,
          self6.incarnation.keep_alive_at, self6.incarnation.user_timeout_at,
          self6.incarnation.soft_error, self6.incarnation.retrans,
          self6.incarnation.karn, self6.incarnation.challenge,
          self6.incarnation.ecn, self6.incarnation.send_cold,
          self6.incarnation.recv_cold, self6.incarnation.cc,
          self6.incarnation.isn_chosen_at, self6.recovery_exit, self6.settings, self6.owes,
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
          self5.incarnation.rtt, self5.incarnation.min_rtt_sample, self5.incarnation.rtt_config,
          self5.incarnation.opened, self5.incarnation.isn,
          self5.incarnation.probes_unanswered, self5.incarnation.probe_answered, self5.incarnation.tw_at_far,
          self5.incarnation.last_heard, self5.incarnation.keep_alive_from,
          self5.incarnation.last_keep_alive,
          self5.incarnation.outstanding_since, self5.incarnation.keep_alive_at,
          self5.incarnation.user_timeout_at, self5.incarnation.soft_error,
          self5.incarnation.retrans, self5.incarnation.karn,
          self5.incarnation.challenge, self5.incarnation.ecn,
          self5.incarnation.send_cold, self5.incarnation.recv_cold,
          self5.incarnation.cc, self5.incarnation.isn_chosen_at, self5.recovery_exit, self5.settings,
          self5.owes, self5.changed, self5.now, self5.bound, self5.reset,
          self5.generation, self5.reports, self5.reopen, self5.sacked,
          self5.send_buffer, self5.recv_buffer, self5.early, tc_in)
    let (i49, s7, rl2, es2, b14) ←
      if (end1 != plan.seq) && ((self5.incarnation.timers.retransmit = seq.FAR) ||
        (prev_max = self5.incarnation.send.una))
      then do
        let (fh, first_deferred) ← match rl1.first_handoff with
          | conn.FirstHandoff.None => ok (conn.FirstHandoff.None, false)
          | conn.FirstHandoff.Deferred => ok (conn.FirstHandoff.Deferred, true)
        let wireSince ←
          if prev_max = s5.una then
            if end1 > prev_max then ok now else ok rl1.una_since
          else ok rl1.una_since
        let (i50, i51, fh1, b15, es3) ←
          if first_deferred then do
            let fh2 ← if end1 > prev_max then ok conn.FirstHandoff.None else ok fh
            ok (rl1.retry_since, rl1.retransmissions, fh2, rl1.r1_advised, es1)
          else do
            let (i52, i53, b16) ←
              if ((«at» = seq.FAR) || es1.timer_hold) && (prev_max = s5.una) then ok (now, 0#u8, false)
              else ok (rl1.retry_since, rl1.retransmissions, rl1.r1_advised)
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
        ok (i52, s5, { rl1 with una_since := wireSince, retry_since := i50, retransmissions := i51, first_handoff := fh1, r1_advised := b15 }, es4, b16)
      else do
        let (i50, b15) ←
          if ((end1 != plan.seq) && (plan.seq = self5.incarnation.send.una)) &&
            (plan.seq < prev_max)
          then
            if core.num.U64.saturating_add now rto > «at»
            then ok (core.num.U64.saturating_add now rto, true)
            else ok («at», timer_changed2)
          else ok («at», timer_changed2)
        ok (i50, s5, rl1, es1, b15)
    ok (s4, b8, i27, r9, ka1, i28, i29, b9, i30, i31, i32, e1, i33, i34, a2,
      i49, i35, i36, i37, i38, i39, s7, r10, c2, t1, minRtt, tc1, o2, i40, i41, a3, b10,
      i42, i43, iLka, i44, i45, i46, o3, rl2, kr1, cl1, es2, sc1, rc1, c3, isnChosenAt, rexB, s6,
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
      self5.incarnation.rtt, self5.incarnation.min_rtt_sample, self5.incarnation.rtt_config,
      self5.incarnation.opened, self5.incarnation.isn,
      self5.incarnation.probes_unanswered, self5.incarnation.probe_answered, self5.incarnation.tw_at_far,
      self5.incarnation.last_heard, self5.incarnation.keep_alive_from,
      self5.incarnation.last_keep_alive,
      self5.incarnation.outstanding_since, self5.incarnation.keep_alive_at,
      self5.incarnation.user_timeout_at, self5.incarnation.soft_error,
      self5.incarnation.retrans, self5.incarnation.karn,
      self5.incarnation.challenge, self5.incarnation.ecn,
      self5.incarnation.send_cold, self5.incarnation.recv_cold,
      self5.incarnation.cc, self5.incarnation.isn_chosen_at, self5.recovery_exit, self5.settings,
      self5.owes, self5.changed, self5.now, self5.bound, self5.reset,
      self5.generation, self5.reports, self5.reopen, self5.sacked,
      self5.send_buffer, self5.recv_buffer, self5.early, tc_in)

private theorem sentTupStep_preserves {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (self5 : conn.Conn B E) (pl : output.Plan) (end1 prev_max now : U64) (tc0 : Bool)
    (hcms5 : ColdMaskSound self5)
    (tup : SentTup B E)
    (htup : sentTupStep iR iM eR eM self5 pl end1 prev_max now tc0 = ok tup) :
    let cp := tupToConn tup
    let tc_out := sentTupChanged tup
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
        let tc1 := sentTupChanged t1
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
        have hs6_ts : TsSent pl now self5 self6_t := by
          split at hs6_t
          · exact sent_cold_ts iR iM eR eM self5_lfs self6_t pl prev_max end1 now hcms5_lfs hs6_t
          · rename_i hnc
            obtain rfl := ok_inj hs6_t
            refine ⟨fun hon _ => ?_, fun _ => ⟨rfl, rfl⟩⟩
            have hct : coldTx self5 = true := by unfold coldTx; simp [hon]
            exact (hnc (TcpLayerTopTimersBurstSent.textColdTail_of_tx _ (hcms5.1 hct)).1).elim
        have hs6_pr : ProbeSent pl self5 self6_t := by
          split at hs6_t
          · exact sent_cold_probe iR iM eR eM self5_lfs self6_t pl prev_max end1 now hcms5_lfs hs6_t
          · rename_i hnc
            obtain rfl := ok_inj hs6_t
            refine ⟨fun _ => rfl, fun hw hst _ _ => ?_⟩
            have hct : coldTx self5 = true := by
              unfold coldTx
              simp [conn.Conn.send, conn.Conn.state, hw]
              exact Or.inl (Or.inl (Or.inr hst))
            exact (hnc (TcpLayerTopTimersBurstSent.textColdTail_of_tx _ (hcms5.1 hct)).1).elim
        have hs6_pat : ProbeAtSent pl prev_max self5 self6_t := by
          split at hs6_t
          · exact probeAtSent_of_cold
              (TcpLayerTopTimersEmitSent.sent_cold_probe_at iR iM eR eM self5_lfs self6_t pl prev_max end1 now hs6_t)
          · obtain rfl := ok_inj hs6_t
            exact Or.inl rfl
        obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14, k15, k16, k17, k18,
          k19, k20, k21, k22, k23, k24, k25, k26, k27, k28, k29, k30, k31, k32, k33, coldHandoff⟩ := hs6_f
        dsimp only [tupToConn, sentTupChanged, SentMidPres]
        refine ⟨k1,
          ⟨k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, fun ht => k12 ▸ ht, k12,
            congrArg conn.Timers.ack k13, congrArg conn.Timers.time_wait k13,
            congrArg conn.Timers.idle k13, congrArg conn.Timers.wake k13,
            k14, k16, k17, k18, k19, k20, k21, k22, k23, k24, k25, k26, k27, k28, k29, k30, k31,
            fun hu => by rw [k15]; exact hu, k32, k33, Or.inr coldHandoff, cwrAfter, hs6_ts, hs6_pr, hs6_pat⟩,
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
        dsimp only [tupToConn, sentTupChanged, SentMidPres]
        exact ⟨hcms5,
          ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, id, rfl,
            rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
            rfl, rfl, rfl, rfl, rfl, rfl, id, id, id, Or.inr rfl, by simp [sentCwrAfter, htxt0],
            tsSent_text0 htxt0 rfl rfl, probeSent_text0 htxt0 rfl, Or.inl rfl⟩,
          fun hb => ⟨rfl, hb⟩, Or.inl ⟨rfl, htxt0⟩, fun _ => rfl⟩
    rcases t1 with ⟨s4, b8, i27, r9, ka1, i28, i29, b9, i30, i31, i32, e1, i33, i34, a2,
      at0, i35, i36, i37, i38, i39, s5, r10, c2, t1_, minRtt, tc1, o2, i40, i41,
      a3, b10, i42, i43, iLka, i44, i45, i46, o3, rl1, kr1, cl1, es1, sc1, rc1, c3, isnChosenAt, rexB,
      s6, b11, b12, i47, b13, r11, i48, r12, rs1, r13, r14, r15, r16, timer_changed2⟩
    obtain ⟨hcms_1, hs_1, htc_1, hpers_1, hret_1⟩ := ht1_f
    obtain ⟨⟨i49, s7, rl2, es2, b14⟩, hquad, htup⟩ := bind_ok_inv htup
    simp only [uncurry_apply_pair] at htup
    have hs7 : s7 = s5 := by tup_send_eq hquad
    subst s7
    obtain rfl := ok_inj htup
    have hqf : es2 = es1 ∧
        rl2.r2_syn_ms = rl1.r2_syn_ms ∧
        rl2.probe_since = rl1.probe_since ∧
        rl2.probe_at = rl1.probe_at ∧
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
        obtain ⟨wireSince, wireRun, hquad⟩ := bind_ok_inv hquad
        have wireBound : rl1.una_since.val ≤ now.val → wireSince.val ≤ now.val := by
          intro previous
          split at wireRun
          · split at wireRun
            · obtain rfl := ok_inj wireRun
              exact le_refl _
            · obtain rfl := ok_inj wireRun
              exact previous
          · obtain rfl := ok_inj wireRun
            exact previous
        obtain ⟨⟨i50, i51, fh1, b15, es3⟩, h50, hquad⟩ := bind_ok_inv hquad; simp only [uncurry_apply_pair] at hquad
        have h50_f : es3 = es1 ∧ (b15 = true → rl1.r1_advised = true) ∧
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
            exact ⟨rfl, id, component ▸ nextHandoff⟩
          · obtain ⟨⟨i52, i53, b16⟩, h52, h50⟩ := bind_ok_inv h50; simp only [uncurry_apply_pair] at h50
            obtain ⟨rfl, hp⟩ := Prod.mk.inj (ok_inj h50)
            obtain ⟨_, hp⟩ := Prod.mk.inj hp
            obtain ⟨component, hp⟩ := Prod.mk.inj hp
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
            have kept : fh1 = rl1.first_handoff := component.symm.trans fh_eq
            split at h52
            · obtain ⟨rfl, hp2⟩ := Prod.mk.inj (ok_inj h52); obtain ⟨_, rfl⟩ := Prod.mk.inj hp2
              exact ⟨rfl, (fun h => by cases h), Or.inr kept⟩
            · obtain ⟨rfl, hp2⟩ := Prod.mk.inj (ok_inj h52); obtain ⟨_, rfl⟩ := Prod.mk.inj hp2
              exact ⟨rfl, id, Or.inr kept⟩
        obtain ⟨⟨es4, at1⟩, hat1, hquad⟩ := bind_ok_inv hquad; simp only [uncurry_apply_pair] at hquad
        have hes4 : es4 = es3 := by
          split at hat1
          · obtain ⟨_, _, hat1⟩ := bind_ok_inv hat1; exact (Prod.mk.inj (ok_inj hat1)).1.symm
          · exact (Prod.mk.inj (ok_inj hat1)).1.symm
        obtain ⟨⟨i52, b16⟩, hi52, hquad⟩ := bind_ok_inv hquad; simp only [uncurry_apply_pair] at hquad
        obtain ⟨rfl, hp⟩ := Prod.mk.inj (ok_inj hquad)
        obtain ⟨_, hp⟩ := Prod.mk.inj hp
        obtain ⟨hrl2, hp⟩ := Prod.mk.inj hp; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
        rw [← hrl2]
        have hi52_f : b16 = false → i52 = at0 ∧ timer_changed2 = false := by
          split at hi52
          · obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj hi52); intro hc; cases hc
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hi52); intro h; exact ⟨rfl, h⟩
        exact ⟨hes4.trans h50_f.1, rfl, rfl, rfl, h50_f.2.1, hi52_f, wireBound,
          (fun he => by simp [he] at hcond_q), h50_f.2.2⟩
      · -- no first rearm: the fast-retransmit rearm (N14) or the old deadline
        obtain ⟨⟨i50, b15⟩, hfast, hquad⟩ := bind_ok_inv hquad
        simp only [uncurry_apply_pair] at hquad
        obtain ⟨hi49, hp⟩ := Prod.mk.inj (ok_inj hquad)
        obtain ⟨_, hp⟩ := Prod.mk.inj hp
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
          congrArg conn.RetransLimits.probe_at hrl2.symm,
          fun h => by rw [← hrl2] at h; exact h,
          hfast_f.1,
          fun h => by rw [← hrl2]; exact h,
          hfast_f.2, Or.inr (congrArg conn.RetransLimits.first_handoff hrl2.symm)⟩
    obtain ⟨hes2, hr2s, hps, hpat2, hr1_imp, hb14, huna_le, hret_emp, rearmHandoff⟩ := hqf
    dsimp only [tupToConn, sentTupChanged, SentMidPres] at hcms_1 hs_1 htc_1 hpers_1 hret_1 ⊢
    rcases hs_1 with ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11_le, g11_kp, g12, g13, g14, g15, g16,
      g17, g18, g19, g20, g21, g22, g23, g24, g25, g26, g27, g28, g29, g30, g31, g32, g33, g34, g35, midHandoff, midCwr,
      midTs, midPr, midPat⟩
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
        by rw [hes2]; exact midCwr, midTs, midPr, probeAtSent_right midPat hpat2⟩,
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
    dsimp only [tupToConn, sentTupChanged, SentMidPres]
    exact ⟨hcms5,
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, id, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, id, id, id, Or.inr rfl, by simp [sentCwrAfter, htxt0],
            tsSent_text0 htxt0 rfl rfl, probeSent_text0 htxt0 rfl, Or.inl rfl⟩,
      fun hb => ⟨rfl, hb⟩, Or.inl ⟨rfl, htxt0⟩, fun _ => rfl⟩

/-- Step 5 of `output.Conn.sent`: SND.NXT and SND.MAX become `next1` and `max1`; with ACK the
owed ACK and the delayed-ACK timer clear and the offered window is recorded (`offered`, or
`offered_syn` on a <SYN,ACK>, which also clears the owed first <SYN,ACK>). -/
private theorem sent_ack_step {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful bR bM)
    (c self4 self5 : conn.Conn B E) (b : output.Built) (len : Usize) (syn_fin : U8)
    (next1 max1 : U64) (idle tc0 : Bool)
    (ready : PreparedRowReady bR bM eR eM c b len)
    (hsyn_fin : syn_fin = b.plan.flags &&& (arrive.SYN ||| arrive.FIN))
    (hcms4 : ColdMaskSound self4)
    (hrcv : self4.incarnation.recv = c.incarnation.recv)
    (hag : self4.incarnation.agreed = c.incarnation.agreed)
    (hao : self4.incarnation.ack_owed = c.incarnation.ack_owed)
    (hlas : self4.incarnation.last_ack_sent = c.incarnation.last_ack_sent)
    (htm : self4.incarnation.timers = c.incarnation.timers)
    (hwf_rb : RingWf lwB c.recv_buffer)
    (hrx_sh : c.incarnation.agreed.receive_shift.val ≤ 14)
    (hedge_room : c.incarnation.recv.edge.val - c.incarnation.recv.next.val ≤
      (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (hedge_1g : c.incarnation.recv.edge.val - c.incarnation.recv.next.val ≤ 1073741824)
    (hedge_sh : c.incarnation.recv.edge.val - c.incarnation.recv.next.val ≤
      65535 * 2 ^ c.incarnation.agreed.receive_shift.val)
    (hnxt_le : c.incarnation.recv.next.val ≤ c.incarnation.recv.edge.val)
    (hedge_lt : c.incarnation.recv.edge.val < seq.LIMIT.val - 1)
    (hs5 : (if (b.plan.flags &&& arrive.ACK) != 0#u8 then do
          let (i4, tc1) ←
            if self4.incarnation.timers.ack != seq.FAR then ok (seq.FAR, true)
            else ok (self4.incarnation.timers.ack, idle)
          let c0 ←
            if (syn_fin &&& arrive.SYN) != 0#u8 then
              arrive.Conn.offered_syn bR bM eR eM
                { self4 with
                  incarnation := { self4.incarnation with
                    ack_owed := false,
                    last_ack_sent := self4.incarnation.recv.next,
                    timers := { self4.incarnation.timers with ack := i4 },
                    send := { self4.incarnation.send with next := next1, max := max1 },
                    recv := { self4.incarnation.recv with unacknowledged := 0#u8 },
                    send_cold := { self4.incarnation.send_cold with
                      first_syn_ack := conn.FirstSynAck.Gone } } } b.window
            else
              arrive.Conn.offered bR bM eR eM
                { self4 with
                  incarnation := { self4.incarnation with
                    ack_owed := false,
                    last_ack_sent := self4.incarnation.recv.next,
                    timers := { self4.incarnation.timers with ack := i4 },
                    send := { self4.incarnation.send with next := next1, max := max1 },
                    recv := { self4.incarnation.recv with unacknowledged := 0#u8 } } } b.window
          ok (c0, tc1)
        else
          ok ({ self4 with
              incarnation := { self4.incarnation with
                send := { self4.incarnation.send with next := next1, max := max1 } } }, idle)) =
        ok (self5, tc0)) :
    ColdMaskSound self5 ∧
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
    self5.incarnation.send_cold = { self4.incarnation.send_cold with
      first_syn_ack := self5.incarnation.send_cold.first_syn_ack } ∧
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
            (c.incarnation.recv.next.val + b.window.val * 2 ^ c.incarnation.agreed.receive_shift.val)) ∧
      ((syn_fin &&& arrive.SYN) ≠ 0#u8 →
        self5.incarnation.recv.edge.val =
          max c.incarnation.recv.edge.val (c.incarnation.recv.next.val + b.window.val))) ∧
    ((b.plan.flags &&& arrive.ACK) = 0#u8 →
      self5.incarnation.ack_owed = c.incarnation.ack_owed ∧
      self5.incarnation.last_ack_sent = c.incarnation.last_ack_sent ∧
      self5.incarnation.timers.ack = c.incarnation.timers.ack ∧
      self5.incarnation.recv.unacknowledged = c.incarnation.recv.unacknowledged ∧
      self5.incarnation.recv.edge = c.incarnation.recv.edge) ∧
    self5.incarnation.send_cold.first_syn_ack =
      if (b.plan.flags &&& arrive.ACK) ≠ 0#u8 ∧ (syn_fin &&& arrive.SYN) ≠ 0#u8 then
        conn.FirstSynAck.Gone
      else self4.incarnation.send_cold.first_syn_ack := by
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
      let base5syn : conn.Conn B E :=
        { base5 with
          incarnation.send_cold := { self4.incarnation.send_cold with
            first_syn_ack := conn.FirstSynAck.Gone } }
      obtain ⟨edge', how, hedge'⟩ :=
        TcpLayerTopTimersEmitSent.offered_syn_spec bR bM eR eM base5syn b.window
        (by change self4.incarnation.recv.next.val < _; rw [hrcv]; omega)
      obtain rfl := ok_inj (how.symm.trans hc0)
      have hsyn_pl : (b.plan.flags &&& arrive.SYN) ≠ 0#u8 := fun h =>
        hsyn (by rw [hsyn_fin]; exact (syn_fin_syn_eq b.plan.flags).mpr h)
      obtain ⟨hbw_rm, hbw_1g, hbw_sh, hbw_lim⟩ := build_syn_window_bounds lwB c b.plan b hsyn_pl
        hwf_rb hrx_sh hedge_1g hedge_room hnxt_le hedge_lt ready.built_ok
      have hedge'_v : edge'.val = max c.incarnation.recv.edge.val
          (c.incarnation.recv.next.val + b.window.val) := by
        simpa [base5syn, base5, hrcv] using hedge'
      refine ⟨hcms4, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        fun htc => ⟨by
          have ⟨ha, _⟩ := hi4_f.2 htc
          change { self4.incarnation.timers with ack := i4 } = self4.incarnation.timers
          rw [hi4_f.1, ← ha], (hi4_f.2 htc).2⟩,
        fun _ => ⟨rfl, by change self4.incarnation.recv.next = _; rw [hrcv], hi4_f.1, rfl,
          by rw [hedge'_v]; exact Nat.le_max_left _ _,
          by rw [hedge'_v]; omega,
          by rw [hedge'_v]; omega,
          by rw [hedge'_v]; omega,
          by rw [hedge'_v]; omega,
          fun h0 => absurd h0 hsyn,
          fun _ => hedge'_v⟩,
        fun h0 => absurd h0 hack, (ite_eq_left ⟨hack, hsyn⟩).symm⟩
    · have hsf : (syn_fin &&& arrive.SYN) = 0#u8 := Classical.not_not.mp hsyn
      have hsb : ((syn_fin &&& arrive.SYN) != 0#u8) = false := by rw [hsf]; decide
      simp only [hsb, Bool.false_eq_true, ↓reduceIte] at hc0
      obtain ⟨edge', hof, hedge'⟩ := TcpLayerTopTimersEmitSent.offered_spec bR bM eR eM base5 b.window
        (by change self4.incarnation.agreed.receive_shift.val ≤ 14; rw [hag]; exact hrx_sh)
        (by change self4.incarnation.recv.next.val < _; rw [hrcv]; omega)
      obtain rfl := ok_inj (hof.symm.trans hc0)
      have hnosyn_pl : (b.plan.flags &&& arrive.SYN) = 0#u8 := (syn_fin_syn_eq b.plan.flags).mp (by rw [← hsyn_fin]; exact hsf)
      obtain ⟨hbw_rm, hbw_1g, hbw_sh, hbw_lim⟩ := build_nonSyn_window_bounds lwB c b.plan b hnosyn_pl
        hwf_rb hrx_sh hedge_1g hedge_room hnxt_le hedge_lt ready.built_ok
      have hedge'_v : edge'.val = max c.incarnation.recv.edge.val
          (c.incarnation.recv.next.val + b.window.val * 2 ^ c.incarnation.agreed.receive_shift.val) := by
        simpa [base5, hrcv, hag] using hedge'
      refine ⟨hcms4, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        fun htc => ⟨by
          have ⟨ha, _⟩ := hi4_f.2 htc
          change { self4.incarnation.timers with ack := i4 } = self4.incarnation.timers
          rw [hi4_f.1, ← ha], (hi4_f.2 htc).2⟩,
        fun _ => ⟨rfl, by change self4.incarnation.recv.next = _; rw [hrcv], hi4_f.1, rfl,
          by rw [hedge'_v]; exact Nat.le_max_left _ _,
          by rw [hedge'_v]; omega,
          by rw [hedge'_v]; omega,
          by rw [hedge'_v]; omega,
          by rw [hedge'_v]; omega,
          fun _ => hedge'_v,
          fun h0 => absurd hsf h0⟩,
        fun h0 => absurd h0 hack, (ite_eq_right (fun h => h.2 hsf)).symm⟩
  · have ha0 : (b.plan.flags &&& arrive.ACK) = 0#u8 := Classical.not_not.mp hack
    have hkb : ((b.plan.flags &&& arrive.ACK) != 0#u8) = false := by rw [ha0]; decide
    simp only [hkb, Bool.false_eq_true, ↓reduceIte] at hs5
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hs5)
    exact ⟨hcms4, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      fun htc => ⟨rfl, htc⟩,
      fun hne => absurd ha0 hne,
      fun _ => ⟨hao, hlas, by rw [htm],
        by rw [hrcv], by rw [hrcv]⟩, (ite_eq_right (fun h => h.1 ha0)).symm⟩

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
      (self1.incarnation.send_cold.ts_offset, self1.incarnation.send_cold.ts_bytes,
        self1.incarnation.send_cold.ts_bytes_at) =
        (c.incarnation.send_cold.ts_offset, c.incarnation.send_cold.ts_bytes,
        c.incarnation.send_cold.ts_bytes_at) ∧
      (self1.incarnation.send_cold.path_mss, self1.incarnation.send_cold.first_syn_ack) = (c.incarnation.send_cold.path_mss, c.incarnation.send_cold.first_syn_ack) ∧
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
        (c0.incarnation.send_cold.ts_offset, c0.incarnation.send_cold.ts_bytes,
        c0.incarnation.send_cold.ts_bytes_at) =
        (c.incarnation.send_cold.ts_offset, c.incarnation.send_cold.ts_bytes,
        c.incarnation.send_cold.ts_bytes_at) ∧
        (c0.incarnation.send_cold.path_mss, c0.incarnation.send_cold.first_syn_ack) = (c.incarnation.send_cold.path_mss, c.incarnation.send_cold.first_syn_ack) ∧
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
      (self2.incarnation.send_cold.ts_offset, self2.incarnation.send_cold.ts_bytes,
        self2.incarnation.send_cold.ts_bytes_at) =
        (c.incarnation.send_cold.ts_offset, c.incarnation.send_cold.ts_bytes,
        c.incarnation.send_cold.ts_bytes_at) ∧
      (self2.incarnation.send_cold.path_mss, self2.incarnation.send_cold.first_syn_ack) = (c.incarnation.send_cold.path_mss, c.incarnation.send_cold.first_syn_ack) ∧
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
      (self3.incarnation.send_cold.ts_offset, self3.incarnation.send_cold.ts_bytes,
        self3.incarnation.send_cold.ts_bytes_at) =
        (c.incarnation.send_cold.ts_offset, c.incarnation.send_cold.ts_bytes,
        c.incarnation.send_cold.ts_bytes_at) ∧
      (self3.incarnation.send_cold.path_mss, self3.incarnation.send_cold.first_syn_ack) = (c.incarnation.send_cold.path_mss, c.incarnation.send_cold.first_syn_ack) ∧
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
  have hs5_f := sent_ack_step lwB c self4 self5 b len syn_fin next1 max1 idle tc0 ready rfl hcms4
    (hs4_rcv.trans hs3_rcv) (hs4_ag.trans hs3_ag) (hs4_ao.trans hs3_ao) (hs4_las.trans hs3_las)
    (hs4_tm.trans hs3_tm) hwf_rb hrx_sh hedge_room hedge_1g hedge_sh hnxt_le hedge_lt hs5
  obtain ⟨hcms5, hs5_st, hs5_reop, hs5_fin, hs5_iss, hs5_una, hs5_nxt, hs5_max, hs5_win,
    hs5_ag, hs5_cg, hs5_cc, hs5_ecn, hs5_rtt, hs5_tm_r, hs5_tm_p, hs5_tm_tw, hs5_tm_i, hs5_tm_w,
    hs5_ret, hs5_idl, hs5_pa, hs5_kao, hs5_pu, hs5_kaf, hs5_os, hs5_kaa, hs5_uta, hs5_sc,
    hs5_set, hs5_ow, hs5_rst, hs5_sb, hs5_rb, hs5_tc0, hs5_ack_set, hs5_ack_clr, hs5_fsa⟩ := hs5_f
  -- Now walk Steps 6-9 using the exact tuple unpack of `output.Conn.sent`!
  obtain ⟨tup, htup, h⟩ := bind_ok_inv h
  have htup_f := sentTupStep_preserves bR bM eR eM self5 b.plan end1 c.incarnation.send.max now tc0 hcms5 tup htup
  rcases tup with ⟨s1, b2, i4, r1, ka, i5, i6, b3, i7, i8, i9, e, i10, i11, a, i12, i13,
    i14, i15, i16, i17, s2, r2, c0, t, minRtt, tc, o, i18, i19, a1, b4, i20, i21, iLka, i22, i23,
    i24, o1, rl, kr, cl, es, sc, rc, c2, isnChosenAt, rexA, s3, b5, b6, i25, b7, r3, i26, r4,
    rs, r5, r6, r7, r8, timer_changed1⟩
  have hmid_spec := sent_post_finish bR bM eR eM self5 c1 _ b.plan c.incarnation.send.max end1 now syn_fin tc0 idle timer_changed1
    htup_f.1 htup_f.2.2.2.1 htup_f.2.2.1 htup_f.2.2.2.2 htup_f.2.1 h
  obtain ⟨self6, tc1, htail, hcms6,
    ⟨hs6_st, hs6_reop, hs6_snd, hs6_rcv, hs6_ag, hs6_cg, hs6_cc,
     hs6_rtt, hs6_ece, hs6_red, hs6_hold_le, hs6_hold_kp, hs6_tm_a, hs6_tm_tw, hs6_tm_i, hs6_tm_w, hs6_r2s,
     hs6_idl, hs6_ao, hs6_las, hs6_kao, hs6_pu, hs6_kaf, hs6_os, hs6_kaa, hs6_uta, hs6_tso, hs6_pm,
     hs6_set, hs6_ow, hs6_rst, hs6_sb, hs6_rb, hs6_us, hs6_ps, hs6_pa, hs6_handoff, hs6_cwr, hs6_ts, hs6_pr, hs6_pat⟩,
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
      ts_offset_eq := (congrArg conn.SendCold.ts_offset hc1_sc).trans (hs6_tso.trans ((congrArg conn.SendCold.ts_offset hs5_sc).trans ((congrArg conn.SendCold.ts_offset hs4_sc).trans (congrArg Prod.fst hs3_tso))))
      ts_sent := tsSent_congr hs6_ts
        (by rw [hs5_ag, hs4_ag, hs3_ag])
        ((congrArg conn.SendCold.ts_bytes hs5_sc).trans ((congrArg conn.SendCold.ts_bytes hs4_sc).trans
          (congrArg (fun q => q.2.1) hs3_tso))).symm
        ((congrArg conn.SendCold.ts_bytes_at hs5_sc).trans ((congrArg conn.SendCold.ts_bytes_at hs4_sc).trans
          (congrArg (fun q => q.2.2) hs3_tso))).symm
        (congrArg conn.SendCold.ts_bytes hc1_sc) (congrArg conn.SendCold.ts_bytes_at hc1_sc)
      probe_sent := probeSent_congr hs6_pr
        (hs5_win.trans ((congrArg conn.Sending.window hs4_snd).trans hs3_win)).symm
        (by
          rw [hs5_st.trans (hs4_st.trans hs3_st)]
          by_cases hF : (syn_fin &&& arrive.FIN != 0#u8) = true
          · simp only [hF, ↓reduceIte]; cases c.incarnation.state <;> rfl
          · simp only [hF, ↓reduceIte, Bool.false_eq_true])
        (hs5_pa.trans (hs4_pa.trans hs3_pa)).symm hc1_pa
      path_mss_eq := (congrArg conn.SendCold.path_mss hc1_sc).trans ((congrArg Prod.fst hs6_pm).trans
        ((congrArg conn.SendCold.path_mss hs5_sc).trans ((congrArg conn.SendCold.path_mss hs4_sc).trans
          (congrArg Prod.fst hs3_pm))))
      first_syn_ack_eq := by
        have h6 : self6.incarnation.send_cold.first_syn_ack =
            self5.incarnation.send_cold.first_syn_ack := congrArg Prod.snd hs6_pm
        have h3 : self3.incarnation.send_cold.first_syn_ack =
            c.incarnation.send_cold.first_syn_ack := congrArg Prod.snd hs3_pm
        rw [hc1_sc, h6, hs5_fsa, hs4_sc, h3]
      probe_at_sent := probeAtSent_right
        (probeAtSent_left hs6_pat
          (hs5_win.trans ((congrArg conn.Sending.window hs4_snd).trans hs3_win)).symm
          (hs5_una.trans ((congrArg conn.Sending.una hs4_snd).trans hs3_una)).symm
          (congrArg conn.RetransLimits.probe_at (hs5_ret.trans (hs4_ret.trans hs3_ret))).symm)
        (congrArg conn.RetransLimits.probe_at hc1_ret)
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
        obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ := hs5_ack_set ha
        refine ⟨hc1_ao.trans (hs6_ao.trans a1), hc1_las.trans (hs6_las.trans a2),
          hc1_ta.trans (hs6_tm_a.trans a3), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hc1_rcv, hs6_rcv]; exact a4
        · rw [hc1_rcv, hs6_rcv]; exact a5
        · rw [hc1_rcv, hs6_rcv]; exact a6
        · rw [hc1_rcv, hs6_rcv]; exact a7
        · rw [hc1_rcv, hs6_rcv]; exact a8
        · rw [hc1_rcv, hs6_rcv]; exact a9
        · intro hs; rw [hc1_rcv, hs6_rcv]; exact a10 hs
        · intro hs; rw [hc1_rcv, hs6_rcv]; exact a11 hs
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

#print axioms sent_post_spec

end TcpLayerTopTimersRowEmitResidual
