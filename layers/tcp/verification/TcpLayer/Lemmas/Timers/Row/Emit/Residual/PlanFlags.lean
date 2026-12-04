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
import TcpLayer.Lemmas.Timers.OfferRow
import TcpLayer.Lemmas.Timers.Plan.ZeroWindow
/-! # TcpLayerTopTimersRowEmitResidual: the flag facts and no_rst_bit of every plan (ACK, again, limited transmit, new, resend, SYN, open) -/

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

section PlanNoRst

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
      (fun _ => rfl), (fun h1 => by rw [ack_bit1_false] at h1; cases h1), (fun _ => ack_bit4_true),
      (fun _ h0 => by rw [ack_bit0_false] at h0; cases h0),
      (fun h0 _ _ => by rw [ack_bit0_false] at h0; cases h0),
      (fun hss => by
        exfalso
        simp only [hss] at hbb
        simp_all),
      (fun hpos => by change 0 < (0#u64 : U64).val at hpos; exact absurd hpos (by decide))⟩
  · cases ok_inj h

private theorem plan_again_flag_facts {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (start text : U64) (p : output.Plan)
    (h : output.Conn.plan_again bR bM eR eM c start text = ok p) :
    p.flags.val.testBit 2 = false ∧ p.flags.val.testBit 1 = false ∧
    (p.flags.val.testBit 0 = true → ∃ at0, c.incarnation.send.fin = conn.Fin.Sent at0) ∧
    (p.flags.val.testBit 0 = true → ∀ at0, c.incarnation.send.fin = conn.Fin.Sent at0 →
      p.seq.val + p.text.val = at0.val) ∧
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
      (fun _ => by
        cases hc : c.incarnation.send.fin with
        | None => rw [hc] at hfin_m; cases ok_inj hfin_m
        | Queued => have := hfin_q hc; cases this
        | Sent a => exact ⟨a, rfl⟩),
      (fun _ at0 hs => hfin_s rfl at0 hs), or_bit_true_left hfl12.2.2.2⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain rfl := ok_inj h
    exact ⟨hfl12.1, hfl12.2.1, (fun hb => by rw [hfl12.2.2.1] at hb; cases hb),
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
  have htail :
      (do
        let b ← output.Conn.fin_goes bR bM eR eM c 0#u64 u
        if TcpLayerTopTimersPlan.finSent c && b then do
          let i2 ← lift (arrive.ACK ||| arrive.FIN)
          ok (output.Planned.Segment { seq := c.incarnation.send.next, text := 0#u64, flags := i2 })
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
    intro ht
    obtain ⟨bf, hfg, ht⟩ := bind_ok_inv ht
    split at ht
    · rename_i hsb
      obtain rfl : bf = true := ((Bool.and_eq_true _ _).mp hsb).2
      simp only [lift, bind_ok] at ht
      obtain rfl := output.Planned.Segment.inj (ok_inj ht)
      exact ⟨or_bit2_false ack_bit2_false fin_bit2_false, or_bit_false ack_bit1_false fin_bit1_false,
        (fun _ => rfl), (fun _ at0 hs => Or.inr (fin_goes_sent_le bR bM eR eM c 0#u64 u at0 hfg hs)),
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
  rw [TcpLayerTopTimersPlan.plan_ecn_hold_eq] at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  split at h
  · obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    split at h
    · obtain ⟨fin, hfg, h⟩ := bind_ok_inv h
      simp only [lift, bind_ok] at h
      split at h
      · rename_i hsb
        obtain rfl : fin = true := ((Bool.and_eq_true _ _).mp hsb).2
        obtain rfl := output.Planned.Segment.inj (ok_inj h)
        exact ⟨or_bit2_false (or_bit2_false ack_bit2_false psh_bit2_false) fin_bit2_false,
          or_bit_false (or_bit_false ack_bit1_false psh_bit1_false) fin_bit1_false, (fun _ => rfl),
          (fun _ at0 hs => Or.inr (fin_goes_sent_le bR bM eR eM c _ u at0 hfg hs)),
          or_bit_true_left (or_bit_true_left ack_bit4_true)⟩
      · obtain rfl := output.Planned.Segment.inj (ok_inj h)
        exact ⟨or_bit2_false ack_bit2_false psh_bit2_false, or_bit_false ack_bit1_false psh_bit1_false,
          (fun _ => rfl), (fun hb _ _ => by rw [or_bit_false ack_bit0_false psh_bit0_false] at hb; cases hb),
          or_bit_true_left ack_bit4_true⟩
    · exact htail h
  · exact htail h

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
        if ((((cond && b1) && (s.max = s.una)) && (u > 0#u64)) && (mss > 0#u64)) && (ts_room > 0#u64) then do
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
    obtain ⟨_, _, h⟩ := bind_ok_inv h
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
    (p.flags.val.testBit 0 = true → ∃ at0, c.incarnation.send.fin = conn.Fin.Sent at0) ∧
    (p.flags.val.testBit 0 = true → ∀ at0, c.incarnation.send.fin = conn.Fin.Sent at0 →
      p.seq.val + p.text.val = at0.val) ∧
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
    obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    split at h
    · obtain ⟨fl, hfl, h⟩ := bind_ok_inv h
      have efl : fl = arrive.ACK ||| arrive.PSH := by
        simp only [lift] at hfl; exact (ok_inj hfl).symm
      obtain rfl := Option.some.inj (ok_inj h)
      subst efl
      have hb0 : (arrive.ACK ||| arrive.PSH).val.testBit 0 = false :=
        or_bit_false ack_bit0_false psh_bit0_false
      exact ⟨or_bit2_false ack_bit2_false psh_bit2_false, or_bit_false ack_bit1_false psh_bit1_false,
        fun h0 => absurd (hb0.symm.trans h0) Bool.false_ne_true,
        fun h0 => absurd (hb0.symm.trans h0) Bool.false_ne_true, or_bit_true_left ack_bit4_true⟩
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
    (c.incarnation.state = .SynSent → p.flags.val.testBit 1 = true) ∧
    (c.incarnation.state = .SynSent → c.incarnation.send.next = c.incarnation.send.iss) := by
  unfold output.Conn.plan_syn at h
  split at h
  · rename_i hni
    obtain rfl := Option.some.inj (ok_inj h)
    exact ⟨hfl2, fun _ => ⟨rfl, rfl, hfl0⟩, rfl, hfl0, fun _ => rfl,
      (fun h1 => by rw [hfl1] at h1; cases h1), fun _ => hfl1, fun _ => hni⟩
  · have hf := plan_ack_flag_facts bR bM eR eM c p h
    unfold output.Conn.plan_ack at h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    split at h
    · obtain rfl := Option.some.inj (ok_inj h)
      exact ⟨hf.no_rst, hf.syn_at_iss, rfl, ack_bit0_false,
        (fun hs => by rw [ack_bit1_false] at hs; cases hs), (fun _ => ack_bit4_true),
        (fun hss => (hf.synSent_only hss).2.2), hf.synSent_next_iss⟩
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
    (pl.flags.val.testBit 1 = false → pl.flags.val.testBit 4 = true) ∧
    (pl.flags.val.testBit 0 = true → ∀ at0, c.incarnation.send.fin = conn.Fin.Sent at0 →
      pl.seq.val + pl.text.val = at0.val ∨
        (pl.seq = c.incarnation.send.next ∧ c.incarnation.send.next ≠ c.incarnation.send.iss)) := by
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
        (fun h0 _ _ => by rw [hf0] at h0; cases h0), (fun _ => heq_ni), synFlags, h4,
        (fun h0 _ _ => by rw [hf0] at h0; cases h0)⟩
  · rename_i hne_ni
    obtain ⟨⟨r, b⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
    split at h
    · obtain ⟨h2, h1, h0, hfs, h4⟩ := plan_new_flag_facts bR bM eR eM _ pl h
      exact ⟨h2, (fun ht => by rw [h1] at ht; cases ht), (fun hb _ => ⟨h0 hb, hne_ni⟩), hfs,
        (fun ht => by rw [h1] at ht; cases ht), (fun ht => by rw [h1] at ht; cases ht), (fun _ => h4),
        (fun hb _ _ => Or.inr ⟨h0 hb, hne_ni⟩)⟩
    · unfold output.Conn.plan_owed at h
      obtain ⟨o, ho, h⟩ := bind_ok_inv h
      cases o with
      | none =>
        obtain ⟨h2, h1, h0, hfs, h4⟩ := plan_new_flag_facts bR bM eR eM _ pl h
        exact ⟨h2, (fun ht => by rw [h1] at ht; cases ht), (fun hb _ => ⟨h0 hb, hne_ni⟩), hfs,
          (fun ht => by rw [h1] at ht; cases ht), (fun ht => by rw [h1] at ht; cases ht), (fun _ => h4),
          (fun hb _ _ => Or.inr ⟨h0 hb, hne_ni⟩)⟩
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
              hf.ack_unless_syn, hf.fin_sent_fresh⟩
        · obtain rfl := output.Planned.Segment.inj (ok_inj h)
          obtain ⟨h2, h1, h0, hfs, h4⟩ := plan_resend_flag_facts bR bM eR eM _ p ho
          exact ⟨h2, (fun ht => by rw [h1] at ht; cases ht),
            (fun hb hq => by obtain ⟨a, ha⟩ := h0 hb; rw [hq] at ha; cases ha),
            (fun hb at0 hs => Or.inl (hfs hb at0 hs)),
            (fun ht => by rw [h1] at ht; cases ht), (fun ht => by rw [h1] at ht; cases ht), (fun _ => h4),
            (fun hb at0 hs => Or.inl (hfs hb at0 hs))⟩

/-! ### The Timestamps byte budget (RFC 7323 section 5.4)

`RoomOk`: with Timestamps on, a planned segment's text fits what is left of the millisecond's
byte budget (`ts_byte_room`: 2^31 - 1 octets in a millisecond, less those already sent in it).
Every `COLD_TX` planner caps new text by `ts_byte_room`, and a segment owed again that does
not fit waits (`stamp_held`); the hot planner is not taken, since Timestamps set `COLD_TX`. -/

/-- The text of `pl` fits the Timestamps byte budget left in `c`'s millisecond. -/
def RoomOk {B E : Type} (c : conn.Conn B E) (pl : output.Plan) : Prop :=
  c.incarnation.agreed.stamps = .On → 0 < pl.text.val →
    pl.text.val + (if c.incarnation.send_cold.ts_bytes_at.val < c.now.val then 0
      else c.incarnation.send_cold.ts_bytes.val) ≤ 2147483647

private theorem roomOk_zero {B E : Type} {c : conn.Conn B E} {pl : output.Plan}
    (t : pl.text = 0#u64) : RoomOk c pl := by
  intro _ hpos
  rw [t] at hpos
  exact absurd hpos (by decide)

private theorem roomOk_of_room {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (pl : output.Plan) (room : U64)
    (hr : output.Conn.ts_byte_room bR bM eR eM c = ok room)
    (hle : 0 < pl.text.val → pl.text.val ≤ room.val) : RoomOk c pl := by
  intro hon hpos
  have hl := hle hpos
  unfold output.Conn.ts_byte_room at hr
  rw [hon] at hr
  simp only [bind_ok, ↓reduceIte] at hr
  have h2 : (2147483647#u64).val = 2147483647 := rfl
  split at hr
  · rename_i hgt
    simp only [bind_ok] at hr
    have hv := TcpLayerScoreboard.sub0_val hr
    have hlt : c.incarnation.send_cold.ts_bytes_at.val < c.now.val := hgt
    simp only [hlt, ↓reduceIte]
    rw [h2] at hv
    have h0 : (0#u64).val = 0 := rfl
    rw [h0] at hv
    omega
  · rename_i hng
    simp only [bind_ok] at hr
    have hv := TcpLayerScoreboard.sub0_val hr
    have hge : ¬ c.incarnation.send_cold.ts_bytes_at.val < c.now.val := hng
    simp only [hge, ↓reduceIte]
    have hb := c.incarnation.send_cold.ts_bytes.hBounds
    have hcast : (UScalar.cast UScalarTy.U64 c.incarnation.send_cold.ts_bytes).val =
        c.incarnation.send_cold.ts_bytes.val := by
      rw [UScalar.cast_val_eq]
      exact Nat.mod_eq_of_lt (by simp [UScalarTy.numBits] at hb ⊢; omega)
    rw [hcast, h2] at hv
    omega

private theorem room_of_min {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (pl : output.Plan) (a room : U64)
    (hr : output.Conn.ts_byte_room bR bM eR eM c = ok room)
    (hm : seq.min64 a room = ok pl.text) : RoomOk c pl :=
  roomOk_of_room bR bM eR eM c pl room hr (fun _ => by
    rw [TcpLayerScoreboard.min64_val hm]; exact Nat.min_le_right _ _)

private theorem room_ecn_hold {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (u : U64) (pl : output.Plan)
    (h : output.Conn.plan_ecn_hold bR bM eR eM c u = ok (.Segment pl)) : RoomOk c pl := by
  have htail :
      (do
        let b ← output.Conn.fin_goes bR bM eR eM c 0#u64 u
        if TcpLayerTopTimersPlan.finSent c && b then do
          let i2 ← lift (arrive.ACK ||| arrive.FIN)
          ok (output.Planned.Segment { seq := c.incarnation.send.next, text := 0#u64, flags := i2 })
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
      RoomOk c pl := by
    intro ht
    obtain ⟨_, _, ht⟩ := bind_ok_inv ht
    split at ht
    · simp only [lift, bind_ok] at ht
      obtain rfl := output.Planned.Segment.inj (ok_inj ht)
      exact roomOk_zero rfl
    · obtain ⟨_, _, ht⟩ := bind_ok_inv ht
      split at ht
      · obtain ⟨_, _, ht⟩ := bind_ok_inv ht
        obtain rfl := output.Planned.Segment.inj (ok_inj ht)
        exact roomOk_zero rfl
      · obtain ⟨o, ho, ht⟩ := bind_ok_inv ht
        cases o with
        | none => by_cases hu : u > 0#u64 <;> simp [hu] at ht
        | some p =>
          obtain rfl := output.Planned.Segment.inj (ok_inj ht)
          exact roomOk_zero (TcpLayerTopTimersBurstSent.plan_ack_quiet bR bM eR eM c _ ho).1
  rw [TcpLayerTopTimersPlan.plan_ecn_hold_eq] at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨ts_room, hroom, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  split at h
  · obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨text, htext, h⟩ := bind_ok_inv h
    split at h
    · obtain ⟨_, _, h⟩ := bind_ok_inv h
      simp only [lift, bind_ok] at h
      split at h <;>
        (obtain rfl := output.Planned.Segment.inj (ok_inj h)
         exact room_of_min bR bM eR eM c _ _ ts_room hroom htext)
    · exact htail h
  · exact htail h

private theorem room_limited_transmit {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (u : U64) (p : output.Plan)
    (h : output.Conn.plan_limited_transmit bR bM eR eM c u = ok (some p)) : RoomOk c p := by
  unfold output.Conn.plan_limited_transmit at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  split at h
  · cases ok_inj h
  · obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨room, hroom, h⟩ := bind_ok_inv h
    obtain ⟨text, htext, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    simp only [lift, bind_ok] at h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    split at h
    · cases ok_inj h
    · obtain rfl := Option.some.inj (ok_inj h)
      exact room_of_min bR bM eR eM c _ _ room hroom htext

private theorem room_new_tx {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (u : U64) (counted : Bool) (pl : output.Plan)
    (h : output.Conn.plan_new_tx bR bM eR eM c u counted = ok (.Segment pl)) : RoomOk c pl := by
  have hpersist : ∀ (c1 : conn.Conn B E) (s : conn.Sending) (mss ts_room : U64) (cond : Bool),
      output.Conn.ts_byte_room bR bM eR eM c = ok ts_room →
      (do
        let b1 ← seq.reached c.incarnation.timers.persist c.now
        if ((((cond && b1) && (s.max = s.una)) && (u > 0#u64)) && (mss > 0#u64)) && (ts_room > 0#u64) then do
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
      RoomOk c pl := by
    intro c1 s mss ts_room cond hroom hp
    obtain ⟨_, _, hp⟩ := bind_ok_inv hp
    split at hp
    · rename_i hcond
      have hpos : 0 < ts_room.val := by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        exact hcond.2
      obtain ⟨_, _, hp⟩ := bind_ok_inv hp
      obtain ⟨fits, hfits, hp⟩ := bind_ok_inv hp
      simp only [lift, bind_ok] at hp
      split at hp
      · obtain rfl := output.Planned.Segment.inj (ok_inj hp)
        exact room_of_min bR bM eR eM c _ _ ts_room hroom hfits
      · obtain rfl := output.Planned.Segment.inj (ok_inj hp)
        exact roomOk_of_room bR bM eR eM c _ ts_room hroom (fun _ => by
          show (1#u64).val ≤ ts_room.val
          have h1 : (1#u64).val = 1 := rfl
          omega)
    · obtain ⟨_, _, hp⟩ := bind_ok_inv hp
      split at hp
      · obtain ⟨_, _, hp⟩ := bind_ok_inv hp
        obtain rfl := output.Planned.Segment.inj (ok_inj hp)
        exact roomOk_zero rfl
      · obtain ⟨o, ho, hp⟩ := bind_ok_inv hp
        cases o with
        | none => by_cases hu : u > 0#u64 <;> simp [hu] at hp
        | some p =>
          obtain rfl := output.Planned.Segment.inj (ok_inj hp)
          exact roomOk_zero (TcpLayerTopTimersBurstSent.plan_ack_quiet bR bM eR eM c1 _ ho).1
  unfold output.Conn.plan_new_tx at h
  split at h
  · exact room_ecn_hold bR bM eR eM c u pl h
  · obtain ⟨mss, _, h⟩ := bind_ok_inv h
    obtain ⟨ts_room, hroom, h⟩ := bind_ok_inv h
    obtain ⟨⟨r, in_fast⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
    obtain ⟨hold, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    split at h
    · obtain ⟨⟨s, r1, text⟩, htm, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
      have hle : text.val ≤ ts_room.val := by
        split at htm
        · obtain ⟨_, _, htm⟩ := bind_ok_inv htm
          obtain ⟨raw, hraw, htm⟩ := bind_ok_inv htm
          obtain ⟨⟨r2, b1⟩, _, htm⟩ := bind_ok_inv htm
          simp only [uncurry_apply_pair] at htm
          obtain ⟨⟨s1, i⟩, hs1, htm⟩ := bind_ok_inv htm
          simp only [uncurry_apply_pair] at htm
          have hraw_le : raw.val ≤ ts_room.val := by
            rw [TcpLayerScoreboard.min64_val hraw]; exact Nat.min_le_right _ _
          have hi : i.val ≤ raw.val := by
            split at hs1
            · obtain ⟨_, _, hs1⟩ := bind_ok_inv hs1
              obtain ⟨_, _, hs1⟩ := bind_ok_inv hs1
              simp only [lift, bind_ok] at hs1
              obtain ⟨_, _, hs1⟩ := bind_ok_inv hs1
              obtain ⟨_, _, hs1⟩ := bind_ok_inv hs1
              obtain ⟨i3, hi3, hs1⟩ := bind_ok_inv hs1
              obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj hs1)
              split at hi3
              · obtain rfl := ok_inj hi3; exact Nat.zero_le _
              · rw [TcpLayerScoreboard.min64_val hi3]; exact Nat.min_le_left _ _
            · obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj hs1); exact le_refl _
          have hti : i = text := (Prod.mk.inj (Prod.mk.inj (ok_inj htm)).2).2
          rw [← hti]; omega
        · have hti : (0#u64) = text := (Prod.mk.inj (Prod.mk.inj (ok_inj htm)).2).2
          rw [← hti]; exact Nat.zero_le _
      obtain ⟨fin, _, h⟩ := bind_ok_inv h
      split at h
      · obtain ⟨_, _, h⟩ := bind_ok_inv h
        cases fin with
        | true =>
          simp only [↓reduceIte, lift, bind_ok] at h
          obtain rfl := output.Planned.Segment.inj (ok_inj h)
          exact roomOk_of_room bR bM eR eM c _ ts_room hroom (fun _ => hle)
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at h
          obtain rfl := output.Planned.Segment.inj (ok_inj h)
          exact roomOk_of_room bR bM eR eM c _ ts_room hroom (fun _ => hle)
      · exact hpersist _ s mss ts_room _ hroom h
    · exact hpersist _ c.incarnation.send mss ts_room _ hroom h

private theorem room_new_cold {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (u : U64) (pl : output.Plan)
    (h : output.Conn.plan_new_cold bR bM eR eM c u = ok (.Segment pl))
    (cold : (c.incarnation.cold_mask.val &&& conn.COLD_TX.val) ≠ 0) : RoomOk c pl := by
  have tail := TcpLayerTopTimersBurstSent.textColdTail_of_tx c.incarnation.cold_mask cold
  unfold output.Conn.plan_new_cold at h
  obtain ⟨o, ho, h⟩ := bind_ok_inv h
  cases o with
  | some p =>
    obtain rfl := output.Planned.Segment.inj (ok_inj h)
    exact room_limited_transmit bR bM eR eM c u p ho
  | none =>
    simp only [lift, bind_ok] at h
    split at h
    · rename_i hiw
      unfold output.Conn.plan_new_initial at h
      simp only [lift, bind_ok] at h
      split at h
      · exact room_new_tx bR bM eR eM c u true pl h
      · rename_i htx
        have hz : c.incarnation.cold_mask &&& conn.COLD_TX = 0#u8 := by
          by_contra hne; exact htx (bne_iff_ne.mpr hne)
        exact (tail.2 ⟨bne_iff_ne.mp hiw, hz⟩).elim
    · exact room_new_tx bR bM eR eM c u false pl h

private theorem room_new {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (pl : output.Plan)
    (cold : (c.incarnation.cold_mask.val &&& conn.COLD_TX.val) ≠ 0)
    (h : output.Conn.plan_new bR bM eR eM c = ok (.Segment pl)) : RoomOk c pl := by
  have tail := TcpLayerTopTimersBurstSent.textColdTail_of_tx c.incarnation.cold_mask cold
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
        exact roomOk_zero (TcpLayerTopTimersBurstSent.plan_ack_quiet bR bM eR eM _ _ ho).1
    · simp only [lift, bind_ok] at h
      split at h
      · have hr := room_new_cold bR bM eR eM _ u pl h cold
        exact hr
      · rename_i hnc; exact (hnc tail.1).elim
  · simp only [lift, bind_ok] at h
    split at h
    · have hr := room_new_cold bR bM eR eM _ u pl h cold
      exact hr
    · rename_i hnc; exact (hnc tail.1).elim

/-- **`RoomOk` for `output.Conn.plan`** with `COLD_TX` set. -/
theorem plan_room_ok {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (pl : output.Plan)
    (cold : (c.incarnation.cold_mask.val &&& conn.COLD_TX.val) ≠ 0)
    (h : output.Conn.plan bR bM eR eM c = ok (.Segment pl)) : RoomOk c pl := by
  have ackTail : ∀ (c1 : conn.Conn B E), (do
      let o ← output.Conn.plan_ack bR bM eR eM c1
      output.segment_or_nothing o) = ok (.Segment pl) → RoomOk c pl := by
    intro c1 ht
    obtain ⟨o, ho, ht⟩ := bind_ok_inv ht; unfold output.segment_or_nothing at ht
    cases o with
    | none => cases ok_inj ht
    | some p =>
      obtain rfl := output.Planned.Segment.inj (ok_inj ht)
      exact roomOk_zero (TcpLayerTopTimersBurstSent.plan_ack_quiet bR bM eR eM c1 _ ho).1
  have synTail : ∀ (fl : U8), fl.val.testBit 2 = false → fl.val.testBit 0 = false →
      fl.val.testBit 1 = true → (do
      let o ← output.Conn.plan_syn bR bM eR eM c fl
      output.segment_or_nothing o) = ok (.Segment pl) → RoomOk c pl := by
    intro fl h2 h0 h1 ht
    obtain ⟨o, ho, ht⟩ := bind_ok_inv ht; unfold output.segment_or_nothing at ht
    cases o with
    | none => cases ok_inj ht
    | some p =>
      obtain rfl := output.Planned.Segment.inj (ok_inj ht)
      exact roomOk_zero (plan_syn_flag_facts bR bM eR eM c fl p h2 h0 h1 ho).2.2.1
  unfold output.Conn.plan at h
  cases hst : c.incarnation.state <;> simp only [hst] at h
  · exact ackTail c h
  · exact ackTail c h
  · exact synTail _ syn_bit2_false syn_bit0_false syn_bit1_true h
  · unfold output.Conn.plan_syn_received at h
    split at h
    · simp only [lift, bind_ok] at h
      exact synTail _ (or_bit2_false syn_bit2_false ack_bit2_false) (or_bit_false syn_bit0_false ack_bit0_false)
        (or_bit_true_left syn_bit1_true) h
    · obtain ⟨⟨f, b⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
      split at h
      · split at h
        · simp only [lift, bind_ok] at h
          obtain rfl := output.Planned.Segment.inj (ok_inj h)
          exact roomOk_zero rfl
        · exact ackTail _ h
      · exact ackTail _ h
  any_goals (
    unfold output.Conn.plan_open at h
    split at h
    · simp only [lift, bind_ok] at h
      exact synTail _ (or_bit2_false syn_bit2_false ack_bit2_false) (or_bit_false syn_bit0_false ack_bit0_false)
        (or_bit_true_left syn_bit1_true) h
    · obtain ⟨⟨r_res, b_res⟩, hrb, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
      have hr_eq : r_res = c.incarnation.resend := by
        cases hr : c.incarnation.resend <;> rw [hr] at hrb <;> exact (Prod.mk.inj (ok_inj hrb)).1.symm
      have hc_id : { c with incarnation.resend := r_res } = c := by rw [hr_eq]
      split at h
      · rw [hc_id] at h
        exact room_new bR bM eR eM c pl cold h
      · rw [hc_id] at h
        unfold output.Conn.plan_owed at h
        obtain ⟨op, hop, h⟩ := bind_ok_inv h
        cases op with
        | none => exact room_new bR bM eR eM c pl cold h
        | some p =>
          obtain ⟨sh, hsh, h⟩ := bind_ok_inv h
          split at h
          · obtain ⟨o1, ho1, h⟩ := bind_ok_inv h
            cases o1 with
            | none => cases ok_inj h
            | some a =>
              obtain rfl := output.Planned.Segment.inj (ok_inj h)
              exact roomOk_zero (TcpLayerTopTimersBurstSent.plan_ack_quiet bR bM eR eM c _ ho1).1
          · rename_i hns
            obtain rfl := output.Planned.Segment.inj (ok_inj h)
            unfold output.Conn.stamp_held at hsh
            obtain ⟨room, hroom, hsh⟩ := bind_ok_inv hsh
            obtain rfl := ok_inj hsh
            refine roomOk_of_room bR bM eR eM c p room hroom (fun hpos => ?_)
            have hp0 : p.text > 0#u64 := hpos
            have hnot : ¬ p.text > room := fun hg => hns (by simp [hp0, hg])
            have : ¬ room.val < p.text.val := hnot
            omega)
  all_goals exact ackTail c h

/-! ### Under the ECN timer hold no new sequence space goes (RFC 3168 section 6.1.2)

`HeldBelow`: while `ecn.timer_hold` is set, a planned segment that uses sequence space
starts below SND.MAX: `plan_ecn_hold` sends text only into `[SND.NXT, SND.MAX)` and the FIN
only once sent (`Fin::Sent(at)`, at < SND.MAX), a resend starts below SND.MAX, Limited
Transmit and the hot planner are not taken (`timer_hold` sets `COLD_TX`), and no SYN goes
(no hold while SND.UNA = ISS). -/

/-- The held planner fact, given the row invariants it reads (`ColdMaskSound`,
`RowReads.iss_guard`, `RowsInv.syn_una_iss_sync`, `RowReads.fin_past_iss`, the sequence
order and the SACK scoreboard bound), and, with `COLD_TX` set, the Timestamps byte
budget (`RoomOk`). -/
def HeldBelow {B E : Type}
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (pl : output.Plan) : Prop :=
  (c.incarnation.ecn.timer_hold = true →
  (c.incarnation.cold_mask.val &&& conn.COLD_TX.val) ≠ 0 →
  (c.incarnation.send.una = c.incarnation.send.iss → c.incarnation.ecn.timer_hold = false) →
  ((c.incarnation.state = .SynSent ∨ c.incarnation.state = .SynReceived) →
    c.incarnation.send.una = c.incarnation.send.iss) →
  (∀ at0 : U64, c.incarnation.send.fin = conn.Fin.Sent at0 → at0.val < c.incarnation.send.max.val) →
  c.incarnation.send.iss.val ≤ c.incarnation.send.una.val →
  c.incarnation.send.una.val ≤ c.incarnation.send.next.val →
  (c.incarnation.resend = conn.Resend.Lost →
    ∃ lw : PoolProofs.Lawful eR eM,
      TcpProtoSpec.SackRecovery.Apart (TcpLayerSackInv.boardOf (lw.view c.sacked.rows) c.sacked.len) ∧
      ∀ r ∈ TcpLayerSackInv.boardOf (lw.view c.sacked.rows) c.sacked.len, r.2 ≤ c.incarnation.send.max.val) →
  (0 < pl.text.val ∨ (pl.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8) →
  pl.seq.val < c.incarnation.send.max.val) ∧
  (PoolProofs.Lawful eR eM →
    c.incarnation.send.iss.val ≤ c.incarnation.send.una.val →
    c.incarnation.send.una.val ≤ c.incarnation.send.next.val →
    c.incarnation.send.next.val ≤ c.incarnation.send.max.val →
    (0 < pl.text.val ∨ (pl.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8) →
    c.incarnation.send.una.val ≤ pl.seq.val) ∧
  (PoolProofs.Lawful eR eM →
    c.incarnation.send.iss.val ≤ c.incarnation.send.una.val →
    c.incarnation.send.una.val ≤ c.incarnation.send.next.val →
    c.incarnation.send.next.val ≤ c.incarnation.send.max.val →
    (c.incarnation.send.una.val ≤ pl.seq.val ∧
      (c.incarnation.send.next.val ≤ pl.seq.val ∨ 0 < pl.text.val ∨
        (pl.flags &&& arrive.FIN) ≠ 0#u8)) ∨
      (pl.seq.val + 1 = c.incarnation.send.next.val ∧
        c.incarnation.send.max = c.incarnation.send.una ∧
        pl.text.val = 0 ∧ pl.flags = arrive.ACK)) ∧
  ((c.incarnation.cold_mask.val &&& conn.COLD_TX.val) ≠ 0 → RoomOk c pl) ∧
  (∀ lw : PoolProofs.Lawful eR eM, c.sacked.len.val ≤ (lw.view c.sacked.rows).length →
    c.incarnation.send.window.val = 0 →
    c.incarnation.send.una.val ≤ c.incarnation.send.next.val →
    c.incarnation.send.next.val ≤ c.incarnation.send.max.val →
    0 < pl.text.val → pl.text.val = 1 ∧ pl.seq = c.incarnation.send.una) ∧
  (c.incarnation.send.next = c.incarnation.send.iss →
    pl.flags.val.testBit 1 = true ∨ pl.seq = c.incarnation.send.max) ∧
  (c.incarnation.state = .SynReceived → c.incarnation.send.max = c.incarnation.send.iss →
    c.incarnation.send.una = c.incarnation.send.iss →
    c.incarnation.send.una.val ≤ c.incarnation.send.next.val →
    c.incarnation.send.next.val ≤ c.incarnation.send.max.val →
    pl.flags.val.testBit 1 = true) ∧
  (PoolProofs.Lawful eR eM →
    c.incarnation.send.iss.val ≤ c.incarnation.send.una.val →
    c.incarnation.send.una.val ≤ c.incarnation.send.next.val →
    c.incarnation.send.next.val ≤ c.incarnation.send.max.val →
    pl.text.val = 0 → (pl.flags &&& (arrive.SYN ||| arrive.FIN)) = 0#u8 →
    (pl.seq = c.incarnation.send.max ∧ c.incarnation.ack_owed = true) ∨
      (pl.seq.val + 1 = c.incarnation.send.next.val ∧
        c.incarnation.send.max = c.incarnation.send.una))

/-- **While SND.NXT = ISS the plan is the SYN or an acknowledgment at SND.MAX**: `plan_syn`
gives the SYN (or, unseated, `plan_ack`), and every other planner runs only past ISS
(`plan_open`, `plan_syn_received`: RFC 9293 section 3.4). -/
theorem plan_next_iss {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (pl : output.Plan)
    (h : output.Conn.plan bR bM eR eM c = ok (.Segment pl))
    (hni : c.incarnation.send.next = c.incarnation.send.iss) :
    pl.flags.val.testBit 1 = true ∨ pl.seq = c.incarnation.send.max := by
  have ackLeaf : ∀ p, output.Conn.plan_ack bR bM eR eM c = ok (some p) →
      p.seq = c.incarnation.send.max := by
    intro p ho
    unfold output.Conn.plan_ack at ho
    obtain ⟨_, _, ho⟩ := bind_ok_inv ho
    split at ho
    · obtain rfl := Option.some.inj (ok_inj ho); rfl
    · cases ok_inj ho
  have ackTail : (do
      let o ← output.Conn.plan_ack bR bM eR eM c
      output.segment_or_nothing o) = ok (.Segment pl) →
      pl.flags.val.testBit 1 = true ∨ pl.seq = c.incarnation.send.max := by
    intro ht
    obtain ⟨o, ho, ht⟩ := bind_ok_inv ht; unfold output.segment_or_nothing at ht
    cases o with
    | none => cases ok_inj ht
    | some p =>
      obtain rfl := output.Planned.Segment.inj (ok_inj ht)
      exact Or.inr (ackLeaf _ ho)
  have synTail : ∀ (fl : U8), fl.val.testBit 1 = true → (do
      let o ← output.Conn.plan_syn bR bM eR eM c fl
      output.segment_or_nothing o) = ok (.Segment pl) →
      pl.flags.val.testBit 1 = true ∨ pl.seq = c.incarnation.send.max := by
    intro fl h1 ht
    obtain ⟨o, ho, ht⟩ := bind_ok_inv ht; unfold output.segment_or_nothing at ht
    cases o with
    | none => cases ok_inj ht
    | some p =>
      obtain rfl := output.Planned.Segment.inj (ok_inj ht)
      unfold output.Conn.plan_syn at ho
      split at ho <;> (obtain rfl := Option.some.inj (ok_inj ho); exact Or.inl h1)
  unfold output.Conn.plan at h
  cases hst : c.incarnation.state <;> simp only [hst] at h
  · exact ackTail h
  · exact ackTail h
  · exact synTail _ syn_bit1_true h
  · unfold output.Conn.plan_syn_received at h
    split at h
    · simp only [lift, bind_ok] at h
      exact synTail _ (or_bit_true_left syn_bit1_true) h
    · rename_i hne; exact absurd hni hne
  any_goals (
    unfold output.Conn.plan_open at h
    split at h
    · simp only [lift, bind_ok] at h
      exact synTail _ (or_bit_true_left syn_bit1_true) h
    · rename_i hne; exact absurd hni hne)
  all_goals exact ackTail h

private theorem quiet_not_occ {pl : output.Plan} (t : pl.text = 0#u64)
    (f : (pl.flags &&& (arrive.SYN ||| arrive.FIN)) = 0#u8)
    (occ : 0 < pl.text.val ∨ (pl.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8) : False := by
  rcases occ with p | p
  · rw [t] at p; exact Nat.lt_irrefl 0 p
  · exact p f

private theorem syn_fin_zero_of_bits (flags : U8) (b0 : flags.val.testBit 0 = false)
    (b1 : flags.val.testBit 1 = false) : (flags &&& (arrive.SYN ||| arrive.FIN)) = 0#u8 := by
  apply UScalar.eq_of_val_eq
  rw [UScalar.val_and, UScalar.val_or]
  have hs : arrive.SYN.val = 2 := by unfold arrive.SYN; rfl
  have hf : arrive.FIN.val = 1 := by unfold arrive.FIN; rfl
  rw [hs, hf]
  show flags.val &&& (2 ||| 1) = 0
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.zero_testBit]
  rcases i with _ | _ | i
  · simp [b0]
  · simp [b1]
  · have h3 : Nat.testBit 3 (i + 1 + 1) = false :=
      Nat.testBit_eq_false_of_lt (by
        calc 3 < 2 ^ 2 := by decide
          _ ≤ 2 ^ (i + 1 + 1) := Nat.pow_le_pow_right (by decide) (by omega))
    have h21 : (2 ||| 1 : Nat) = 3 := by decide
    simp [h21, h3]

private theorem plan_ack_not_occ {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (p : output.Plan)
    (ho : output.Conn.plan_ack bR bM eR eM c = ok (some p))
    (occ : 0 < p.text.val ∨ (p.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8) : False := by
  obtain ⟨t, f⟩ := TcpLayerTopTimersBurstSent.plan_ack_quiet bR bM eR eM c p ho
  exact quiet_not_occ t f occ

private theorem held_ecn_hold {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (u : U64) (pl : output.Plan)
    (finLt : ∀ at0 : U64, c.incarnation.send.fin = conn.Fin.Sent at0 → at0.val < c.incarnation.send.max.val)
    (occ : 0 < pl.text.val ∨ (pl.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8)
    (h : output.Conn.plan_ecn_hold bR bM eR eM c u = ok (.Segment pl)) :
    pl.seq.val < c.incarnation.send.max.val := by
  have finNext : ∀ b : Bool, output.Conn.fin_goes bR bM eR eM c 0#u64 u = ok b →
      (TcpLayerTopTimersPlan.finSent c && b) = true →
      c.incarnation.send.next.val < c.incarnation.send.max.val := by
    intro b hfg hsb
    obtain ⟨hs, rfl⟩ := (Bool.and_eq_true _ _).mp hsb
    unfold TcpLayerTopTimersPlan.finSent at hs
    cases hc : c.incarnation.send.fin with
    | None => rw [hc] at hs; cases hs
    | Queued => rw [hc] at hs; cases hs
    | Sent at0 =>
      have hle := fin_goes_sent_le bR bM eR eM c 0#u64 u at0 hfg hc
      have hlt := finLt at0 hc
      omega
  have htail :
      (do
        let b ← output.Conn.fin_goes bR bM eR eM c 0#u64 u
        if TcpLayerTopTimersPlan.finSent c && b then do
          let i2 ← lift (arrive.ACK ||| arrive.FIN)
          ok (output.Planned.Segment { seq := c.incarnation.send.next, text := 0#u64, flags := i2 })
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
      pl.seq.val < c.incarnation.send.max.val := by
    intro ht
    obtain ⟨bf, hfg, ht⟩ := bind_ok_inv ht
    split at ht
    · rename_i hsb
      simp only [lift, bind_ok] at ht
      obtain rfl := output.Planned.Segment.inj (ok_inj ht)
      exact finNext bf hfg hsb
    · obtain ⟨_, _, ht⟩ := bind_ok_inv ht
      split at ht
      · obtain ⟨_, _, ht⟩ := bind_ok_inv ht
        obtain rfl := output.Planned.Segment.inj (ok_inj ht)
        exact (quiet_not_occ rfl ack_no_syn_fin occ).elim
      · obtain ⟨o, ho, ht⟩ := bind_ok_inv ht
        cases o with
        | none => by_cases hu : u > 0#u64 <;> simp [hu] at ht
        | some p =>
          obtain rfl := output.Planned.Segment.inj (ok_inj ht)
          exact (plan_ack_not_occ bR bM eR eM c _ ho occ).elim
  rw [TcpLayerTopTimersPlan.plan_ecn_hold_eq] at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨room, hroom, h⟩ := bind_ok_inv h
  obtain ⟨room', hroom', hroomv⟩ :=
    ok_of_spec (TcpLayerAcceptable.sub0_spec c.incarnation.send.max c.incarnation.send.next)
  rw [hroom] at hroom'; obtain rfl := ok_inj hroom'
  split at h
  · rename_i hcond
    have hpos : 0 < room.val := by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      exact hcond.1.1.1
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    split at h
    · obtain ⟨_, _, h⟩ := bind_ok_inv h
      simp only [lift, bind_ok] at h
      split at h <;>
        (obtain rfl := output.Planned.Segment.inj (ok_inj h)
         show c.incarnation.send.next.val < c.incarnation.send.max.val
         omega)
    · exact htail h
  · exact htail h

private theorem held_new_tx {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (u : U64) (counted : Bool) (pl : output.Plan)
    (hold : c.incarnation.ecn.timer_hold = true)
    (finLt : ∀ at0 : U64, c.incarnation.send.fin = conn.Fin.Sent at0 → at0.val < c.incarnation.send.max.val)
    (occ : 0 < pl.text.val ∨ (pl.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8)
    (h : output.Conn.plan_new_tx bR bM eR eM c u counted = ok (.Segment pl)) :
    pl.seq.val < c.incarnation.send.max.val := by
  unfold output.Conn.plan_new_tx at h
  split at h
  · exact held_ecn_hold bR bM eR eM c u pl finLt occ h
  · rename_i hnh; exact (hnh hold).elim

private theorem held_new_cold {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (u : U64) (pl : output.Plan)
    (h : output.Conn.plan_new_cold bR bM eR eM c u = ok (.Segment pl))
    (hold : c.incarnation.ecn.timer_hold = true)
    (cold : (c.incarnation.cold_mask.val &&& conn.COLD_TX.val) ≠ 0)
    (finLt : ∀ at0 : U64, c.incarnation.send.fin = conn.Fin.Sent at0 → at0.val < c.incarnation.send.max.val)
    (occ : 0 < pl.text.val ∨ (pl.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8) :
    pl.seq.val < c.incarnation.send.max.val := by
  have tail := TcpLayerTopTimersBurstSent.textColdTail_of_tx c.incarnation.cold_mask cold
  unfold output.Conn.plan_new_cold at h
  obtain ⟨o, ho, h⟩ := bind_ok_inv h
  cases o with
  | some p =>
    obtain ⟨bounds, _, _⟩ := TcpLayerSegmentOut.plan_limited_transmit_bounds bR bM eR eM c u p ho
    have free : c.incarnation.ecn.timer_hold = false := bounds.2.2.1
    rw [hold] at free; cases free
  | none =>
    simp only [lift, bind_ok] at h
    split at h
    · rename_i hiw
      unfold output.Conn.plan_new_initial at h
      simp only [lift, bind_ok] at h
      split at h
      · exact held_new_tx bR bM eR eM c u true pl hold finLt occ h
      · rename_i htx
        have hz : c.incarnation.cold_mask &&& conn.COLD_TX = 0#u8 := by
          by_contra hne; exact htx (bne_iff_ne.mpr hne)
        exact (tail.2 ⟨bne_iff_ne.mp hiw, hz⟩).elim
    · exact held_new_tx bR bM eR eM c u false pl hold finLt occ h

private theorem held_new {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (pl : output.Plan)
    (hold : c.incarnation.ecn.timer_hold = true)
    (cold : (c.incarnation.cold_mask.val &&& conn.COLD_TX.val) ≠ 0)
    (finLt : ∀ at0 : U64, c.incarnation.send.fin = conn.Fin.Sent at0 → at0.val < c.incarnation.send.max.val)
    (occ : 0 < pl.text.val ∨ (pl.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8)
    (h : output.Conn.plan_new bR bM eR eM c = ok (.Segment pl)) :
    pl.seq.val < c.incarnation.send.max.val := by
  have tail := TcpLayerTopTimersBurstSent.textColdTail_of_tx c.incarnation.cold_mask cold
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
        exact (plan_ack_not_occ bR bM eR eM _ _ ho occ).elim
    · simp only [lift, bind_ok] at h
      have hf_eq : f = c.incarnation.send.fin := by
        cases h0 : c.incarnation.send.fin <;> simp_all
      split at h
      · have hr := held_new_cold bR bM eR eM _ u pl h hold cold
          (fun at0 hs => finLt at0 (by rw [← hf_eq]; exact hs)) occ
        exact hr
      · rename_i hnc; exact (hnc tail.1).elim
  · simp only [lift, bind_ok] at h
    split at h
    · exact held_new_cold bR bM eR eM _ u pl h hold cold finLt occ
    · rename_i hnc; exact (hnc tail.1).elim

private theorem held_resend {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (p : output.Plan)
    (finLt : ∀ at0 : U64, c.incarnation.send.fin = conn.Fin.Sent at0 → at0.val < c.incarnation.send.max.val)
    (hlost : c.incarnation.resend = conn.Resend.Lost →
      ∃ lw : PoolProofs.Lawful eR eM,
        TcpProtoSpec.SackRecovery.Apart (TcpLayerSackInv.boardOf (lw.view c.sacked.rows) c.sacked.len) ∧
        ∀ r ∈ TcpLayerSackInv.boardOf (lw.view c.sacked.rows) c.sacked.len, r.2 ≤ c.incarnation.send.max.val)
    (occ : 0 < p.text.val ∨ (p.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8)
    (h : output.Conn.plan_resend bR bM eR eM c = ok (some p)) :
    p.seq.val < c.incarnation.send.max.val := by
  obtain ⟨_, b1, finSent, finAt, _⟩ := plan_resend_flag_facts bR bM eR eM c p h
  by_cases tp : 0 < p.text.val
  · unfold output.Conn.plan_resend at h
    obtain ⟨⟨r, b⟩, hrb, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
    split at h
    · rename_i hbt
      have lost : c.incarnation.resend = conn.Resend.Lost := by
        cases hc : c.incarnation.resend <;> rw [hc] at hrb <;>
          obtain ⟨_, hbv⟩ := Prod.mk.inj (ok_inj hrb) <;> simp_all
      obtain ⟨lw, hap, hle⟩ := hlost lost
      have hpl := TcpLayerSackRecovery.plan_lost_within bR bM eR eM lw _ p h hap hle
      try simp only [conn.Conn.send] at hpl
      omega
    · have hok := TcpLayerSegmentOut.plan_first_ok bR bM eR eM _ p h
      have := hok.2.1
      try dsimp only at this
      omega
  · have t0 : p.text = 0#u64 := by
      apply UScalar.eq_of_val_eq; show p.text.val = 0; omega
    by_cases f0 : p.flags.val.testBit 0 = true
    · obtain ⟨at0, hs⟩ := finSent f0
      have e := finAt f0 at0 hs
      have lt := finLt at0 hs
      omega
    · exact (quiet_not_occ t0 (syn_fin_zero_of_bits p.flags (by simpa using f0) b1) occ).elim

/-- **`HeldBelow` for `output.Conn.plan`**: under the ECN timer hold a planned segment that uses
sequence space starts below SND.MAX. -/
theorem plan_held_below {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (pl : output.Plan)
    (h : output.Conn.plan bR bM eR eM c = ok (.Segment pl)) :
    HeldBelow eR eM c pl := by
  refine ⟨?_, fun lw hiss hun hnm occ =>
    TcpLayerTopTimersOfferRow.plan_segment_occupies_una_le bR bM eR eM lw c pl hiss hun hnm h
      (by rcases occ with p | p <;> simp [p]),
    fun lw hiss hun hnm => TcpLayerTopTimersOfferRow.plan_segment_seq_ge bR bM eR eM lw c pl hiss hun hnm h,
    fun cold => plan_room_ok bR bM eR eM c pl cold h,
    fun lw hlen hw hun hnm hpos =>
      TcpLayerTopTimersPlanZeroWindow.plan_zero_window_una lw h hlen hw hun hnm hpos,
    plan_next_iss bR bM eR eM c pl h,
    fun hsr hmax huna hun hnm => by
      have hni : c.incarnation.send.next = c.incarnation.send.iss := by
        apply UScalar.eq_of_val_eq
        have h1 : c.incarnation.send.max.val = c.incarnation.send.iss.val := congrArg UScalar.val hmax
        have h2 : c.incarnation.send.una.val = c.incarnation.send.iss.val := congrArg UScalar.val huna
        omega
      unfold output.Conn.plan at h
      rw [hsr] at h
      unfold output.Conn.plan_syn_received at h
      rw [ite_eq_left hni] at h
      simp only [lift, bind_ok] at h
      obtain ⟨o, ho, h⟩ := bind_ok_inv h
      unfold output.segment_or_nothing at h
      cases o with
      | none => cases ok_inj h
      | some p =>
        obtain rfl := output.Planned.Segment.inj (ok_inj h)
        unfold output.Conn.plan_syn at ho
        rw [ite_eq_left hni] at ho
        obtain rfl := Option.some.inj (ok_inj ho)
        exact or_bit_true_left syn_bit1_true,
    fun lw hiss hun hnm htext hsf =>
      TcpLayerTopTimersOfferRow.plan_segment_quiet bR bM eR eM lw c pl hiss hun hnm h htext hsf⟩
  intro hold cold issFree synUna finLt hiss_una huna_next hlost occ
  have notIss : c.incarnation.send.una ≠ c.incarnation.send.iss := fun e => by
    rw [issFree e] at hold; cases hold
  have openState : ∀ (st : conn.State), c.incarnation.state = st →
      (st = .SynSent ∨ st = .SynReceived) → False := fun st hst hs =>
    notIss (synUna (by rw [hst]; exact hs))
  unfold output.Conn.plan at h
  cases hst : c.incarnation.state <;> simp only [hst] at h
  · obtain ⟨o, ho, h⟩ := bind_ok_inv h; unfold output.segment_or_nothing at h
    cases o with
    | none => cases ok_inj h
    | some p => obtain rfl := output.Planned.Segment.inj (ok_inj h); exact (plan_ack_not_occ bR bM eR eM c _ ho occ).elim
  · obtain ⟨o, ho, h⟩ := bind_ok_inv h; unfold output.segment_or_nothing at h
    cases o with
    | none => cases ok_inj h
    | some p => obtain rfl := output.Planned.Segment.inj (ok_inj h); exact (plan_ack_not_occ bR bM eR eM c _ ho occ).elim
  · exact (openState _ hst (Or.inl rfl)).elim
  · exact (openState _ hst (Or.inr rfl)).elim
  any_goals (
    unfold output.Conn.plan_open at h
    split at h
    · rename_i hni
      have : c.incarnation.send.una = c.incarnation.send.iss := by
        apply UScalar.eq_of_val_eq
        have := congrArg UScalar.val hni
        omega
      exact (notIss this).elim
    · obtain ⟨⟨r_res, b_res⟩, hrb, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
      have hr_eq : r_res = c.incarnation.resend := by
        cases hr : c.incarnation.resend <;> rw [hr] at hrb <;> exact (Prod.mk.inj (ok_inj hrb)).1.symm
      have hc_id : { c with incarnation.resend := r_res } = c := by rw [hr_eq]
      split at h
      · rw [hc_id] at h
        exact held_new bR bM eR eM c pl hold cold finLt occ h
      · rw [hc_id] at h
        unfold output.Conn.plan_owed at h
        obtain ⟨op, hop, h⟩ := bind_ok_inv h
        cases op with
        | none => exact held_new bR bM eR eM c pl hold cold finLt occ h
        | some p =>
          obtain ⟨_, _, h⟩ := bind_ok_inv h
          split at h
          · obtain ⟨o1, ho1, h⟩ := bind_ok_inv h
            cases o1 with
            | none => cases ok_inj h
            | some a =>
              obtain rfl := output.Planned.Segment.inj (ok_inj h)
              exact (plan_ack_not_occ bR bM eR eM c _ ho1 occ).elim
          · obtain rfl := output.Planned.Segment.inj (ok_inj h)
            exact held_resend bR bM eR eM c _ finLt hlost occ hop)
  · obtain ⟨o, ho, h⟩ := bind_ok_inv h; unfold output.segment_or_nothing at h
    cases o with
    | none => cases ok_inj h
    | some p => obtain rfl := output.Planned.Segment.inj (ok_inj h); exact (plan_ack_not_occ bR bM eR eM c _ ho occ).elim

/-- An owed acknowledgment uses no sequence space: `HeldBelow` holds vacuously. -/
theorem plan_ack_held_below {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (p : output.Plan)
    (ho : output.Conn.plan_ack bR bM eR eM c = ok (some p))
    (hnsr : c.incarnation.state = .SynReceived → c.incarnation.send.max = c.incarnation.send.iss →
      c.incarnation.send.una = c.incarnation.send.iss →
      c.incarnation.send.una.val ≤ c.incarnation.send.next.val →
      c.incarnation.send.next.val ≤ c.incarnation.send.max.val → False) :
    HeldBelow eR eM c p :=
  ⟨fun _ _ _ _ _ _ _ _ occ => (plan_ack_not_occ bR bM eR eM c p ho occ).elim,
    fun _ _ _ _ occ => (plan_ack_not_occ bR bM eR eM c p ho occ).elim,
    (fun _ _ hun hnm => by
      left
      unfold output.Conn.plan_ack at ho
      obtain ⟨_, _, ho⟩ := bind_ok_inv ho
      split at ho
      · obtain rfl := Option.some.inj (ok_inj ho)
        dsimp only; exact ⟨by omega, Or.inl hnm⟩
      · cases ok_inj ho),
    fun _ => roomOk_zero (TcpLayerTopTimersBurstSent.plan_ack_quiet bR bM eR eM c p ho).1,
    fun _ _ _ _ _ hpos => absurd hpos (by
      rw [(TcpLayerTopTimersBurstSent.plan_ack_quiet bR bM eR eM c p ho).1]; decide),
    fun _ => Or.inr (by
      unfold output.Conn.plan_ack at ho
      obtain ⟨_, _, ho⟩ := bind_ok_inv ho
      split at ho
      · obtain rfl := Option.some.inj (ok_inj ho); rfl
      · cases ok_inj ho),
    fun hsr hmax huna hun hnm => False.elim (hnsr hsr hmax huna hun hnm),
    fun _ _ _ _ _ _ => Or.inl (by
      unfold output.Conn.plan_ack at ho
      obtain ⟨_, _, ho⟩ := bind_ok_inv ho
      split at ho
      · rename_i hc
        obtain rfl := Option.some.inj (ok_inj ho)
        simp only [Bool.and_eq_true] at hc
        exact ⟨rfl, hc.1⟩
      · cases ok_inj ho)⟩

/-- The Timestamps byte budget only grows as the row's clock steps forward. -/
theorem roomOk_now_mono {B E : Type} {c : conn.Conn B E} {pl : output.Plan} (clk : U64)
    (hle : c.now.val ≤ clk.val) (h : RoomOk c pl) : RoomOk { c with now := clk } pl := by
  intro hon hpos
  have h0 := h hon hpos
  show pl.text.val + (if c.incarnation.send_cold.ts_bytes_at.val < clk.val then 0
    else c.incarnation.send_cold.ts_bytes.val) ≤ 2147483647
  split_ifs at h0 ⊢ <;> omega

/-- `HeldBelow` survives the plan's clock step (`plan_row`: `now := max now row.now`). -/
theorem heldBelow_now_mono {B E : Type}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {c : conn.Conn B E} {pl : output.Plan} (clk : U64)
    (hle : c.now.val ≤ clk.val) (h : HeldBelow eR eM c pl) : HeldBelow eR eM { c with now := clk } pl :=
  ⟨h.1, h.2.1, h.2.2.1, fun cold => roomOk_now_mono clk hle (h.2.2.2.1 cold), h.2.2.2.2.1, h.2.2.2.2.2.1,
    h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩

/-! ### PSH on every plan with text (RFC 9293 section 3.9.1.2, MUST-61)

Every planner that plans text sets PSH (`ACK | PSH`, or `ACK` only when it plans no text):
`plan_again`, `plan_new_text`, the persist probe, Limited Transmit, the ECN-held text and the
first resend; the SYN, the FIN alone, the keep-alive and `plan_ack` plan no text. -/

/-- A plan with text has PSH. -/
def PshOk (pl : output.Plan) : Prop := 0 < pl.text.val → pl.flags.val.testBit 3 = true

private theorem pshOk_zero {pl : output.Plan} (t : pl.text = 0#u64) : PshOk pl := by
  intro hpos
  rw [t] at hpos
  exact absurd hpos (by decide)

private theorem ackPsh_bit3 : (arrive.ACK ||| arrive.PSH).val.testBit 3 = true := by
  unfold arrive.ACK arrive.PSH; decide

private theorem psh_sel {text : U64} {fl : U8}
    (hfl : (if text > 0#u64 then ok (arrive.ACK ||| arrive.PSH) else ok arrive.ACK) = (ok fl : Result U8)) :
    0 < text.val → fl.val.testBit 3 = true := by
  intro hpos
  split at hfl
  · rw [← ok_inj hfl]; exact ackPsh_bit3
  · rename_i hn; exact absurd (show text > 0#u64 from hpos) hn

private theorem psh_again {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (start text : U64) (p : output.Plan)
    (h : output.Conn.plan_again bR bM eR eM c start text = ok p) : PshOk p := by
  unfold output.Conn.plan_again at h
  obtain ⟨fin, _, h⟩ := bind_ok_inv h
  obtain ⟨fl, hfl, h⟩ := bind_ok_inv h
  have hsel := psh_sel hfl
  cases fin with
  | true =>
    simp only [↓reduceIte, lift, bind_ok] at h
    obtain rfl := ok_inj h
    exact fun hp => or_bit_true_left (hsel hp)
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain rfl := ok_inj h
    exact fun hp => hsel hp

private theorem psh_limited_transmit {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (u : U64) (p : output.Plan)
    (h : output.Conn.plan_limited_transmit bR bM eR eM c u = ok (some p)) : PshOk p := by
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
      exact fun _ => ackPsh_bit3

/-- The tail every new-data planner falls back to: the FIN alone, the keep-alive or `plan_ack`. -/
private theorem psh_quiet_tail {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c c1 : conn.Conn B E) (u : U64) (s : conn.Sending) (pl : output.Plan)
    (h : (do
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
            | some p => ok (output.Planned.Segment p)) = ok (.Segment pl)) : PshOk pl := by
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  split at h
  · obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain rfl := output.Planned.Segment.inj (ok_inj h)
    exact pshOk_zero rfl
  · obtain ⟨o, ho, h⟩ := bind_ok_inv h
    cases o with
    | none => by_cases hu : u > 0#u64 <;> simp [hu] at h
    | some p =>
      obtain rfl := output.Planned.Segment.inj (ok_inj h)
      exact pshOk_zero (TcpLayerTopTimersBurstSent.plan_ack_quiet bR bM eR eM c1 _ ho).1

private theorem psh_new_text {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (u text : U64) (pl : output.Plan)
    (h : output.Conn.plan_new_text bR bM eR eM c u text = ok (.Segment pl)) : PshOk pl := by
  unfold output.Conn.plan_new_text at h
  obtain ⟨fin, _, h⟩ := bind_ok_inv h
  split at h
  · obtain ⟨fl, hfl, h⟩ := bind_ok_inv h
    have hsel := psh_sel hfl
    cases fin with
    | true =>
      simp only [↓reduceIte, lift, bind_ok] at h
      obtain rfl := output.Planned.Segment.inj (ok_inj h)
      exact fun hp => or_bit_true_left (hsel hp)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain rfl := output.Planned.Segment.inj (ok_inj h)
      exact fun hp => hsel hp
  · obtain ⟨_, _, h⟩ := bind_ok_inv h
    split at h
    · obtain ⟨_, _, h⟩ := bind_ok_inv h
      simp only [lift, bind_ok] at h
      split at h
      · obtain rfl := output.Planned.Segment.inj (ok_inj h)
        exact fun _ => ackPsh_bit3
      · obtain rfl := output.Planned.Segment.inj (ok_inj h)
        exact fun _ => ackPsh_bit3
    · exact psh_quiet_tail bR bM eR eM c c u c.incarnation.send pl h

private theorem psh_ecn_hold {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (u : U64) (pl : output.Plan)
    (h : output.Conn.plan_ecn_hold bR bM eR eM c u = ok (.Segment pl)) : PshOk pl := by
  have htail :
      (do
        let b ← output.Conn.fin_goes bR bM eR eM c 0#u64 u
        if TcpLayerTopTimersPlan.finSent c && b then do
          let i2 ← lift (arrive.ACK ||| arrive.FIN)
          ok (output.Planned.Segment { seq := c.incarnation.send.next, text := 0#u64, flags := i2 })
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
      PshOk pl := by
    intro ht
    obtain ⟨_, _, ht⟩ := bind_ok_inv ht
    split at ht
    · simp only [lift, bind_ok] at ht
      obtain rfl := output.Planned.Segment.inj (ok_inj ht)
      exact pshOk_zero rfl
    · exact psh_quiet_tail bR bM eR eM c c u c.incarnation.send pl ht
  rw [TcpLayerTopTimersPlan.plan_ecn_hold_eq] at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  split at h
  · obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    split at h
    · obtain ⟨_, _, h⟩ := bind_ok_inv h
      simp only [lift, bind_ok] at h
      split at h
      · obtain rfl := output.Planned.Segment.inj (ok_inj h)
        exact fun _ => or_bit_true_left ackPsh_bit3
      · obtain rfl := output.Planned.Segment.inj (ok_inj h)
        exact fun _ => ackPsh_bit3
    · exact htail h
  · exact htail h

private theorem psh_new_tx {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (u : U64) (counted : Bool) (pl : output.Plan)
    (h : output.Conn.plan_new_tx bR bM eR eM c u counted = ok (.Segment pl)) : PshOk pl := by
  have hpersist : ∀ (c1 : conn.Conn B E) (s : conn.Sending) (mss ts_room : U64) (cond : Bool),
      (do
        let b1 ← seq.reached c.incarnation.timers.persist c.now
        if ((((cond && b1) && (s.max = s.una)) && (u > 0#u64)) && (mss > 0#u64)) && (ts_room > 0#u64) then do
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
      PshOk pl := by
    intro c1 s mss ts_room cond hp
    obtain ⟨_, _, hp⟩ := bind_ok_inv hp
    split at hp
    · obtain ⟨_, _, hp⟩ := bind_ok_inv hp
      obtain ⟨_, _, hp⟩ := bind_ok_inv hp
      simp only [lift, bind_ok] at hp
      split at hp
      · obtain rfl := output.Planned.Segment.inj (ok_inj hp)
        exact fun _ => ackPsh_bit3
      · obtain rfl := output.Planned.Segment.inj (ok_inj hp)
        exact fun _ => ackPsh_bit3
    · exact psh_quiet_tail bR bM eR eM c c1 u s pl hp
  unfold output.Conn.plan_new_tx at h
  split at h
  · exact psh_ecn_hold bR bM eR eM c u pl h
  · obtain ⟨mss, _, h⟩ := bind_ok_inv h
    obtain ⟨ts_room, _, h⟩ := bind_ok_inv h
    obtain ⟨⟨r, in_fast⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
    obtain ⟨hold, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    split at h
    · obtain ⟨⟨s, r1, text⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
      obtain ⟨fin, _, h⟩ := bind_ok_inv h
      split at h
      · obtain ⟨fl, hfl, h⟩ := bind_ok_inv h
        have hsel := psh_sel hfl
        cases fin with
        | true =>
          simp only [↓reduceIte, lift, bind_ok] at h
          obtain rfl := output.Planned.Segment.inj (ok_inj h)
          exact fun hp => or_bit_true_left (hsel hp)
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at h
          obtain rfl := output.Planned.Segment.inj (ok_inj h)
          exact fun hp => hsel hp
      · exact hpersist _ s mss ts_room _ h
    · exact hpersist _ c.incarnation.send mss ts_room _ h

private theorem psh_new_cold {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (u : U64) (pl : output.Plan)
    (h : output.Conn.plan_new_cold bR bM eR eM c u = ok (.Segment pl)) : PshOk pl := by
  unfold output.Conn.plan_new_cold at h
  obtain ⟨o, ho, h⟩ := bind_ok_inv h
  cases o with
  | some p =>
    obtain rfl := output.Planned.Segment.inj (ok_inj h)
    exact psh_limited_transmit bR bM eR eM c u p ho
  | none =>
    simp only [lift, bind_ok] at h
    split at h
    · unfold output.Conn.plan_new_initial at h
      simp only [lift, bind_ok] at h
      split at h
      · exact psh_new_tx bR bM eR eM c u true pl h
      · obtain ⟨⟨a, text⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
        exact psh_new_text bR bM eR eM _ u text pl h
    · exact psh_new_tx bR bM eR eM c u false pl h

private theorem psh_new {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (pl : output.Plan)
    (h : output.Conn.plan_new bR bM eR eM c = ok (.Segment pl)) : PshOk pl := by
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
        exact pshOk_zero (TcpLayerTopTimersBurstSent.plan_ack_quiet bR bM eR eM _ _ ho).1
    · simp only [lift, bind_ok] at h
      split at h
      · exact psh_new_cold bR bM eR eM _ u pl h
      · obtain ⟨⟨a, text⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
        exact psh_new_text bR bM eR eM _ u text pl h
  · simp only [lift, bind_ok] at h
    split at h
    · exact psh_new_cold bR bM eR eM _ u pl h
    · obtain ⟨⟨a, text⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
      exact psh_new_text bR bM eR eM _ u text pl h

private theorem psh_resend {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (p : output.Plan)
    (h : output.Conn.plan_resend bR bM eR eM c = ok (some p)) : PshOk p := by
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
        exact psh_again bR bM eR eM _ _ _ p0 hp0
  · unfold output.Conn.plan_first at h
    obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    split at h
    · obtain ⟨fl, hfl, h⟩ := bind_ok_inv h
      have efl : fl = arrive.ACK ||| arrive.PSH := by
        simp only [lift] at hfl; exact (ok_inj hfl).symm
      obtain rfl := Option.some.inj (ok_inj h)
      subst efl
      exact fun _ => ackPsh_bit3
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
      exact psh_again bR bM eR eM _ _ _ p0 hp0

/-- **PSH on every plan with text** (`output.Conn.plan`). -/
theorem plan_psh {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (pl : output.Plan)
    (h : output.Conn.plan bR bM eR eM c = ok (.Segment pl)) : PshOk pl := by
  have ackTail : ∀ (c1 : conn.Conn B E), (do
      let o ← output.Conn.plan_ack bR bM eR eM c1
      output.segment_or_nothing o) = ok (.Segment pl) → PshOk pl := by
    intro c1 ht
    obtain ⟨o, ho, ht⟩ := bind_ok_inv ht; unfold output.segment_or_nothing at ht
    cases o with
    | none => cases ok_inj ht
    | some p =>
      obtain rfl := output.Planned.Segment.inj (ok_inj ht)
      exact pshOk_zero (TcpLayerTopTimersBurstSent.plan_ack_quiet bR bM eR eM c1 _ ho).1
  have synTail : ∀ (fl : U8), fl.val.testBit 2 = false → fl.val.testBit 0 = false →
      fl.val.testBit 1 = true → (do
      let o ← output.Conn.plan_syn bR bM eR eM c fl
      output.segment_or_nothing o) = ok (.Segment pl) → PshOk pl := by
    intro fl h2 h0 h1 ht
    obtain ⟨o, ho, ht⟩ := bind_ok_inv ht; unfold output.segment_or_nothing at ht
    cases o with
    | none => cases ok_inj ht
    | some p =>
      obtain rfl := output.Planned.Segment.inj (ok_inj ht)
      exact pshOk_zero (plan_syn_flag_facts bR bM eR eM c fl p h2 h0 h1 ho).2.2.1
  unfold output.Conn.plan at h
  cases hst : c.incarnation.state <;> simp only [hst] at h
  · exact ackTail c h
  · exact ackTail c h
  · exact synTail _ syn_bit2_false syn_bit0_false syn_bit1_true h
  · unfold output.Conn.plan_syn_received at h
    split at h
    · simp only [lift, bind_ok] at h
      exact synTail _ (or_bit2_false syn_bit2_false ack_bit2_false) (or_bit_false syn_bit0_false ack_bit0_false)
        (or_bit_true_left syn_bit1_true) h
    · obtain ⟨⟨f, b⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
      split at h
      · split at h
        · simp only [lift, bind_ok] at h
          obtain rfl := output.Planned.Segment.inj (ok_inj h)
          exact pshOk_zero rfl
        · exact ackTail _ h
      · exact ackTail _ h
  any_goals (
    unfold output.Conn.plan_open at h
    split at h
    · simp only [lift, bind_ok] at h
      exact synTail _ (or_bit2_false syn_bit2_false ack_bit2_false) (or_bit_false syn_bit0_false ack_bit0_false)
        (or_bit_true_left syn_bit1_true) h
    · obtain ⟨⟨r_res, b_res⟩, hrb, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
      split at h
      · exact psh_new bR bM eR eM _ pl h
      · unfold output.Conn.plan_owed at h
        obtain ⟨op, hop, h⟩ := bind_ok_inv h
        cases op with
        | none => exact psh_new bR bM eR eM _ pl h
        | some p =>
          obtain ⟨sh, hsh, h⟩ := bind_ok_inv h
          split at h
          · obtain ⟨o1, ho1, h⟩ := bind_ok_inv h
            cases o1 with
            | none => cases ok_inj h
            | some a =>
              obtain rfl := output.Planned.Segment.inj (ok_inj h)
              exact pshOk_zero (TcpLayerTopTimersBurstSent.plan_ack_quiet bR bM eR eM _ _ ho1).1
          · obtain rfl := output.Planned.Segment.inj (ok_inj h)
            exact psh_resend bR bM eR eM _ p hop)
  all_goals exact ackTail c h

private theorem syn_ack_has_ack : ((arrive.SYN ||| arrive.ACK) &&& arrive.ACK) ≠ 0#u8 := by
  unfold arrive.SYN arrive.ACK; decide

/-- **Unconditional `PlanFlagFacts` for `output.Conn.plan`**. -/
theorem plan_flag_facts {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (pl : output.Plan)
    (h : output.Conn.plan bR bM eR eM c = ok (.Segment pl)) :
    PlanFlagFacts c pl := by
  have hpsh := plan_psh bR bM eR eM c pl h
  unfold output.Conn.plan at h
  cases hst : c.incarnation.state <;> simp only [hst] at h
  · obtain ⟨o, ho, h⟩ := bind_ok_inv h; unfold output.segment_or_nothing at h
    cases o with | none => cases ok_inj h | some p => obtain rfl := output.Planned.Segment.inj (ok_inj h); exact plan_ack_flag_facts bR bM eR eM c p ho
  · obtain ⟨o, ho, h⟩ := bind_ok_inv h; unfold output.segment_or_nothing at h
    cases o with | none => cases ok_inj h | some p => obtain rfl := output.Planned.Segment.inj (ok_inj h); exact plan_ack_flag_facts bR bM eR eM c p ho
  · obtain ⟨o, ho, h⟩ := bind_ok_inv h; unfold output.segment_or_nothing at h
    cases o with | none => cases ok_inj h | some p =>
      obtain rfl := output.Planned.Segment.inj (ok_inj h)
      obtain ⟨h2, hs, ht0, hf0, synFlags, h4, hss1, hnx⟩ := plan_syn_flag_facts bR bM eR eM c arrive.SYN p syn_bit2_false syn_bit0_false
        syn_bit1_true ho
      exact ⟨h2, hs, (fun htw => by rw [hst] at htw; cases htw), (fun hss => ⟨ht0, hf0, hss1 hss⟩),
        (fun h0 _ => by rw [hf0] at h0; cases h0), (fun h0 _ _ => by rw [hf0] at h0; cases h0),
        (fun hsr _ => by rw [hst] at hsr; cases hsr), (fun _ => Or.inl hst),
        (fun hsr => by rw [hst] at hsr; cases hsr), (fun hs => by rw [hst]; exact synFlags hs), h4,
        (fun hsr => by rw [hst] at hsr; cases hsr), (fun h0 _ _ => by rw [hf0] at h0; cases h0), hnx, hpsh⟩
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
          (fun _ => ht0), (fun hs => by rw [hst]; exact synFlags hs), h4,
          (fun _ h0 => by rw [hf0] at h0; cases h0), (fun h0 _ _ => by rw [hf0] at h0; cases h0),
          (fun hss => by rw [hst] at hss; cases hss), hpsh⟩
    · rename_i hne_ni
      obtain ⟨⟨f, b⟩, hfb, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
      have hfb_eq : f = c.incarnation.send.fin ∧ (b = true → c.incarnation.send.fin = conn.Fin.Queued) := by
        cases h0 : c.incarnation.send.fin <;> simp_all
      split at h
      · rename_i hb_t
        have hq := hfb_eq.2 hb_t
        split at h
        · rename_i hlen0
          simp only [lift, bind_ok] at h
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
            (fun _ => fin_ack_bit4_true), (fun _ _ => hlen0),
            (fun _ _ hs => by rw [hq] at hs; cases hs), (fun hss => by rw [hst] at hss; cases hss), hpsh⟩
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
              hf.ack_unless_syn, (fun hsr h0 => hf.synRecv_fin_empty hsr h0),
              (fun h0 at0 hs0 => hf.fin_sent_fresh h0 at0 (by dsimp only; rw [hfb_eq.1]; exact hs0)),
            (fun hss => by rw [hst] at hss; cases hss), hpsh⟩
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
            hf.ack_unless_syn, (fun hsr h0 => hf.synRecv_fin_empty hsr h0),
            (fun h0 at0 hs0 => hf.fin_sent_fresh h0 at0 (by dsimp only; rw [hfb_eq.1]; exact hs0)),
            (fun hss => by rw [hst] at hss; cases hss), hpsh⟩
  · obtain ⟨h2, hs, hfq, hfs, hsu, synFlags, h4, hfr⟩ := plan_open_flag_facts bR bM eR eM c pl h
    exact ⟨h2, hs, (fun htw => by rw [hst] at htw; cases htw), (fun hss => by rw [hst] at hss; cases hss), hfq, hfs,
      (fun hsr _ => by rw [hst] at hsr; cases hsr), (fun h1 => Or.inr (hsu h1)),
      (fun hsr => by rw [hst] at hsr; cases hsr), (fun hs => by rw [hst]; exact synFlags hs), h4,
      (fun hsr => by rw [hst] at hsr; cases hsr), hfr, (fun hss => by rw [hst] at hss; cases hss), hpsh⟩
  · obtain ⟨h2, hs, hfq, hfs, hsu, synFlags, h4, hfr⟩ := plan_open_flag_facts bR bM eR eM c pl h
    exact ⟨h2, hs, (fun htw => by rw [hst] at htw; cases htw), (fun hss => by rw [hst] at hss; cases hss), hfq, hfs,
      (fun hsr _ => by rw [hst] at hsr; cases hsr), (fun h1 => Or.inr (hsu h1)),
      (fun hsr => by rw [hst] at hsr; cases hsr), (fun hs => by rw [hst]; exact synFlags hs), h4,
      (fun hsr => by rw [hst] at hsr; cases hsr), hfr, (fun hss => by rw [hst] at hss; cases hss), hpsh⟩
  · obtain ⟨h2, hs, hfq, hfs, hsu, synFlags, h4, hfr⟩ := plan_open_flag_facts bR bM eR eM c pl h
    exact ⟨h2, hs, (fun htw => by rw [hst] at htw; cases htw), (fun hss => by rw [hst] at hss; cases hss), hfq, hfs,
      (fun hsr _ => by rw [hst] at hsr; cases hsr), (fun h1 => Or.inr (hsu h1)),
      (fun hsr => by rw [hst] at hsr; cases hsr), (fun hs => by rw [hst]; exact synFlags hs), h4,
      (fun hsr => by rw [hst] at hsr; cases hsr), hfr, (fun hss => by rw [hst] at hss; cases hss), hpsh⟩
  · obtain ⟨h2, hs, hfq, hfs, hsu, synFlags, h4, hfr⟩ := plan_open_flag_facts bR bM eR eM c pl h
    exact ⟨h2, hs, (fun htw => by rw [hst] at htw; cases htw), (fun hss => by rw [hst] at hss; cases hss), hfq, hfs,
      (fun hsr _ => by rw [hst] at hsr; cases hsr), (fun h1 => Or.inr (hsu h1)),
      (fun hsr => by rw [hst] at hsr; cases hsr), (fun hs => by rw [hst]; exact synFlags hs), h4,
      (fun hsr => by rw [hst] at hsr; cases hsr), hfr, (fun hss => by rw [hst] at hss; cases hss), hpsh⟩
  · obtain ⟨h2, hs, hfq, hfs, hsu, synFlags, h4, hfr⟩ := plan_open_flag_facts bR bM eR eM c pl h
    exact ⟨h2, hs, (fun htw => by rw [hst] at htw; cases htw), (fun hss => by rw [hst] at hss; cases hss), hfq, hfs,
      (fun hsr _ => by rw [hst] at hsr; cases hsr), (fun h1 => Or.inr (hsu h1)),
      (fun hsr => by rw [hst] at hsr; cases hsr), (fun hs => by rw [hst]; exact synFlags hs), h4,
      (fun hsr => by rw [hst] at hsr; cases hsr), hfr, (fun hss => by rw [hst] at hss; cases hss), hpsh⟩
  · obtain ⟨h2, hs, hfq, hfs, hsu, synFlags, h4, hfr⟩ := plan_open_flag_facts bR bM eR eM c pl h
    exact ⟨h2, hs, (fun htw => by rw [hst] at htw; cases htw), (fun hss => by rw [hst] at hss; cases hss), hfq, hfs,
      (fun hsr _ => by rw [hst] at hsr; cases hsr), (fun h1 => Or.inr (hsu h1)),
      (fun hsr => by rw [hst] at hsr; cases hsr), (fun hs => by rw [hst]; exact synFlags hs), h4,
      (fun hsr => by rw [hst] at hsr; cases hsr), hfr, (fun hss => by rw [hst] at hss; cases hss), hpsh⟩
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

end PlanNoRst

#print axioms plan_ack_flag_facts

#print axioms plan_flag_facts

#print axioms plan_held_below

#print axioms plan_no_rst_bit

end TcpLayerTopTimersRowEmitResidual
