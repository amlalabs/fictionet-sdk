import TcpLayer.Lemmas.Segment.Fin
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Lemmas.Data.Ring
import TcpLayer.Lemmas.Close.Helpers
import TcpLayer.Lemmas.Frame.Events
import TcpLayer.Lemmas.Frame.Host.Due
import TcpLayer.Lemmas.Timers.Burst.Host
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Facts
import TcpLayer.Lemmas.Timers.Send.Endpoint
import TcpLayer.Lemmas.Timers.AuxRfc
import TcpLayer.Lemmas.Timers.Rto.Rfc
import TcpLayer.Lemmas.Timers.Reset
import TcpLayer.Lemmas.Timers.Tick.Reads
import TcpLayer.Lemmas.Timers.Tick.Frame.Log
import RfcFormTcpHeldReadings
import TcpLayer.Lemmas.ClockFrame
import TcpLayer.Lemmas.RetransAllowed
/-! # Phase 4 (`TcpLayerTopTimersRowEmit`): `Layer.emit` when `prepare` selects `.Row`

Discharges `timerRowEmit` (`TcpLayerTopAssemblyDischarges`: `Tcp.write_chosen` when
`Layer.prepare` returns `ok (some hd, s')` with `s'.prepared = .Row at_`), with zero edits
to `TcpLayerTopInv` or Rust:

1. **Planner origin, text span, clock alignment, and IP request readback (`PrepareRowOrigin`)**:
   * `plan_row_fin_span`: any segment selected by `plan_row` (`flags = 1#u8`) satisfies
     `FinOk` and `PlanTextSpan` on the resulting row once `SND.UNA ≤ SND.NXT` and `finAt`
     hold.
   * `prepare_row_origin_spec`: from `prepare s now = ok (some hd, s')`, `s'.prepared = .Row at_`,
     `TcpTopRel ... s l h`, and `TcpTopRel ... s' (l ++ es) h`, proves unconditionally:
     - `SlotSome mem s' at_ row` and `PreparedRowReady ... row s'.built hd.len`;
     - `FinOk row s'.built.plan` and `PlanTextSpan row s'.built.plan`;
     - `effNow s' now = s'.clock` and `row.now = s'.clock`;
     - `hd.requested` is produced by `send_of_with row.ends.network hd.len tos row.hop_limit`
       where `conn.Conn.tx_tos ... row ... = ok tos` and `tos.val / 4 = row.tos.val / 4`
       (using `ColdMaskSound` on the fast `COLD_TX = 0` path).

2. **Native totality of `write`, `sent`, and `Layer.emit` (`WriteSentEmitTotal`)**:
   * `write_total_of_ready`: `output.Conn.write` succeeds with `ok (true, out')` and
     `out'.length = hd.len.val`.
   * `resend_waits_total` and `sent_total_and_core`: `output.Conn.sent` succeeds with
     `ok row'` and satisfies `SentCorePreserved row row'` (preserving all untouched row
     parts, `COLD_DEFERRED`, `HasFourTuple`, and non-`Closed`/non-`Listen` state).
   * `emit_row_exec_spec`: `(tcpTakes mem).LayerInst.emit s' now out` succeeds with
     `ok (s'', out')` and `out'.length = hd.len.val`.

3. **Wire segment decoding and `tcpReading.down` (`WireDecodeAndDown`)**:
   * `emit_row_wire_spec`: decodes `out'` via `TcpLayerSegmentOut.write_facts` /
     `segment_written_rfc_with_flags` and proves `tcpReading.down (.unit hd.requested out'.val)`
     against `Down.conn pair.localSocket.address pair.remoteSocket.address (.segment ...)`.

4. **Explicit two-clock-domain split (`ClockDomains`)**:
   * **Ordinary retry clock domain (`ordinaryRtoStallSince` / `retrans.retry_since`)**:
     `emit_row_ordinary_retry_fresh`, `emit_row_ordinary_retry_deferred`, and
     `emit_row_ordinary_retry_armed` connect `output.Conn.sent` directly to
     `first_wire_retry_readback`, `first_deferred_retry_readback` (clearing
     `first_handoff = .Deferred` when `endSeq > send.max` while retaining `una_since` at the
     deferral origin time), and `armed_retry_readback_after_send`.
   * **Physical wire stall clock domain (`stalledSince` / `idle_sent`'s `outstanding_since`)**:
     `emit_row_physical_idle_sent` proves `alive.Conn.idle_sent` inside `output.Conn.sent`
     writes `row'.outstanding_since = s'.clock` on the first occupied wire send when
     `row.idle = .On`, matching physical `stalledSince = some s'.clock.val`.

5. **Call-layer emit burst, `Kept`, `HostReads`, `SlotStep`, `OnTime`, and `timer_row_emit`
   (`HostBurstAndAssembly`)**:
   * Models `es'` as `CallsEv.host (.conn nm ⟨some inc.pair, none, .entry (.sent tx more)⟩)`
     followed by optional silent post-send `TimerAuxEntry` events (`aux`, e.g. idle-restart
     `.congestion` and `.cwndReduced`).
   * Proves `Kept`, `ClockInv`, `HostQueueInv`, `HostReads`, `RowsInv`, `NotBeforeInv`,
     `DueInv`, `At`, and `OnTime` cleanly via `TcpLayerTopFrame.rowMatchesInc_frame` (zero
     full-record `RowMatchesInc` constructors), parameterized by `RowEmitInputs` around
     `SentEndpointObl` and the named clock-domain/frame obligations.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopTimersEmitRow (PreparedPlanRuns)
open TcpLayerTopFrame
open TcpLayerTopFrameHost TcpLayerTopFrameHostRows TcpLayerTopFrameHostDue
open TcpLayerStepClock (stepped effNow step_clock_eq effNow_val stepped_clock)
open TcpLayerTopTimersBurst (rowAtClock_result_same write_chosen_row_spec)
open TcpLayerTopTimersBurstHost (PreparedRowReady build_header_and_len write_ok_of_built prepare_some_spec)
open TcpLayerTopTimersBurstSent (SentCursor sent_cursor sent_retransmit_timer sent_starts_wire_retry
  sent_keeps_armed_retry)
open TcpLayerTopTimersSendEndpoint (SentEndpointObl endpointTraceUntimed_and_noPending_snoc_sent)
open TcpLayerTopTimersAuxRfc (TimerAuxEntry TimerAuxCond NotInRxOrLossReaction
  notInRxOrLossReaction_snoc_barrier endpointTraceUntimed_and_noPending_snoc_aux)
open TcpLayerTopTimersRtoRfc (first_wire_retry_readback first_deferred_retry_readback
  armed_retry_readback_after_send)
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersRowEmit

/-! ## Section 1: Planner origin, text span, clock alignment, and IP request readback -/

section PrepareRowOrigin

private theorem no_text_span {B E : Type} (c : conn.Conn B E) (pl : output.Plan)
    (h0 : pl.text = 0#u64) : TcpLayerSegmentFin.PlanTextSpan c pl := by
  intro hpos
  rw [h0] at hpos
  exact absurd hpos (Nat.lt_irrefl 0)

/-- Any segment produced by `plan_row` with `flags = 1#u8` satisfies `FinOk` and
`PlanTextSpan` on the resulting row `after`, given `SND.UNA ≤ SND.NXT` and `finAt` on `after`. -/
theorem plan_row_fin_span {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row after : conn.Conn B E) (key : Array U8 32#usize)
    (built built' : output.Built) (now : U64) (flags : U8)
    (hrun : plan_row bR bM eR eM row key built now = ok (flags, after, built'))
    (h1 : flags = 1#u8)
    (huna_nxt : after.incarnation.send.una.val ≤ after.incarnation.send.next.val)
    (hfinAt : ∀ at' : U64, after.incarnation.send.fin = conn.Fin.Sent at' →
      after.incarnation.send.una.val ≤ at'.val →
      after.incarnation.send.una.val + after.send_buffer.len.val ≤ at'.val) :
    TcpLayerSegmentFin.FinOk after built'.plan ∧
      TcpLayerSegmentFin.PlanTextSpan after built'.plan ∧
      ¬ (after.incarnation.state = .SynSent ∧
          ((built'.plan.flags &&& arrive.ACK) != 0#u8) = true ∧
          (((built'.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8) = true) := by
  have hne : flags ≠ 0#u8 := by rw [h1]; decide
  have hnot_pa : PLAN_AGAIN ≠ flags := by rw [h1]; unfold PLAN_AGAIN; decide
  have hnot_synack_of_ack : ∀ {cur : conn.Conn B E} {ack : output.Plan},
      output.Conn.plan_ack bR bM eR eM cur = ok (some ack) →
      ack.text = 0#u64 ∧ ack.flags = arrive.ACK := by
    intro cur ack hAck
    unfold output.Conn.plan_ack at hAck
    obtain ⟨_, _, hAck⟩ := bind_ok_inv hAck
    split at hAck
    · obtain rfl := Option.some.inj (ok_inj hAck); exact ⟨rfl, rfl⟩
    · cases ok_inj hAck
  have finishBuild (cur : conn.Conn B E) (clk : U64) (chosen : output.Plan)
      (hfin : TcpLayerSegmentFin.FinOk cur chosen)
      (hspan : TcpLayerSegmentFin.PlanTextSpan cur chosen)
      (hnsa : cur.incarnation.state = .SynSent →
        ¬ (((chosen.flags &&& arrive.ACK) != 0#u8) = true ∧
            (((chosen.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8) = true))
      (hbr : (do
        let output ← output.Conn.build bR bM eR eM { cur with now := clk } chosen
        match output with
        | none => ok (0#u8, { cur with now := clk }, built)
        | some out => ok (1#u8, { cur with now := clk }, out)) = ok (flags, after, built')) :
      TcpLayerSegmentFin.FinOk after built'.plan ∧
        TcpLayerSegmentFin.PlanTextSpan after built'.plan ∧
        ¬ (after.incarnation.state = .SynSent ∧
            ((built'.plan.flags &&& arrive.ACK) != 0#u8) = true ∧
            (((built'.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8) = true) := by
    obtain ⟨output, hb, hfin_out⟩ := bind_ok_inv hbr
    cases output with
    | none =>
      exact absurd (Prod.mk.inj (ok_inj hfin_out)).1.symm hne
    | some out =>
      obtain ⟨_, hp_ab⟩ := Prod.mk.inj (ok_inj hfin_out)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp_ab
      have hpl := TcpLayerSegmentOut.build_facts bR bM eR eM { cur with now := clk } chosen out hb
      rw [hpl]
      exact ⟨hfin, hspan, fun ⟨hss, ha, hs⟩ => hnsa hss ⟨ha, hs⟩⟩
  have finishSelected (selected cur : conn.Conn B E) (clk : U64) (pl : output.Plan)
      (hp : output.Conn.plan bR bM eR eM selected = ok (.Segment pl))
      (hst : cur.incarnation.state = selected.incarnation.state)
      (hsend : cur.incarnation.send = selected.incarnation.send)
      (hbuf : cur.send_buffer = selected.send_buffer)
      (hbr : (do
        let output ← output.Conn.build bR bM eR eM { cur with now := clk } pl
        match output with
        | none => ok (0#u8, { cur with now := clk }, built)
        | some out => ok (1#u8, { cur with now := clk }, out)) = ok (flags, after, built')) :
      TcpLayerSegmentFin.FinOk after built'.plan ∧
        TcpLayerSegmentFin.PlanTextSpan after built'.plan ∧
        ¬ (after.incarnation.state = .SynSent ∧
            ((built'.plan.flags &&& arrive.ACK) != 0#u8) = true ∧
            (((built'.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8) = true) := by
    obtain ⟨output, hb, hfin_out⟩ := bind_ok_inv hbr
    cases output with
    | none =>
      exact absurd (Prod.mk.inj (ok_inj hfin_out)).1.symm hne
    | some out =>
      obtain ⟨_, hp_ab⟩ := Prod.mk.inj (ok_inj hfin_out)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp_ab
      have hpl := TcpLayerSegmentOut.build_facts bR bM eR eM { cur with now := clk } pl out hb
      have huna_s : selected.incarnation.send.una.val ≤ selected.incarnation.send.next.val := by
        change ({ cur with now := clk } : conn.Conn B E).incarnation.send.una.val ≤
          ({ cur with now := clk } : conn.Conn B E).incarnation.send.next.val at huna_nxt
        simpa [hsend] using huna_nxt
      have hfin_s : ∀ at' : U64, selected.incarnation.send.fin = conn.Fin.Sent at' →
          selected.incarnation.send.una.val ≤ at'.val →
          selected.incarnation.send.una.val + selected.send_buffer.len.val ≤ at'.val := by
        intro at' hf hu
        have hf' : ({ cur with now := clk } : conn.Conn B E).incarnation.send.fin = conn.Fin.Sent at' := by
          simpa [hsend] using hf
        have hu' : ({ cur with now := clk } : conn.Conn B E).incarnation.send.una.val ≤ at'.val := by
          simpa [hsend] using hu
        simpa [hsend, hbuf] using hfinAt at' hf' hu'
      obtain ⟨hf0, hs0⟩ := TcpLayerSegmentFin.plan_fin_span bR bM eR eM selected pl huna_s hfin_s hp
      have hnsa : ¬ (({ cur with now := clk } : conn.Conn B E).incarnation.state = .SynSent ∧
          ((pl.flags &&& arrive.ACK) != 0#u8) = true ∧
          (((pl.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8) = true) := by
        rintro ⟨hss, ha, hs⟩
        have hss' : selected.incarnation.state = .SynSent := hst.symm.trans hss
        unfold output.Conn.plan at hp
        simp only [hss'] at hp
        obtain ⟨o_syn, hps, hson⟩ := bind_ok_inv hp
        unfold output.segment_or_nothing at hson
        cases o_syn with
        | none => cases ok_inj hson
        | some p0 =>
          obtain rfl := output.Planned.Segment.inj (ok_inj hson)
          unfold output.Conn.plan_syn at hps
          split at hps
          · obtain rfl := Option.some.inj (ok_inj hps)
            have : ((arrive.SYN &&& arrive.ACK) != 0#u8) = false := by
              unfold arrive.SYN arrive.ACK; decide
            exact absurd ha (by rw [this]; decide)
          · have ⟨_, hfl⟩ := hnot_synack_of_ack hps
            rw [hfl] at hs
            exact absurd hs (by unfold arrive.ACK arrive.SYN arrive.FIN; decide)
      rw [hpl]
      exact ⟨fun hb0 => by simpa [hsend, hbuf] using hf0 hb0,
        fun hp0 => by simpa [hsend, hbuf] using hs0 hp0, hnsa⟩
  unfold plan_row at hrun
  obtain ⟨_, _, hrun⟩ := bind_ok_inv hrun
  obtain ⟨selected, _, hrun⟩ := bind_ok_inv hrun
  obtain ⟨plan, planned, hrun⟩ := bind_ok_inv hrun
  cases plan with
  | Nothing =>
    exact absurd (Prod.mk.inj (ok_inj hrun)).1.symm hne
  | Held =>
    obtain ⟨_, _, finished⟩ := bind_ok_inv hrun
    exact absurd (Prod.mk.inj (ok_inj finished)).1.symm hne
  | Segment pl =>
    dsimp only at hrun
    by_cases hasText : pl.text > 0#u64
    case' neg =>
      rw [ite_eq_right hasText] at hrun
      let restarted := selected
      have unchanged : restarted = selected := rfl
      rw [← unchanged] at hrun
      have hrest_st : restarted.incarnation.state = selected.incarnation.state := rfl
      have hrest_send : restarted.incarnation.send = selected.incarnation.send := rfl
      have hrest_buf : restarted.send_buffer = selected.send_buffer := rfl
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
        have hrest_st : restarted.incarnation.state = selected.incarnation.state := rfl
        have hrest_send : restarted.incarnation.send = selected.incarnation.send := rfl
        have hrest_buf : restarted.send_buffer = selected.send_buffer := rfl
      case' pos =>
        rw [ite_eq_left idleDue] at hrun
        obtain ⟨⟨again, restarted⟩, restartRun, hrun⟩ := bind_ok_inv hrun
        simp only [uncurry_apply_pair] at hrun
        have hrest_eqs : restarted.incarnation.state = selected.incarnation.state ∧
            restarted.incarnation.send = selected.incarnation.send ∧
            restarted.send_buffer = selected.send_buffer := by
          unfold output.Conn.restart_after_idle at restartRun
          obtain ⟨_, _, restartRun⟩ := bind_ok_inv restartRun
          obtain ⟨_, _, restartRun⟩ := bind_ok_inv restartRun
          obtain ⟨⟨_, _⟩, _, restartRun⟩ := bind_ok_inv restartRun
          simp only [uncurry_apply_pair] at restartRun
          obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj restartRun)
          exact ⟨rfl, rfl, rfl⟩
        obtain ⟨hrest_st, hrest_send, hrest_buf⟩ := hrest_eqs
        by_cases retry : again = true
        case' neg =>
          rw [ite_eq_right retry] at hrun
        case' pos =>
          rw [ite_eq_left retry] at hrun
          exact absurd (Prod.mk.inj (ok_inj hrun)).1 hnot_pa
    all_goals
      split at hrun
      · simp only [lift, bind_ok] at hrun
        split at hrun
        · obtain ⟨⟨allow, checked⟩, checkedRun, hrun⟩ := bind_ok_inv hrun
          simp only [uncurry_apply_pair] at hrun
          obtain ⟨actualAllow, actual, actualRun, _, allowed⟩ :=
            TcpLayerRetransAllowed.retransmission_allowed_spec bR bM eR eM restarted pl.flags now
          obtain ⟨sameAllow, sameRow⟩ := Prod.mk.inj (ok_inj (actualRun.symm.trans checkedRun))
          subst actualAllow; subst sameRow
          cases allow with
          | true =>
            simp only [↓reduceIte] at hrun
            obtain ⟨clk, _, finished⟩ := bind_ok_inv hrun
            have hshape := (allowed rfl).1
            exact finishSelected selected actual clk pl planned
              ((congrArg (fun x => x.incarnation.state) hshape).trans hrest_st)
              ((congrArg (fun x => x.incarnation.send) hshape).trans hrest_send)
              ((congrArg conn.Conn.send_buffer hshape).trans hrest_buf) finished
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hrun
            obtain ⟨_, _, finished⟩ := bind_ok_inv hrun
            obtain ⟨timers, _, finished⟩ := bind_ok_inv finished
            obtain ⟨ack, hAck, finished⟩ := bind_ok_inv finished
            cases ack with
            | none =>
              exact absurd (Prod.mk.inj (ok_inj finished)).1.symm hne
            | some ack =>
              obtain ⟨clk, _, finished⟩ := bind_ok_inv finished
              let act_t : conn.Conn B E := { actual with incarnation := { actual.incarnation with timers := timers } }
              have hfin_ack := TcpLayerSegmentFin.plan_ack_fin bR bM eR eM act_t ack hAck
              obtain ⟨htxt0, hfl_ack⟩ := hnot_synack_of_ack hAck
              exact finishBuild act_t clk ack hfin_ack (no_text_span _ ack htxt0)
                (fun _ ⟨_, hs⟩ => by
                  rw [hfl_ack] at hs
                  exact absurd hs (by unfold arrive.ACK arrive.SYN arrive.FIN; decide)) finished
        · obtain ⟨clk, _, finished⟩ := bind_ok_inv hrun
          exact finishSelected selected restarted clk pl planned hrest_st hrest_send hrest_buf finished
      · obtain ⟨clk, _, finished⟩ := bind_ok_inv hrun
        exact finishSelected selected restarted clk pl planned hrest_st hrest_send hrest_buf finished

private theorem offer_reset_not_row {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerRowsSelf_RowsConnInst)
    (s s1 : Tcp M Bf Rn Rw Ow) (at_ : Usize) (now : U64) (len : Usize)
    (h : Tcp.offer_reset mem s at_ (TcpLayerStepClock.clockAt now) = ok (some len, s1)) (ridx : Usize) :
    s1.prepared ≠ Prepared.Row ridx := by
  have hp := (TcpLayerTopTimersProgress.offer_reset_facts mem hRows s s1 at_ now (some len) h).2.2.2.1 len rfl
  rw [hp]
  intro hc; cases hc

private theorem offer_row_origin {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerRowsSelf_RowsConnInst)
    (s s1 : Tcp M Bf Rn Rw Ow) (at0 at_ : Usize) (now : U64) (len : Usize)
    (h : Tcp.offer mem s at0 (TcpLayerStepClock.clockAt now) = ok (some len, s1))
    (hsel : s1.prepared = Prepared.Row at_) :
    at0 = at_ ∧ callTime now ≤ s1.clock.val ∧
      ∃ (r0 row : conn.Conn Bf Rn) (built0 : output.Built) (flags : U8),
        flags = 1#u8 ∧
        mem.fictionet_corelayerRowsSelf_RowsConnInst.row s1.rows at_ = ok (some row) ∧
        s1.clock.val ≤ row.now.val ∧
        PreparedPlanRuns mem r0 row s1.key built0 s1.built s1.clock flags := by
  have tailOrigin (base : Tcp M Bf Rn Rw Ow) (r_in : conn.Conn Bf Rn)
      (back : Option (conn.Conn Bf Rn) → Rw)
      (hmut : mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut base.rows at0 = ok (some r_in, back))
      (htail : (if r_in.owes then do
        let (r, b) ← match r_in.reset with
          | conn.Reset.None => ok (conn.Reset.None, true)
          | conn.Reset.Owed _ _ _ _ _ _ _ => ok (r_in.reset, false)
        if b then
          let (i, eff1) ← if TcpLayerStepClock.clockAt now > base.clock then ok (TcpLayerStepClock.clockAt now, TcpLayerStepClock.clockAt now) else ok (base.clock, base.clock)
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
          Tcp.offer_reset mem { base with rows := back (some { r_in with reset := r }) } at0 (TcpLayerStepClock.clockAt now)
      else ok (none, { base with rows := back (some r_in) })) = ok (some len, s1)) :
      at0 = at_ ∧ callTime now ≤ s1.clock.val ∧
        ∃ (r0 row : conn.Conn Bf Rn) (built0 : output.Built) (flags : U8),
          flags = 1#u8 ∧
          mem.fictionet_corelayerRowsSelf_RowsConnInst.row s1.rows at_ = ok (some row) ∧
          s1.clock.val ≤ row.now.val ∧
          PreparedPlanRuns mem r0 row s1.key built0 s1.built s1.clock flags := by
    split at htail
    · obtain ⟨⟨r, b⟩, _, htail⟩ := bind_ok_inv htail; simp only [uncurry_apply_pair] at htail
      cases b with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at htail
        exact absurd hsel (offer_reset_not_row hRows _ s1 at0 now len htail at_)
      | true =>
        simp only [↓reduceIte] at htail
        obtain ⟨⟨i_clk, eff1⟩, hclk, htail⟩ := bind_ok_inv htail; simp only [uncurry_apply_pair] at htail
        have hclk_eq : i_clk = eff1 ∧ callTime now ≤ i_clk.val := by
          split at hclk
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hclk)
            exact ⟨rfl, Nat.le_of_eq (TcpLayerStepClock.clockAt_val now).symm⟩
          · rename_i hng
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hclk)
            have : ¬ base.clock.val < (TcpLayerStepClock.clockAt now).val := hng; have := TcpLayerStepClock.clockAt_val now
            exact ⟨rfl, by omega⟩
        obtain ⟨⟨planned, c, b1⟩, hpr1, htail⟩ := bind_ok_inv htail; simp only [uncurry_apply_pair] at htail
        obtain ⟨⟨b2, c2, planned1⟩, hpr_step, htail⟩ := bind_ok_inv htail; simp only [uncurry_apply_pair] at htail
        have runs : PreparedPlanRuns mem { r_in with reset := r } c2 base.key base.built b2 eff1 planned1 := by
          split at hpr_step
          · rename_i again
            obtain ⟨⟨planned2, c3, b3⟩, hpr2, hpr_step⟩ := bind_ok_inv hpr_step
            simp only [uncurry_apply_pair] at hpr_step
            obtain ⟨rfl, hp_eq⟩ := Prod.mk.inj (ok_inj hpr_step)
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp_eq
            exact Or.inr ⟨c, b1, by rwa [← again], hpr2⟩
          · obtain ⟨rfl, hp_eq⟩ := Prod.mk.inj (ok_inj hpr_step)
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp_eq
            exact Or.inl hpr1
        obtain ⟨r0, built0, hpr⟩ := runs.last_run
        split at htail
        · cases (Prod.mk.inj (ok_inj htail)).1
        · rename_i hnot_ne1
          have hpl1 : planned1 = 1#u8 := bne_eq_false_iff_eq.mp (Bool.eq_false_iff.mpr hnot_ne1)
          obtain ⟨_, _, htail⟩ := bind_ok_inv htail
          obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj htail)
          have hat_eq : at0 = at_ := Prepared.Row.inj hsel
          subst at0
          obtain ⟨_, hread⟩ := hRows.2.1 base.rows at_ r_in back hmut c2
          have hrow_c : mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back (some c2)) at_ = ok (some c2) := by
            rw [hread at_]; simp
          have hres := TcpLayerTopTimersEmitRow.plan_row_result
            mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
            mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
            r0 c2 base.key built0 b2 eff1 planned1 hpr
          rcases hres.2 with h0 | ⟨_, hle_now⟩ | hpa
          · rw [hpl1] at h0; exact absurd h0 (by decide)
          · refine ⟨rfl, hclk_eq.2, { r_in with reset := r }, c2, base.built, planned1, hpl1,
              hrow_c, ?_, ?_⟩
            · rw [← hclk_eq.1] at hle_now; exact hle_now
            · change PreparedPlanRuns mem { r_in with reset := r } c2 base.key base.built b2 i_clk planned1
              rw [hclk_eq.1]; exact runs
          · rw [hpl1] at hpa; unfold PLAN_AGAIN at hpa; exact absurd hpa (by decide)
    · cases (Prod.mk.inj (ok_inj htail)).1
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
          | some row2 => simp only at h; exact tailOrigin self1 row2 back1 hmut1 h
      · exact tailOrigin s row back hmut h
    · exact tailOrigin s row back hmut h

private theorem choose_rows_cold_loop_origin {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerRowsSelf_RowsConnInst) :
    ∀ (fuel : Nat) (s s1 : Tcp M Bf Rn Rw Ow) (now : U64) (count at0 seen at_ len : Usize),
      count.val - seen.val ≤ fuel →
      Tcp.choose_rows_cold_loop mem s (TcpLayerStepClock.clockAt now) count at0 seen = ok (some (at_, len), s1) →
      s1.prepared = Prepared.Row at_ ∧ callTime now ≤ s1.clock.val ∧
        ∃ (r0 row : conn.Conn Bf Rn) (built0 : output.Built) (flags : U8),
          flags = 1#u8 ∧
          mem.fictionet_corelayerRowsSelf_RowsConnInst.row s1.rows at_ = ok (some row) ∧
          s1.clock.val ≤ row.now.val ∧
          PreparedPlanRuns mem r0 row s1.key built0 s1.built s1.clock flags
  | 0, s, s1, now, count, at0, seen, _, _, hfuel, h => by
    rw [Tcp.choose_rows_cold_loop] at h
    have hge : ¬ (seen < count) := fun hlt => by have : seen.val < count.val := hlt; omega
    simp only [hge, ↓reduceIte] at h
    cases (Prod.mk.inj (ok_inj h)).1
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
        split at h <;>
          exact choose_rows_cold_loop_origin hRows fuel self1 s1 now count _ seen1 at_ len (by omega) h
      | some l0 =>
        cases hp : self1.prepared with
        | Nothing => simp only [hp] at h; cases (Prod.mk.inj (ok_inj h)).1
        | Reset => simp only [hp] at h; cases (Prod.mk.inj (ok_inj h)).1
        | Row ridx =>
          simp only [hp] at h
          obtain ⟨hpair, rfl⟩ := Prod.mk.inj (ok_inj h)
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hpair)
          obtain ⟨_, hclk, horig⟩ := offer_row_origin hRows s self1 at0 ridx now l0 hof hp
          exact ⟨hp, hclk, horig⟩
    · simp only [hlt, ↓reduceIte] at h
      cases (Prod.mk.inj (ok_inj h)).1

private theorem choose_len_loop0_origin {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerRowsSelf_RowsConnInst) :
    ∀ (fuel : Nat) (s s1 : Tcp M Bf Rn Rw Ow) (now : U64) (count at0 seen at_ len : Usize),
      count.val - seen.val ≤ fuel →
      Tcp.choose_len_loop0 mem s (TcpLayerStepClock.clockAt now) count at0 seen = ok (some len, s1) →
      s1.prepared = Prepared.Row at_ →
      callTime now ≤ s1.clock.val ∧
        ∃ (r0 row : conn.Conn Bf Rn) (built0 : output.Built) (flags : U8),
          flags = 1#u8 ∧
          mem.fictionet_corelayerRowsSelf_RowsConnInst.row s1.rows at_ = ok (some row) ∧
          s1.clock.val ≤ row.now.val ∧
          PreparedPlanRuns mem r0 row s1.key built0 s1.built s1.clock flags
  | 0, s, s1, now, count, at0, seen, _, _, hfuel, h, _ => by
    rw [Tcp.choose_len_loop0] at h
    have hge : ¬ (seen < count) := fun hlt => by have : seen.val < count.val := hlt; omega
    simp only [hge, ↓reduceIte] at h
    cases (Prod.mk.inj (ok_inj h)).1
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
        split at h <;>
          exact choose_len_loop0_origin hRows fuel self1 s1 now count _ seen1 at_ len (by omega) h hsel
      | some l0 =>
        obtain ⟨hlo, rfl⟩ := Prod.mk.inj (ok_inj h)
        obtain rfl := Option.some.inj hlo
        obtain ⟨_, hclk, horig⟩ := offer_row_origin hRows s self1 at0 at_ now l0 hof hsel
        exact ⟨hclk, horig⟩
    · simp only [hlt, ↓reduceIte] at h
      cases (Prod.mk.inj (ok_inj h)).1

private theorem choose_len_loop1_origin {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerRowsSelf_RowsConnInst) :
    ∀ (fuel : Nat) (s s1 : Tcp M Bf Rn Rw Ow) (now : U64) (count at0 seen at_ len : Usize),
      count.val - seen.val ≤ fuel →
      Tcp.choose_len_loop1 mem s (TcpLayerStepClock.clockAt now) count at0 seen = ok (some len, s1) →
      s1.prepared = Prepared.Row at_ →
      callTime now ≤ s1.clock.val ∧
        ∃ (r0 row : conn.Conn Bf Rn) (built0 : output.Built) (flags : U8),
          flags = 1#u8 ∧
          mem.fictionet_corelayerRowsSelf_RowsConnInst.row s1.rows at_ = ok (some row) ∧
          s1.clock.val ≤ row.now.val ∧
          PreparedPlanRuns mem r0 row s1.key built0 s1.built s1.clock flags
  | 0, s, s1, now, count, at0, seen, _, _, hfuel, h, _ => by
    rw [Tcp.choose_len_loop1] at h
    have hge : ¬ (seen < count) := fun hlt => by have : seen.val < count.val := hlt; omega
    simp only [hge, ↓reduceIte] at h
    cases (Prod.mk.inj (ok_inj h)).1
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
        split at h <;>
          exact choose_len_loop1_origin hRows fuel self1 s1 now count _ seen1 at_ len (by omega) h hsel
      | some l0 =>
        obtain ⟨hlo, rfl⟩ := Prod.mk.inj (ok_inj h)
        obtain rfl := Option.some.inj hlo
        obtain ⟨_, hclk, horig⟩ := offer_row_origin hRows s self1 at0 at_ now l0 hof hsel
        exact ⟨hclk, horig⟩
    · simp only [hlt, ↓reduceIte] at h
      cases (Prod.mk.inj (ok_inj h)).1

private theorem u8_div4_mask252 (b : U8) : (b &&& 252#u8).val / 4 = b.val / 4 := by
  have hlt : b.val < 256 := by have := b.hBounds; simpa [UScalarTy.numBits] using this
  rw [UScalar.val_and]
  change (b.val &&& 252) / 4 = b.val / 4
  rw [show (4 : Nat) = 2 ^ 2 from rfl, ← Nat.shiftRight_eq_div_pow, ← Nat.shiftRight_eq_div_pow]
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_shiftRight, Nat.testBit_shiftRight, Nat.testBit_and]
  by_cases hk : k < 6
  · rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl <;>
      rw [show (252 : Nat).testBit _ = true by decide, Bool.and_true]
  · have hge : 256 ≤ 2 ^ (2 + k) := by
      have h8 : 2 ^ 8 ≤ 2 ^ (2 + k) := Nat.pow_le_pow_right (by decide) (by omega)
      simpa using h8
    have hfalse : b.val.testBit (2 + k) = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt hge)
    simp [hfalse]

private theorem u8_div4_mask252_or2 (b : U8) : (((b &&& 252#u8) ||| 2#u8)).val / 4 = b.val / 4 := by
  have hlt : b.val < 256 := by have := b.hBounds; simpa [UScalarTy.numBits] using this
  rw [UScalar.val_or, UScalar.val_and]
  change ((b.val &&& 252) ||| 2) / 4 = b.val / 4
  rw [show (4 : Nat) = 2 ^ 2 from rfl, ← Nat.shiftRight_eq_div_pow, ← Nat.shiftRight_eq_div_pow]
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_shiftRight, Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_and]
  by_cases hk : k < 6
  · rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl <;>
      rw [show (252 : Nat).testBit _ = true by decide, show (2 : Nat).testBit _ = false by decide,
        Bool.and_true, Bool.or_false]
  · have hge : 256 ≤ 2 ^ (2 + k) := by
      have h8 : 2 ^ 8 ≤ 2 ^ (2 + k) := Nat.pow_le_pow_right (by decide) (by omega)
      simpa using h8
    have hfalse : b.val.testBit (2 + k) = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt hge)
    have hfalse2 : (2 : Nat).testBit (2 + k) = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : 2 < 256) hge)
    simp [hfalse, hfalse2]

private theorem tx_tos_div4 {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (sq text : U64) (flags tos : U8)
    (h : conn.Conn.tx_tos bR bM eR eM row sq text flags = ok tos) :
    tos.val / 4 = row.settings.tos.val / 4 := by
  unfold conn.Conn.tx_tos at h
  cases hm : row.incarnation.agreed.ecn with
  | Off =>
    simp only [hm, bind_ok, Bool.false_eq_true, ↓reduceIte] at h
    obtain rfl := ok_inj h
    exact u8_div4_mask252 row.settings.tos
  | On =>
    simp only [hm, lift, bind_ok, ↓reduceIte] at h
    split at h
    · obtain rfl := ok_inj h
      exact u8_div4_mask252_or2 row.settings.tos
    · obtain rfl := ok_inj h
      exact u8_div4_mask252 row.settings.tos

/-- Full post-`prepare` readback when `s'.prepared = .Row at_`:
gives the selected row, `PreparedRowReady`, `FinOk`, `PlanTextSpan`, clock alignment
(`effNow s' now = s'.clock` and `row.now = s'.clock`), and the exact IP header fields
in `hd.requested`. -/
theorem prepare_row_origin_spec {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {l es : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit))
    (at_ : Usize)
    (rel : TcpTopRel mem laws config key s l h)
    (prep : (tcpTakes mem).LayerInst.prepare s now = ok (some hd, s'))
    (selected : s'.prepared = .Row at_)
    (rel' : TcpTopRel mem laws config key s' (l ++ es) h) :
    ∃ row : conn.Conn Bf Rn,
      SlotSome mem s' at_ row ∧
      PreparedRowReady mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row s'.built hd.len ∧
      TcpLayerSegmentFin.FinOk row s'.built.plan ∧
      TcpLayerSegmentFin.PlanTextSpan row s'.built.plan ∧
      ¬ (row.incarnation.state = .SynSent ∧
          ((s'.built.plan.flags &&& arrive.ACK) != 0#u8) = true ∧
          (((s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8) = true) ∧
      effNow s' now = s'.clock ∧
      row.now = s'.clock ∧
      ∃ tos : U8,
        conn.Conn.tx_tos mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst
          mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst
          row s'.built.plan.seq s'.built.plan.text s'.built.plan.flags = ok tos ∧
        send_of_with row.incarnation.ends.network hd.len tos row.settings.hop_limit =
          ok hd.requested ∧
        tos.val / 4 = row.settings.tos.val / 4 ∧
        ∃ (initialRow : conn.Conn Bf Rn) (initialBuilt : output.Built),
          PreparedPlanRuns mem initialRow row key initialBuilt s'.built s'.clock 1#u8 := by
  obtain ⟨_, hreset | ⟨at0, row, hp0, hslot, ready⟩⟩ := prepare_some_spec now hd rel prep
  · cases hreset.symm.trans selected
  have hat_eq : at0 = at_ := Prepared.Row.inj (hp0.symm.trans selected)
  subst at0
  have ⟨_, _, _, hslot_row⟩ := hslot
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
      obtain ⟨o1, ho1, hprep⟩ := bind_ok_inv hprep
      cases o1 with
      | none => cases (Prod.mk.inj (ok_inj hprep)).1
      | some row1 =>
        simp only [lift, bind_ok] at hprep
        obtain ⟨⟨b_out, reqTos, reqHop⟩, hbo, hprep⟩ := bind_ok_inv hprep
        simp only [uncurry_apply_pair] at hprep
        obtain ⟨_, hsend, hprep⟩ := bind_ok_inv hprep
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
        have horig : callTime now ≤ s'.clock.val ∧
            ∃ (r0 row_p : conn.Conn Bf Rn) (built0 : output.Built) (flags : U8),
              flags = 1#u8 ∧
              mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows at_ = ok (some row_p) ∧
              s'.clock.val ≤ row_p.now.val ∧
              PreparedPlanRuns mem r0 row_p s'.key built0 s'.built s'.clock flags := by
          unfold Tcp.choose_len at hcl
          rw [TcpLayerStepClock.clock_at_eq, bind_ok] at hcl
          split at hcl
          · obtain ⟨⟨eff, self1⟩, hsc, hcl⟩ := bind_ok_inv hcl; simp only [uncurry_apply_pair] at hcl
            have heff_ge : callTime now ≤ eff.val := by
              rw [TcpLayerStepClock.step_clock_clockAt] at hsc
              obtain ⟨rfl, _⟩ := Prod.mk.inj (ok_inj hsc)
              rw [effNow_val]; exact Nat.le_max_left _ _
            have heff_far : eff.val < seq.FAR.val := by
              rw [TcpLayerStepClock.step_clock_clockAt] at hsc
              obtain ⟨rfl, _⟩ := Prod.mk.inj (ok_inj hsc)
              exact TcpLayerStepClock.effNow_lt_far s now rel.clock_inv.clock_lt_far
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
                    obtain ⟨_, hs_r⟩ := Prod.mk.inj (ok_inj hcl)
                    rw [← hs_r] at selected; cases selected
                  · obtain ⟨_, hs_r⟩ := Prod.mk.inj (ok_inj hcl)
                    rw [← hs_r] at selected; cases selected
                | some p =>
                  obtain ⟨p_at, p_len⟩ := p
                  obtain ⟨hlo, hs_r⟩ := Prod.mk.inj (ok_inj hcl)
                  obtain rfl := Option.some.inj hlo
                  unfold Tcp.choose_rows_cold at hc3
                  obtain ⟨cnt, _, hc3⟩ := bind_ok_inv hc3
                  obtain ⟨at0, _, hc3⟩ := bind_ok_inv hc3
                  obtain ⟨hp3, hclk3, hor3⟩ := choose_rows_cold_loop_origin laws.rows cnt.val
                    self2 self3 eff cnt at0 0#usize p_at p_len (by simp) (by
                      have hmax : U64.max = 18446744073709551615 := U64.max_eq
                      have hf : seq.FAR.val = 18446744073709551615 := by unfold seq.FAR; rfl
                      rw [TcpLayerStepClock.clockAt_of_lt eff (by omega)]; exact hc3)
                  rw [TcpLayerStepClock.callTime_of_lt heff_far] at hclk3
                  have hs3_eq : self3 = s' := (by rw [← hs_r, ← hp3] : s' = self3).symm
                  subst self3
                  have hp1_eq : p_at = at_ := Prepared.Row.inj (hp3.symm.trans selected)
                  subst p_at
                  exact ⟨le_trans heff_ge hclk3, hor3⟩
              · obtain ⟨_, _, hcl⟩ := bind_ok_inv hcl
                obtain ⟨_, _, hcl⟩ := bind_ok_inv hcl
                split at hcl
                · obtain ⟨_, _, hcl⟩ := bind_ok_inv hcl
                  obtain ⟨_, hs_r⟩ := Prod.mk.inj (ok_inj hcl)
                  rw [← hs_r] at selected; cases selected
                · obtain ⟨_, hs_r⟩ := Prod.mk.inj (ok_inj hcl)
                  rw [← hs_r] at selected; cases selected
            · obtain ⟨cnt, _, hcl⟩ := bind_ok_inv hcl
              obtain ⟨at0, _, hcl⟩ := bind_ok_inv hcl
              exact choose_len_loop0_origin laws.rows cnt.val self2 s' now cnt at0 0#usize at_ len
                (by simp) hcl selected
          · obtain ⟨cnt, _, hcl⟩ := bind_ok_inv hcl
            obtain ⟨at0, _, hcl⟩ := bind_ok_inv hcl
            exact choose_len_loop1_origin laws.rows cnt.val s s' now cnt at0 0#usize at_ len
              (by simp) hcl selected
        obtain ⟨hnow_le, r0, row_p, built0, flags, hflags_ne, hrow_p, hclk_le_row, runs⟩ := horig
        have hrow_eq : row_p = row := Option.some.inj (ok_inj (hrow_p.symm.trans hslot_row))
        subst row_p
        obtain ⟨_, _, hRows', _, _⟩ := rel'.witness
        have hrow_le_clk := rel'.clock_inv.row_now_le at_ row hslot
        have hrow_now_eq : row.now = s'.clock := UScalar.eq_of_val_eq (by omega)
        have heff_eq : effNow s' now = s'.clock := by
          apply UScalar.eq_of_val_eq
          rw [effNow_val]; omega
        have hwf_slot := (hRows'.slot_wf at_ row hslot).connected ready.live
        have huna_nxt := hwf_slot.una_le_next
        have hfin_slot := hwf_slot.fin_sent
        have hfinAt : ∀ at' : U64, row.incarnation.send.fin = conn.Fin.Sent at' →
            row.incarnation.send.una.val ≤ at'.val →
            row.incarnation.send.una.val + row.send_buffer.len.val ≤ at'.val := by
          intro at' hf hu
          have heq := (hfin_slot at' hf).1 hu
          have hts : row.incarnation.send.una.val ≤ textStart row := by
            unfold textStart
            change row.send.una.val ≤ max row.send.una.val (row.send.iss.val + 1)
            exact Nat.le_max_left _ _
          omega
        obtain ⟨lastRow, lastBuilt, hpr⟩ := runs.last_run
        obtain ⟨hfinOk, hspan, hno_ss_synack⟩ := plan_row_fin_span
          mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
          mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
          lastRow row s'.key lastBuilt s'.built s'.clock flags hpr hflags_ne huna_nxt hfinAt
        have hcms := (hRows'.cold_mask_sound at_ row hslot).1
        have htos_hop : ∃ tos : U8,
            reqTos = tos ∧ reqHop = row.settings.hop_limit ∧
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
            exact ⟨i_tos, rfl, rfl, hitos⟩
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
            have hhop0 : row.settings.hop_limit = none := by
              cases hh : row.settings.hop_limit with
              | none => rfl
              | some _ =>
                exfalso
                have : coldTx row = true := by
                  unfold coldTx
                  have hb : row.hop_limit.isSome = true := by
                    change row.settings.hop_limit.isSome = true; simp [hh]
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
            refine ⟨0#u8, rfl, hhop0.symm, ?_⟩
            unfold conn.Conn.tx_tos
            simp only [hecn0, bind_ok, Bool.false_eq_true, ↓reduceIte, htos0]
            rfl
        obtain ⟨tos, hrt, hrh, htx_tos⟩ := htos_hop
        subst reqTos; subst reqHop
        refine ⟨row, hslot, ready, hfinOk, hspan, hno_ss_synack, heff_eq, hrow_now_eq,
          tos, htx_tos, hsend, tx_tos_div4 _ _ _ _ _ _ _ _ _ htx_tos, r0, built0, ?_⟩
        rw [← rel'.clock_inv.key_eq, ← hflags_ne]
        exact runs

end PrepareRowOrigin

/-! ## Section 2: Native totality of `write`, `sent`, and `Layer.emit` -/

section WriteSentEmitTotal

private theorem conn_agreed_stamps_id {B E : Type} (c : conn.Conn B E) (s : conn.Stamps)
    (hs : c.incarnation.agreed.stamps = s) :
    ({ c with incarnation := { c.incarnation with agreed := { c.incarnation.agreed with stamps := s } } } : conn.Conn B E) = c := by
  have hag : { c.incarnation.agreed with stamps := s } = c.incarnation.agreed := by
    cases h : c.incarnation.agreed; rw [h] at hs; simp only at hs; subst s; rfl
  rw [hag]

private theorem conn_agreed_ecn_id {B E : Type} (c : conn.Conn B E) (e : conn.Ecn)
    (he : e = c.incarnation.agreed.ecn) :
    ({ c with incarnation := { c.incarnation with agreed := { c.incarnation.agreed with ecn := e } } } : conn.Conn B E) = c := by
  have hag : { c.incarnation.agreed with ecn := e } = c.incarnation.agreed := by
    cases h : c.incarnation.agreed; rw [h] at he; simp only at he; subst e; rfl
  rw [hag]

private theorem conn_stamps_rec_id {B E : Type} (c : conn.Conn B E) (st : conn.Stamps) (r : congestion.Recovery)
    (hst : st = c.incarnation.agreed.stamps) (hr : r = c.incarnation.congestion.recovery) :
    ({ c with incarnation := { c.incarnation with
        agreed := { c.incarnation.agreed with stamps := st },
        congestion := { c.incarnation.congestion with recovery := r } } } : conn.Conn B E) = c := by
  have hag : { c.incarnation.agreed with stamps := st } = c.incarnation.agreed := by
    cases h : c.incarnation.agreed; rw [h] at hst; simp only at hst; subst st; rfl
  have hcg : { c.incarnation.congestion with recovery := r } = c.incarnation.congestion := by
    cases h : c.incarnation.congestion; rw [h] at hr; simp only at hr; subst r; rfl
  rw [hag, hcg]

private theorem conn_resend_id {B E : Type} (c : conn.Conn B E) (r : conn.Resend)
    (hr : r = c.incarnation.resend) :
    ({ c with incarnation := { c.incarnation with resend := r } } : conn.Conn B E) = c := by
  subst r
  rfl

private theorem conn_nagle_id {B E : Type} (c : conn.Conn B E) (n : conn.Nagle)
    (hn : c.settings.nagle = n) :
    ({ c with settings := { c.settings with nagle := n } } : conn.Conn B E) = c := by
  have hset : { c.settings with nagle := n } = c.settings := by
    cases h : c.settings; rw [h] at hn; simp only at hn; subst n; rfl
  rw [hset]

private theorem cast_u32_u64_lt (u : U32) : (UScalar.cast .U64 u).val < 4294967296 := by
  rw [UScalar.cast_val_eq]
  have hb : u.val < 4294967296 := by have := u.hBounds; simp [UScalarTy.numBits] at this; exact this
  exact lt_of_le_of_lt (Nat.mod_le _ _) hb

private theorem quads_bound (addr : U128) (q : U64)
    (hq : fictionet_proto_tcp.segment.quads addr = ok q) :
    q.val < 17179869184 := by
  unfold fictionet_proto_tcp.segment.quads at hq
  simp only [lift, bind_ok] at hq
  obtain ⟨s0, _, hq⟩ := bind_ok_inv hq
  obtain ⟨s3, _, hq⟩ := bind_ok_inv hq
  obtain ⟨i6, hi6, hq⟩ := bind_ok_inv hq
  obtain ⟨s7, _, hq⟩ := bind_ok_inv hq
  obtain ⟨i10, hi10, hq⟩ := bind_ok_inv hq
  have hv6 := add_ok _ _ _ hi6
  have hv10 := add_ok _ _ _ hi10
  have hvq := add_ok _ _ _ hq
  have h1 := cast_u32_u64_lt (UScalar.cast .U32 s0)
  have h2 := cast_u32_u64_lt (UScalar.cast .U32 s3)
  have h3 := cast_u32_u64_lt (UScalar.cast .U32 s7)
  have h4 := cast_u32_u64_lt (UScalar.cast .U32 addr)
  omega

private theorem pseudo_const_bound (net : fictionet_proto_tcp.segment.Network) (pc : U64)
    (h : fictionet_proto_tcp.segment.pseudo_const net = ok pc) :
    pc.val < 137438800000 := by
  have hproto : (UScalar.cast .U64 fictionet_proto_tcp.segment.PROTOCOL).val = 6 := by
    unfold fictionet_proto_tcp.segment.PROTOCOL; rw [UScalar.cast_val_eq]; decide
  unfold fictionet_proto_tcp.segment.pseudo_const at h
  cases net with
  | V4 src dst =>
    simp only [lift, bind_ok] at h
    obtain ⟨i2, hi2, h⟩ := bind_ok_inv h
    have hv2 := add_ok _ _ _ hi2
    have hvp := add_ok _ _ _ h
    have hs := cast_u32_u64_lt src
    have hd := cast_u32_u64_lt dst
    omega
  | V6 src dst =>
    simp only [lift, bind_ok] at h
    obtain ⟨q1, hq1, h⟩ := bind_ok_inv h
    obtain ⟨q2, hq2, h⟩ := bind_ok_inv h
    obtain ⟨i2, hi2, h⟩ := bind_ok_inv h
    have hvq1 := quads_bound src q1 hq1
    have hvq2 := quads_bound dst q2 hq2
    have hv2 := add_ok _ _ _ hi2
    have hvp := add_ok _ _ _ h
    omega

private theorem finish_write_total {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (lwB : PoolProofs.Lawful bR bM)
    (c : conn.Conn B E) (b : output.Built) (out s2 : Slice U8)
    (back : Slice U8 → Slice U8) (text : Usize) (sum : fictionet_codec.checksum.Internet)
    (hwf : RingWf lwB c.send_buffer)
    (hspan : TcpLayerSegmentFin.PlanTextSpan c b.plan)
    (hol : out.length = b.header.val + text.val)
    (htv : text.val = b.plan.text.val)
    (htot_le : b.header.val + text.val ≤ 65535)
    (hs2l : s2.length = b.header.val)
    (hhdr_ge : 20 ≤ b.header.val)
    (hback : ∀ s', (back s').val = out.val.setSlice! 0 s'.val)
    (hsum : CodecMeaning.Holds sum (TcpSegmentRfc.pseudoBytes c.ends.network (b.header.val + text.val) ++ s2.val)) :
    ∃ out', (do
      let (out1, sum1) ←
        if text > 0#usize then do
          let i5 ← seq.sub0 b.plan.seq c.incarnation.send.una
          let (s4, index_mut_back1) ←
            core.slice.index.Slice.index_mut
              (core.slice.index.SliceIndexRangeFromUsizeSlice U8) (back s2)
              { start := b.header }
          let (s5, s6) ← output.Conn.copy_text bR bM eR eM c sum (UScalar.cast .Usize i5) s4
          ok (index_mut_back1 s6, s5)
        else ok (back s2, sum)
      let (s4, index_mut_back1) ←
        core.slice.index.Slice.index_mut
          (core.slice.index.SliceIndexRangeToUsizeSlice U8) out1
          { «end» := b.header }
      let s5 ← fictionet_proto_tcp.segment.seal s4 sum1
      ok (true, index_mut_back1 s5)) = ok (true, out') ∧ out'.length = out.length := by
  have hs2vl : s2.val.length = b.header.val := hs2l
  have hovl : out.val.length = b.header.val + text.val := hol
  have hout1_base : (back s2).val = s2.val ++ out.val.drop b.header.val := by
    rw [hback]; unfold List.setSlice!
    simp only [List.take_zero, List.nil_append, Nat.zero_add]
    rw [show min s2.val.length (out.val.length - 0) = b.header.val by omega,
      List.take_of_length_le (by omega)]
  have husize_max : 65535 + 8 ≤ Usize.max := by
    rw [Usize.max_def]
    rcases System.Platform.numBits_eq with e | e <;> simp [Usize.numBits, e]
  have hmid : ∃ out1 sum1 s4_bytes,
      (if text > 0#usize then do
          let i5 ← seq.sub0 b.plan.seq c.incarnation.send.una
          let (s4, index_mut_back1) ←
            core.slice.index.Slice.index_mut
              (core.slice.index.SliceIndexRangeFromUsizeSlice U8) (back s2)
              { start := b.header }
          let (s5, s6) ← output.Conn.copy_text bR bM eR eM c sum (UScalar.cast .Usize i5) s4
          ok (index_mut_back1 s6, s5)
        else ok (back s2, sum)) = ok (out1, sum1) ∧
      out1.val = s2.val ++ s4_bytes ∧
      s4_bytes.length = text.val ∧
      sum1 = s4_bytes.foldl CodecMeaning.ibyte sum := by
    by_cases hgt : text > 0#usize
    · simp only [hgt, ↓reduceIte, lift, bind_ok]
      have htpos : 0 < b.plan.text.val := by have : 0 < text.val := hgt; omega
      obtain ⟨huna_le, hseq_end, _⟩ := hspan htpos
      obtain ⟨i5, hi5, hi5v⟩ := TcpLayerTopTimersPlan.sub0_exists b.plan.seq c.incarnation.send.una
      rw [hi5, bind_ok]
      obtain ⟨⟨s4, back1⟩, hs4, hs4v, _, hback1⟩ := ok_of_spec
        (core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut.step_spec { start := b.header }
          (back s2) (by
            show b.header.val ≤ (back s2).val.length
            rw [hout1_base, List.length_append]; omega))
      rw [Slice.index_mut_SliceIndexRangeFromUsizeSliceInst, hs4, bind_ok]
      simp only [uncurry_apply_pair]
      have hs4_len : s4.length = text.val := by
        show s4.val.length = text.val
        rw [hs4v, hout1_base, List.drop_left' hs2vl, List.length_drop, hovl]; omega
      have hoff_val : (UScalar.cast .Usize i5).val = b.plan.seq.val - c.incarnation.send.una.val := by
        rw [UScalar.cast_val_eq, hi5v]
        apply Nat.mod_eq_of_lt
        have hlt_b : b.plan.seq.val - c.incarnation.send.una.val ≤ c.send_buffer.len.val := by omega
        exact Nat.lt_of_le_of_lt hlt_b c.send_buffer.len.hBounds
      obtain ⟨sum1, s6, hct, hs6l, hsum1⟩ :=
        TcpLayerTopDataRing.copy_text_total eR eM lwB c sum (UScalar.cast .Usize i5) s4
          hwf (by rw [hoff_val, hs4_len, htv]; omega) (by rw [hs4_len]; omega)
      rw [hct, bind_ok]
      simp only [uncurry_apply_pair]
      have hs6vl : s6.val.length = text.val := hs6l.trans hs4_len
      have hfit1 : b.header.val + s6.val.length ≤ (s2.val ++ out.val.drop b.header.val).length := by
        rw [List.length_append, List.length_drop, hs2vl, hs6vl, hovl]; omega
      have hfit2 : (s2.val ++ out.val.drop b.header.val).length ≤ b.header.val + s6.val.length := by
        rw [List.length_append, List.length_drop, hs2vl, hs6vl, hovl]; omega
      have hout_s6 : (back1 s6).val = s2.val ++ s6.val := by
        rw [hback1, hout1_base, CodecMeaning.setSlice_eq _ _ _ hfit1,
          List.take_left' hs2vl, List.drop_eq_nil_of_le hfit2, List.append_nil]
      exact ⟨back1 s6, sum1, s6.val, rfl, hout_s6, hs6vl, hsum1⟩
    · simp only [hgt, ↓reduceIte]
      have ht0 : text.val = 0 := by have : ¬ 0 < text.val := hgt; omega
      have hdrop0 : out.val.drop b.header.val = [] := List.drop_eq_nil_of_le (by omega)
      exact ⟨back s2, sum, [], rfl, by rw [hout1_base, hdrop0], ht0.symm, rfl⟩
  obtain ⟨out1, sum1, s4_bytes, hmid_eq, hout1_val, hs4_len, hsum1⟩ := hmid
  rw [hmid_eq, bind_ok]; simp only [uncurry_apply_pair]
  obtain ⟨⟨s5, back2⟩, hs5, hs5v, _, hback2⟩ := ok_of_spec
    (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec { «end» := b.header }
      out1 (by show b.header.val ≤ out1.val.length; rw [hout1_val, List.length_append]; omega))
  rw [Slice.index_mut_SliceIndexRangeToUsizeSliceInst, hs5, bind_ok]
  simp only [uncurry_apply_pair]
  have hs5_eq : s5 = s2 := by
    apply Slice.ext
    rw [hs5v, hout1_val, List.slice]
    simp only [List.drop_zero, Nat.sub_zero]
    exact List.take_left' hs2vl
  rw [hs5_eq]
  have hh3 := CodecMeaning.holds_foldl s4_bytes _ _ hsum
  rw [← hsum1] at hh3
  obtain ⟨csum, hcsum_ok, _⟩ := ok_of_spec (CodecMeaning.value_holds _ _ hh3)
  have h16_fits : (16#usize : Usize).val + 2 ≤ s2.length := by
    change 16 + 2 ≤ s2.length; omega
  obtain ⟨sealed, hseal_ok, hseal_val⟩ := ok_of_spec
    (TcpSegmentRfc.put16_spec s2 16#usize csum h16_fits)
  have hseal_len : sealed.val.length = b.header.val := by
    rw [hseal_val, TcpSegmentRfc.wr_length _ _ _ (by simpa [Wire.beBytes] using h16_fits)]
    exact hs2vl
  have hseal_eq : fictionet_proto_tcp.segment.seal s2 sum1 = ok sealed := by
    unfold fictionet_proto_tcp.segment.seal
    rw [hcsum_ok, bind_ok]; exact hseal_ok
  rw [hseal_eq, bind_ok]
  refine ⟨back2 sealed, rfl, ?_⟩
  show (back2 sealed).val.length = out.val.length
  have hout_fin : (back2 sealed).val = sealed.val ++ s4_bytes := by
    rw [hback2, hout1_val]; unfold List.setSlice!
    simp only [List.take_zero, List.nil_append, Nat.zero_add, List.length_append]
    rw [show min sealed.val.length (s2.val.length + s4_bytes.length - 0) = b.header.val by omega,
      List.take_of_length_le (by omega), List.drop_left' hs2vl]
  rw [hout_fin, List.length_append, hseal_len, hs4_len]
  exact hol.symm

/-- `output.Conn.write` is unconditionally total on a prepared row whose buffer satisfies
`RingWf` and whose plan satisfies `PlanTextSpan`. -/
theorem write_total_of_ready {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (lwB : PoolProofs.Lawful bR bM)
    (c : conn.Conn B E) (b : output.Built) (len : Usize) (out : Slice U8)
    (ready : PreparedRowReady bR bM eR eM c b len)
    (hwf : RingWf lwB c.send_buffer)
    (hspan : TcpLayerSegmentFin.PlanTextSpan c b.plan)
    (hout : out.length = len.val) :
    ∃ out', output.Conn.write bR bM eR eM c b out = ok (true, out') ∧
      out'.length = len.val := by
  obtain ⟨_, htot_le, hmax_le, hhdr_fast, hhdr_full⟩ :=
    build_header_and_len bR bM eR eM c b.plan b ready.cold_tx_sound ready.tx_ok ready.built_ok
  set text : Usize := UScalar.cast .Usize b.plan.text
  have htot65 : b.header.val + text.val ≤ 65535 := le_trans htot_le hmax_le
  have husize_max : 65535 ≤ UScalar.max .Usize := by
    rw [UScalar.max_def]
    rcases System.Platform.numBits_eq with e | e <;> simp [UScalarTy.numBits, e]
  have htv : text.val = b.plan.text.val := by
    rw [UScalar.cast_val_eq]
    apply Nat.mod_eq_of_lt
    by_cases h0 : b.plan.text.val = 0
    · rw [h0]; positivity
    · have hp : 0 < b.plan.text.val := Nat.pos_of_ne_zero h0
      have h1 := (hspan hp).1
      have h2 := (hspan hp).2.1
      have h3 := c.send_buffer.len.hBounds
      omega
  obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec (UScalar.add_spec (x := b.header) (y := text) (by omega))
  have hol : out.length = b.header.val + text.val := hout.trans ready.len_eq
  have hlen_eq : (Slice.len out != i1) = false := by
    rw [bne_eq_false_iff_eq]
    apply UScalar.eq_of_val_eq
    simpa [Slice.len_val, hi1v] using hol
  unfold output.Conn.write
  simp only [lift, bind_ok]
  change ∃ out', (do
    let i1' ← b.header + text
    if Slice.len out != i1' then ok (false, out)
    else _) = ok (true, out') ∧ out'.length = len.val
  rw [hi1, bind_ok]
  simp only [hlen_eq, Bool.false_eq_true, ↓reduceIte]
  have hnf_ex : ∃ nf, output.Conn.needs_full_header bR bM eR eM c b.plan = ok nf := by
    unfold output.Conn.needs_full_header
    simp only [lift, bind_ok]; exact ⟨_, rfl⟩
  obtain ⟨nf, hnf⟩ := hnf_ex
  rw [hnf, bind_ok]
  cases nf with
  | true =>
    simp only [↓reduceIte]
    obtain ⟨outg, houtg, hhl⟩ := hhdr_full hnf
    obtain ⟨⟨s1, back⟩, hs1, _, hs1l, hback⟩ := ok_of_spec
      (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec { «end» := b.header } out
        (by show b.header.val ≤ out.length; omega))
    rw [Slice.index_mut_SliceIndexRangeToUsizeSliceInst, hs1, bind_ok]
    simp only [uncurry_apply_pair]
    obtain ⟨⟨osum, s2⟩, hbeg_raw, hsp⟩ := ok_of_spec
      (TcpSegmentRfc.begin_spec c.incarnation.ends.network outg
        (Array.to_slice (Std.Array.empty U8)) s1 text)
    have hbeg : output.Conn.begin_syn bR bM eR eM c b s1 text = ok (osum, s2) := by
      unfold output.Conn.begin_syn
      rw [houtg, bind_ok]; simp only [lift, bind_ok]; exact hbeg_raw
    rw [hbeg, bind_ok]; simp only [uncurry_apply_pair]
    have hsl_eq : Slice.len s1 = b.header := UScalar.eq_of_val_eq (by simpa [Slice.len_val] using hs1l)
    cases osum with
    | none =>
      exfalso
      have hemp : (Array.to_slice (Std.Array.empty U8)).length = 0 := by simp [Std.Array.empty]
      have hneg := hsp.2
      rw [hemp, hsl_eq] at hneg
      exact hneg hhl
    | some sum =>
      have hemp_v : ((Array.to_slice (Std.Array.empty U8)).val) = [] := by simp [Std.Array.empty]
      simp only [hemp_v] at hsp
      obtain ⟨hhl', hs2v, hhs⟩ := hsp
      have hs2l : s2.length = b.header.val := by
        show s2.val.length = b.header.val
        rw [hs2v, TcpLayerSegmentOut.hdrR_length _ _ _ (by
          simp only [TcpSegmentRfc.HlOut, Slice.len_val] at hhl'
          simp only [List.length_nil]; omega)]
        exact hs1l
      have hhdr20 : 20 ≤ b.header.val := by
        simp only [TcpSegmentRfc.HlOut, Slice.len_val, hsl_eq] at hhl'
        omega
      rw [hs1l] at hhs
      obtain ⟨out', hfin, hout'_len⟩ :=
        finish_write_total bR bM eR eM lwB c b out s2 back text sum hwf hspan hol htv htot65
          hs2l hhdr20 hback hhs
      exact ⟨out', hfin, hout'_len.trans hout⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, lift, bind_ok]
    have hhdr_v := hhdr_fast hnf
    have hack_ex : ∃ ack : U32,
        (if (b.plan.flags &&& arrive.ACK) != 0#u8 then do
          let ack1 ← seq.wire c.incarnation.recv.next
          ok (c, ack1)
        else ok (c, 0#u32)) = ok (c, ack) := by
      split
      · unfold seq.wire; simp only [lift, bind_ok]; exact ⟨_, rfl⟩
      · exact ⟨0#u32, rfl⟩
    obtain ⟨ack, hack_eq⟩ := hack_ex
    rw [hack_eq, bind_ok]; simp only [uncurry_apply_pair]
    have hwire_seq : ∃ sq : U32, seq.wire b.plan.seq = ok sq := by
      unfold seq.wire; simp only [lift, bind_ok]; exact ⟨_, rfl⟩
    obtain ⟨sq, hsq⟩ := hwire_seq
    obtain ⟨⟨s1, back⟩, hs1, _, hs1l, hback⟩ := ok_of_spec
      (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec { «end» := b.header } out
        (by show b.header.val ≤ out.length; omega))
    obtain ⟨pc, hpc, hbs⟩ := ready.tx_ok.1
    have hbs' : c.incarnation.tx_base_sum.val =
        pc.val + c.incarnation.ends.local_port.val + c.incarnation.ends.remote_port.val := hbs
    have hpc_b := pseudo_const_bound c.ends.network pc hpc
    have hport1 : c.incarnation.ends.local_port.val ≤ 65535 := by
      have := c.incarnation.ends.local_port.hBounds; simp [UScalarTy.numBits] at this; omega
    have hport2 : c.incarnation.ends.remote_port.val ≤ 65535 := by
      have := c.incarnation.ends.remote_port.hBounds; simp [UScalarTy.numBits] at this; omega
    cases hs_ag : c.incarnation.agreed.stamps with
    | Off =>
      simp only [hs_ag, bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
      have hhdr_ts : s1.length = if (none : Option (U32 × U32)).isSome then 32 else 20 := by
        rw [hs1l, hhdr_v, hs_ag]; rfl
      obtain ⟨sum, s2, hbeg, hs2l⟩ := TcpLayerSegmentOut.begin_established_total
        c.incarnation.tx_base_sum c.incarnation.tx_max_len c.incarnation.ends.local_port
        c.incarnation.ends.remote_port sq ack b.plan.flags b.window none s1 text
        (by omega) hmax_le hhdr_ts (by rw [hs1l]; exact htot_le)
      obtain ⟨_, _, hhs⟩ := TcpLayerSegmentOut.begin_established_spec
        c.ends.network c.tx_base_sum pc c.tx_max_len c.ends.local_port c.ends.remote_port
        sq ack b.plan.flags b.window none s1 text sum s2 hpc hbs ready.tx_ok.2 hbeg
      rw [hsq, bind_ok, Slice.index_mut_SliceIndexRangeToUsizeSliceInst, hs1, bind_ok]
      simp only [uncurry_apply_pair]
      rw [hbeg, bind_ok]; simp only [uncurry_apply_pair]
      rw [conn_agreed_stamps_id c .Off hs_ag]
      rw [hs1l] at hhs
      obtain ⟨out', hfin, hout'_len⟩ :=
        finish_write_total bR bM eR eM lwB c b out s2 back text sum hwf hspan hol htv htot65
          (hs2l.trans hs1l) (by have := hhdr_v; rw [hs_ag] at this; dsimp only at this; omega) hback hhs
      exact ⟨out', hfin, hout'_len.trans hout⟩
    | On =>
      simp only [hs_ag, bind_ok, uncurry_apply_pair, ↓reduceIte]
      rw [conn_agreed_stamps_id c .On hs_ag]
      obtain ⟨tv, htv_ok⟩ := TcpLayerTopHandshakeSynSentSpecs.tx_tsval_spec bR bM eR eM c
      have hhdr_ts : s1.length = if (some (tv, c.incarnation.ts_recent)).isSome then 32 else 20 := by
        rw [hs1l, hhdr_v, hs_ag]; rfl
      obtain ⟨sum, s2, hbeg, hs2l⟩ := TcpLayerSegmentOut.begin_established_total
        c.incarnation.tx_base_sum c.incarnation.tx_max_len c.incarnation.ends.local_port
        c.incarnation.ends.remote_port sq ack b.plan.flags b.window (some (tv, c.incarnation.ts_recent)) s1 text
        (by omega) hmax_le hhdr_ts (by rw [hs1l]; exact htot_le)
      obtain ⟨_, _, hhs⟩ := TcpLayerSegmentOut.begin_established_spec
        c.ends.network c.tx_base_sum pc c.tx_max_len c.ends.local_port c.ends.remote_port
        sq ack b.plan.flags b.window (some (tv, c.incarnation.ts_recent)) s1 text sum s2 hpc hbs ready.tx_ok.2 hbeg
      rw [htv_ok, bind_ok, bind_ok, hsq, bind_ok, Slice.index_mut_SliceIndexRangeToUsizeSliceInst, hs1, bind_ok]
      simp only [uncurry_apply_pair]
      rw [hbeg, bind_ok]
      simp only [uncurry_apply_pair]
      rw [hs1l] at hhs
      obtain ⟨out', hfin, hout'_len⟩ :=
        finish_write_total bR bM eR eM lwB c b out s2 back text sum hwf hspan hol htv htot65
          (hs2l.trans hs1l) (by have := hhdr_v; rw [hs_ag] at this; dsimp only at this; omega) hback hhs
      exact ⟨out', hfin, hout'_len.trans hout⟩

/-- `output.Conn.resend_waits` is unconditionally total on any row meeting `SackBoardInv` and
standard send/MSS bounds. -/
theorem resend_waits_total {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (lwE : PoolProofs.Lawful eR eM)
    (row : conn.Conn B E) (pl : output.Plan)
    (hsack : TcpLayerSackInv.SackBoardInv lwE row)
    (hmss : row.incarnation.congestion.mss.val ≤ 65535)
    (huna_le : row.incarnation.send.una.val ≤ row.incarnation.send.max.val)
    (hmax_lt : row.incarnation.send.max.val < seq.LIMIT.val)
    (hspan : row.incarnation.send.max.val - row.incarnation.send.una.val ≤ 1073741826) :
    ∃ w : Bool, output.Conn.resend_waits bR bM eR eM row pl = ok w := by
  have planTotal : ∃ plan, output.Conn.plan_resend bR bM eR eM row = ok plan := by
    unfold output.Conn.plan_resend
    cases kind : row.incarnation.resend <;>
      simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] <;>
      rw [conn_resend_id row _ kind.symm]
    · exact TcpLayerTopTimersPlan.plan_first_total bR bM eR eM lwE row hsack hmax_lt huna_le
    · exact TcpLayerTopTimersPlan.plan_first_total bR bM eR eM lwE row hsack hmax_lt huna_le
    · exact TcpLayerTopTimersPlan.plan_lost_total bR bM eR eM lwE row hsack hmss hmax_lt hspan
  have fallback (state : conn.State) (recovery : congestion.Recovery) (resend : conn.Resend)
      (stateEq : state = row.incarnation.state) (recoveryEq : recovery = row.incarnation.congestion.recovery)
      (resendEq : resend = row.incarnation.resend) (stamps : row.incarnation.agreed.stamps = .On) :
      ∃ ready : Bool, (do
        let planned ← output.Conn.plan_resend bR bM eR eM
          { row with
            incarnation.state := state
            incarnation.resend := resend
            incarnation.agreed.stamps := .On
            incarnation.congestion.recovery := recovery }
        match planned with
        | none => ok false
        | some repair => if repair.text > 0#u64 then ok true else ok false : Result Bool) = ok ready := by
    subst state
    subst resend
    have same := conn_stamps_rec_id row .On recovery stamps.symm recoveryEq
    obtain ⟨planned, run⟩ := planTotal
    rw [same, run, bind_ok]
    cases planned with
    | none => exact ⟨false, rfl⟩
    | some plan =>
      by_cases positive : plan.text > 0#u64
      · exact ⟨true, by simp [positive]⟩
      · exact ⟨false, by simp [positive]⟩
  unfold output.Conn.resend_waits
  split
  · exact ⟨false, rfl⟩
  · split
    · exact ⟨false, rfl⟩
    · split
      · cases state : row.incarnation.state <;>
          simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
        all_goals
          first
          | exact ⟨false, rfl⟩
          | (cases recovery : row.incarnation.congestion.recovery <;>
              simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte])
        all_goals
          first
          | (cases stamps : row.incarnation.agreed.stamps <;>
              simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
             · exact ⟨false, rfl⟩
             · exact fallback _ _ _ state.symm recovery.symm rfl stamps)
          | (cases resend : row.incarnation.resend <;>
              simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
             all_goals
               first
               | exact ⟨true, rfl⟩
               | (cases stamps : row.incarnation.agreed.stamps <;>
                   simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
                  · exact ⟨false, rfl⟩
                  · exact fallback _ _ _ state.symm recovery.symm resend.symm stamps))
      · exact ⟨false, rfl⟩

/-- The row parts that `output.Conn.sent` may touch. Every `Part` outside this list is
guaranteed unchanged (`SentCorePreserved.same_untouched`). -/
def emitChangedParts : List Part :=
  [.state, .reopenFromTw, .ecnState, .sendNext, .sendMax, .sendFin, .recvEdge, .recvUnack,
   .sendColdTs, .sendColdLoss, .lastAckSent, .ackOwed, .timersAck, .retransState,
   .timersRetransmit, .congestion, .probesUnanswered, .keepAliveFrom, .keepAliveOwed,
   .probeAnswered, .outstandingSince, .karn, .probeAt, .resend]

/-- All structural invariants preserved unconditionally by `output.Conn.sent` from `c` to `c1`. -/
structure SentCorePreserved {B E : Type} (c c1 : conn.Conn B E) : Prop where
  generation_eq : c1.generation = c.generation
  ends_eq : c1.incarnation.ends = c.incarnation.ends
  bound_eq : c1.bound = c.bound
  reset_eq : c1.reset = c.reset
  reports_eq : c1.reports = c.reports
  now_eq : c1.now = c.now
  settings_eq : c1.settings = c.settings
  send_buffer_eq : c1.send_buffer = c.send_buffer
  recv_buffer_eq : c1.recv_buffer = c.recv_buffer
  early_eq : c1.early = c.early
  sacked_eq : c1.sacked = c.sacked
  agreed_eq : c1.incarnation.agreed = c.incarnation.agreed
  opened_eq : c1.incarnation.opened = c.incarnation.opened
  isn_eq : c1.incarnation.isn = c.incarnation.isn
  rtt_eq : c1.incarnation.rtt = c.incarnation.rtt
  rtt_config_eq : c1.incarnation.rtt_config = c.incarnation.rtt_config
  tx_base_sum_eq : c1.incarnation.tx_base_sum = c.incarnation.tx_base_sum
  tx_max_len_eq : c1.incarnation.tx_max_len = c.incarnation.tx_max_len
  ts_recent_eq : c1.incarnation.ts_recent = c.incarnation.ts_recent
  has_rx_ack_window_eq : c1.incarnation.has_rx_ack_window = c.incarnation.has_rx_ack_window
  last_rx_ack_window_eq : c1.incarnation.last_rx_ack_window = c.incarnation.last_rx_ack_window
  last_heard_eq : c1.incarnation.last_heard = c.incarnation.last_heard
  soft_error_eq : c1.incarnation.soft_error = c.incarnation.soft_error
  challenge_eq : c1.incarnation.challenge = c.incarnation.challenge
  recv_cold_eq : c1.incarnation.recv_cold = c.incarnation.recv_cold
  tw_at_far_eq : c1.incarnation.tw_at_far = c.incarnation.tw_at_far
  time_wait_eq : c1.incarnation.timers.time_wait = c.incarnation.timers.time_wait
  idle_eq : c1.incarnation.idle = c.incarnation.idle
  ecn_enabled_eq : c1.incarnation.ecn.enabled = c.incarnation.ecn.enabled
  ecn_hold_eq : c1.incarnation.ecn.timer_hold = c.incarnation.ecn.timer_hold
  send_iss_eq : c1.incarnation.send.iss = c.incarnation.send.iss
  send_una_eq : c1.incarnation.send.una = c.incarnation.send.una
  send_window_eq : c1.incarnation.send.window = c.incarnation.send.window
  send_wl1_eq : c1.incarnation.send.wl1 = c.incarnation.send.wl1
  send_wl2_eq : c1.incarnation.send.wl2 = c.incarnation.send.wl2
  send_max_window_eq : c1.incarnation.send.max_window = c.incarnation.send.max_window
  recv_next_eq : c1.incarnation.recv.next = c.incarnation.recv.next
  recv_irs_eq : c1.incarnation.recv.irs = c.incarnation.recv.irs
  recv_fin_eq : c1.incarnation.recv.fin = c.incarnation.recv.fin
  recv_urgent_eq : c1.incarnation.recv.urgent = c.incarnation.recv.urgent
  send_cold_urgent_eq : c1.incarnation.send_cold.urgent = c.incarnation.send_cold.urgent
  send_cold_urgent_active_eq :
    c1.incarnation.send_cold.urgent_active = c.incarnation.send_cold.urgent_active
  send_cold_active_ts_offer_eq :
    c1.incarnation.send_cold.active_ts_offer = c.incarnation.send_cold.active_ts_offer
  deferred_bit_eq :
    (c1.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) =
      (c.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val)
  neg_advice_eq :
    c1.incarnation.retrans.negative_advice_owed = c.incarnation.retrans.negative_advice_owed
  state_step :
    c1.incarnation.state = c.incarnation.state ∨
      (c.incarnation.state = .SynReceived ∧ c1.incarnation.state = .FinWait1) ∨
      (c.incarnation.state = .Established ∧ c1.incarnation.state = .FinWait1) ∨
      (c.incarnation.state = .CloseWait ∧ c1.incarnation.state = .LastAck)
  send_cold_crossing_eq :
    c1.incarnation.send_cold.crossing = c.incarnation.send_cold.crossing
  repair_eq : c1.congestion.repair = c.congestion.repair
  cubic_eq : c1.cc.cubic = c.cc.cubic
  isn_chosen_at_eq : c1.incarnation.isn_chosen_at = c.incarnation.isn_chosen_at
  fresh_back : (c1.incarnation.state = .SynSent ∨ c1.incarnation.state = .SynReceived) →
    c1.reopen.from_tw = c.reopen.from_tw

theorem SentCorePreserved.refl {B E : Type} (c : conn.Conn B E) : SentCorePreserved c c :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Or.inl rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩

/-- `output.Conn.sent` keeps `DeferredTwLive`: a row in TIME-WAIT after the send was
in TIME-WAIT before it, and the send keeps the TIME-WAIT deadline and `tw_at_far`. -/
theorem SentCorePreserved.deferredTwLive {B E : Type} {c c1 : conn.Conn B E} {da : U64}
    (h : SentCorePreserved c c1) (hd : TcpLayerTopInv.DeferredTwLive da c) :
    TcpLayerTopInv.DeferredTwLive da c1 := by
  intro htw
  have htw' : c1.incarnation.state = .TimeWait := htw
  have hst : c1.incarnation.state = c.incarnation.state := by
    rcases h.state_step with e | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩
    · exact e
    all_goals (rw [e] at htw'; cases htw')
  exact TcpLayerTopInv.DeferredTwLive.frame hd hst h.time_wait_eq h.tw_at_far_eq htw

/-- `output.Conn.sent` keeps the fresh ISS selection of a row whose first SYN
is still to go: a send never lowers SND.MAX, leaves a handshake state only
forward, and keeps the ISS, its selection clock and the TIME-WAIT reopen mark. -/
theorem SentCorePreserved.freshIsnClock {B E : Type} {c c1 : conn.Conn B E}
    {key : Std.Array U8 32#usize} {clk clk' : U64}
    (h : SentCorePreserved c c1)
    (maxLe : c.incarnation.send.max.val ≤ c1.incarnation.send.max.val)
    (issLe : c.incarnation.send.iss.val ≤ c.incarnation.send.max.val)
    (prior : TcpLayerTopInv.FreshIsnClock key c clk) (le : clk.val ≤ clk'.val) :
    TcpLayerTopInv.FreshIsnClock key c1 clk' := by
  refine prior.of_step (fun f seated pending => ?_) h.ends_eq h.send_iss_eq h.isn_chosen_at_eq le
  obtain ⟨hs, hmax⟩ := pending
  have hst : c1.incarnation.state = c.incarnation.state := by
    rcases h.state_step with e | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩
    · exact e
    all_goals (rw [e] at hs; rcases hs with hs | hs <;> cases hs)
  refine ⟨(h.fresh_back hs).symm.trans f, h.isn_eq ▸ seated, hst ▸ hs, ?_⟩
  apply UScalar.eq_of_val_eq
  have := congrArg UScalar.val hmax
  rw [h.send_iss_eq] at this
  omega

local macro "sent_core_rfl" : tactic =>
  `(tactic| refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
     rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
     rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Or.inl rfl, rfl, rfl, rfl, rfl,
     fun _ => rfl⟩)

theorem SentCorePreserved.trans {B E : Type} {a b c : conn.Conn B E}
    (h1 : SentCorePreserved a b) (h2 : SentCorePreserved b c) : SentCorePreserved a c where
  generation_eq := h2.generation_eq.trans h1.generation_eq
  ends_eq := h2.ends_eq.trans h1.ends_eq
  bound_eq := h2.bound_eq.trans h1.bound_eq
  reset_eq := h2.reset_eq.trans h1.reset_eq
  reports_eq := h2.reports_eq.trans h1.reports_eq
  now_eq := h2.now_eq.trans h1.now_eq
  settings_eq := h2.settings_eq.trans h1.settings_eq
  send_buffer_eq := h2.send_buffer_eq.trans h1.send_buffer_eq
  recv_buffer_eq := h2.recv_buffer_eq.trans h1.recv_buffer_eq
  early_eq := h2.early_eq.trans h1.early_eq
  sacked_eq := h2.sacked_eq.trans h1.sacked_eq
  agreed_eq := h2.agreed_eq.trans h1.agreed_eq
  opened_eq := h2.opened_eq.trans h1.opened_eq
  isn_eq := h2.isn_eq.trans h1.isn_eq
  rtt_eq := h2.rtt_eq.trans h1.rtt_eq
  rtt_config_eq := h2.rtt_config_eq.trans h1.rtt_config_eq
  tx_base_sum_eq := h2.tx_base_sum_eq.trans h1.tx_base_sum_eq
  tx_max_len_eq := h2.tx_max_len_eq.trans h1.tx_max_len_eq
  ts_recent_eq := h2.ts_recent_eq.trans h1.ts_recent_eq
  has_rx_ack_window_eq := h2.has_rx_ack_window_eq.trans h1.has_rx_ack_window_eq
  last_rx_ack_window_eq := h2.last_rx_ack_window_eq.trans h1.last_rx_ack_window_eq
  last_heard_eq := h2.last_heard_eq.trans h1.last_heard_eq
  soft_error_eq := h2.soft_error_eq.trans h1.soft_error_eq
  challenge_eq := h2.challenge_eq.trans h1.challenge_eq
  recv_cold_eq := h2.recv_cold_eq.trans h1.recv_cold_eq
  tw_at_far_eq := h2.tw_at_far_eq.trans h1.tw_at_far_eq
  time_wait_eq := h2.time_wait_eq.trans h1.time_wait_eq
  idle_eq := h2.idle_eq.trans h1.idle_eq
  ecn_enabled_eq := h2.ecn_enabled_eq.trans h1.ecn_enabled_eq
  ecn_hold_eq := h2.ecn_hold_eq.trans h1.ecn_hold_eq
  send_iss_eq := h2.send_iss_eq.trans h1.send_iss_eq
  send_una_eq := h2.send_una_eq.trans h1.send_una_eq
  send_window_eq := h2.send_window_eq.trans h1.send_window_eq
  send_wl1_eq := h2.send_wl1_eq.trans h1.send_wl1_eq
  send_wl2_eq := h2.send_wl2_eq.trans h1.send_wl2_eq
  send_max_window_eq := h2.send_max_window_eq.trans h1.send_max_window_eq
  recv_next_eq := h2.recv_next_eq.trans h1.recv_next_eq
  recv_irs_eq := h2.recv_irs_eq.trans h1.recv_irs_eq
  recv_fin_eq := h2.recv_fin_eq.trans h1.recv_fin_eq
  recv_urgent_eq := h2.recv_urgent_eq.trans h1.recv_urgent_eq
  send_cold_urgent_eq := h2.send_cold_urgent_eq.trans h1.send_cold_urgent_eq
  send_cold_urgent_active_eq := h2.send_cold_urgent_active_eq.trans h1.send_cold_urgent_active_eq
  send_cold_active_ts_offer_eq :=
    h2.send_cold_active_ts_offer_eq.trans h1.send_cold_active_ts_offer_eq
  deferred_bit_eq := h2.deferred_bit_eq.trans h1.deferred_bit_eq
  neg_advice_eq := h2.neg_advice_eq.trans h1.neg_advice_eq
  send_cold_crossing_eq := h2.send_cold_crossing_eq.trans h1.send_cold_crossing_eq
  repair_eq := h2.repair_eq.trans h1.repair_eq
  cubic_eq := h2.cubic_eq.trans h1.cubic_eq
  isn_chosen_at_eq := h2.isn_chosen_at_eq.trans h1.isn_chosen_at_eq
  fresh_back := fun hs => by
    have hb : b.incarnation.state = .SynSent ∨ b.incarnation.state = .SynReceived := by
      rcases h2.state_step with e | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩
      · rw [← e]; exact hs
      all_goals (rw [e] at hs; rcases hs with hs | hs <;> cases hs)
    exact (h2.fresh_back hs).trans (h1.fresh_back hb)
  state_step := by
    rcases h1.state_step with e1 | ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩
    · rcases h2.state_step with e2 | ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩
      · exact Or.inl (e2.trans e1)
      · exact Or.inr (Or.inl ⟨e1.symm.trans h2a, h2b⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨e1.symm.trans h2a, h2b⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨e1.symm.trans h2a, h2b⟩))
    · rcases h2.state_step with e2 | ⟨h2a, _⟩ | ⟨h2a, _⟩ | ⟨h2a, _⟩
      · exact Or.inr (Or.inl ⟨h1a, e2.trans h1b⟩)
      · cases h1b.symm.trans h2a
      · cases h1b.symm.trans h2a
      · cases h1b.symm.trans h2a
    · rcases h2.state_step with e2 | ⟨h2a, _⟩ | ⟨h2a, _⟩ | ⟨h2a, _⟩
      · exact Or.inr (Or.inr (Or.inl ⟨h1a, e2.trans h1b⟩))
      · cases h1b.symm.trans h2a
      · cases h1b.symm.trans h2a
      · cases h1b.symm.trans h2a
    · rcases h2.state_step with e2 | ⟨h2a, _⟩ | ⟨h2a, _⟩ | ⟨h2a, _⟩
      · exact Or.inr (Or.inr (Or.inr ⟨h1a, e2.trans h1b⟩))
      · cases h1b.symm.trans h2a
      · cases h1b.symm.trans h2a
      · cases h1b.symm.trans h2a

theorem SentCorePreserved.hasFourTuple_iff {B E : Type} {c c1 : conn.Conn B E}
    (h : SentCorePreserved c c1) :
    HasFourTuple c1.state ↔ HasFourTuple c.state := by
  rcases h.state_step with e | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩
  · change HasFourTuple c1.incarnation.state ↔ HasFourTuple c.incarnation.state; rw [e]
  · change HasFourTuple c1.incarnation.state ↔ HasFourTuple c.incarnation.state; rw [e1, e2]; simp [HasFourTuple]
  · change HasFourTuple c1.incarnation.state ↔ HasFourTuple c.incarnation.state; rw [e1, e2]; simp [HasFourTuple]
  · change HasFourTuple c1.incarnation.state ↔ HasFourTuple c.incarnation.state; rw [e1, e2]; simp [HasFourTuple]

theorem SentCorePreserved.ne_closed_listen {B E : Type} {c c1 : conn.Conn B E}
    (h : SentCorePreserved c c1) (hft : HasFourTuple c.state) :
    c1.state ≠ .Closed ∧ c1.state ≠ .Listen := by
  have hft1 := h.hasFourTuple_iff.mpr hft
  constructor <;> (intro hc; rw [hc] at hft1; exact hft1)

/-- Every `Part` outside `emitChangedParts` is preserved across `SentCorePreserved`. -/
theorem SentCorePreserved.same_untouched {B E : Type} {c c1 : conn.Conn B E}
    (h : SentCorePreserved c c1) (p : Part) (hp : p ∉ emitChangedParts) :
    p.Same c c1 := by
  cases p with
  | state | reopenFromTw | ecnState | sendNext | sendMax | sendFin | recvEdge | recvUnack
  | sendColdTs | sendColdLoss | lastAckSent | ackOwed | timersAck | retransState
  | timersRetransmit | congestion | probesUnanswered | keepAliveFrom | keepAliveOwed
  | probeAnswered | outstandingSince | karn | probeAt | resend =>
    exact absurd (by decide) hp
  | ends => exact h.ends_eq
  | bound => exact h.bound_eq
  | now => simp only [Part.Same]; rw [h.now_eq]
  | opened => exact h.opened_eq
  | agreed => exact h.agreed_eq
  | offerTs =>
    simp only [Part.Same, TcpLayerUser.connSynTimestampOffer]
    have h1 : c1.send_cold.active_ts_offer = c.send_cold.active_ts_offer := h.send_cold_active_ts_offer_eq
    have h2 : c1.offer_timestamps = c.offer_timestamps := congrArg conn.Settings.offer_timestamps h.settings_eq
    rw [h1, h2]
  | ecnEnabled => exact h.ecn_enabled_eq
  | repair => exact h.repair_eq
  | cubic => exact h.cubic_eq
  | sendIss => exact h.send_iss_eq
  | sendUna => exact h.send_una_eq
  | sendWindow => exact h.send_window_eq
  | sendWl => exact ⟨h.send_wl1_eq, h.send_wl2_eq⟩
  | sendMaxWindow => exact h.send_max_window_eq
  | sendBuffer => exact h.send_buffer_eq
  | recvNext => exact h.recv_next_eq
  | recvIrs => exact h.recv_irs_eq
  | recvFin => exact h.recv_fin_eq
  | recvBuffer => exact h.recv_buffer_eq
  | recvEarly => exact h.early_eq
  | recvUrgent => exact h.recv_urgent_eq
  | recvColdUrgent =>
    exact ⟨congrArg conn.RecvCold.urgent_signaled h.recv_cold_eq,
      congrArg conn.RecvCold.consumed h.recv_cold_eq⟩
  | recvColdFin => exact congrArg conn.RecvCold.early_fin h.recv_cold_eq
  | recvColdTs => exact congrArg conn.RecvCold.ts_recent_at h.recv_cold_eq
  | recvColdLast => exact congrArg conn.RecvCold.early_last h.recv_cold_eq
  | sendColdUrgent => exact ⟨h.send_cold_urgent_eq, h.send_cold_urgent_active_eq⟩
  | rxAckWindow => exact ⟨h.has_rx_ack_window_eq, h.last_rx_ack_window_eq⟩
  | tsRecent => exact h.ts_recent_eq
  | nagle => exact congrArg conn.Settings.nagle h.settings_eq
  | ccAlgorithm => exact congrArg conn.Settings.algorithm h.settings_eq
  | retransLimits => exact congrArg conn.Settings.r2_ms h.settings_eq
  | userTimeoutMs => exact congrArg conn.Settings.user_timeout_ms h.settings_eq
  | keepAliveMs => exact congrArg conn.Settings.keep_alive_ms h.settings_eq
  | reportsEnabled => exact congrArg conn.Settings.reports h.settings_eq
  | tos => exact congrArg conn.Settings.tos h.settings_eq
  | hopLimit => exact congrArg conn.Settings.hop_limit h.settings_eq
  | crossing => exact h.send_cold_crossing_eq
  | idle => exact h.idle_eq
  | lastHeard => exact h.last_heard_eq
  | rtt => exact h.rtt_eq
  | settingsRead =>
    exact ⟨congrArg conn.Settings.offer_timestamps h.settings_eq,
      congrArg conn.Settings.challenge_limit h.settings_eq,
      congrArg conn.Settings.challenge_interval_ms h.settings_eq⟩

private theorem sent_cold_core {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (r : conn.Conn B E) (pl : output.Plan) (pm ex now : U64)
    (hsound : ColdMaskSound r) :
    ∃ r' : conn.Conn B E,
      output.Conn.sent_cold bR bM eR eM r pl pm ex now = ok r' ∧
      SentCorePreserved r r' ∧
      r'.incarnation.congestion = r.incarnation.congestion := by
  obtain ⟨r', hr', hdef, _, _, _, _, _, _, hcong, _⟩ :=
    TcpLayerTopTimersEmitSent.sent_cold_spec bR bM eR eM r pl pm ex now hsound
  refine ⟨r', hr', ?_, hcong⟩
  have htail : ∀ sc : conn.SendCold, ∀ out : conn.Conn B E,
      sc.urgent = r.incarnation.send_cold.urgent →
      sc.urgent_active = r.incarnation.send_cold.urgent_active →
      sc.active_ts_offer = r.incarnation.send_cold.active_ts_offer →
      sc.crossing = r.incarnation.send_cold.crossing →
      TcpLayerTopTimersEmitSent.sentColdTail bR bM eR eM
        { r with incarnation := { r.incarnation with send_cold := sc } } pl pm ex now = ok out →
      (out.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = (r.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) →
      SentCorePreserved r out := by
    intro sc out hurg hurga hato hcro ht _
    unfold TcpLayerTopTimersEmitSent.sentColdTail at ht
    obtain ⟨s1, hs1, ht⟩ := bind_ok_inv ht
    have hs1_p : SentCorePreserved r s1 := by
      let r_sc : conn.Conn B E := { r with incarnation := { r.incarnation with send_cold := sc } }
      have hbase : SentCorePreserved r r_sc :=
        { SentCorePreserved.refl r with
          send_cold_urgent_eq := hurg,
          send_cold_urgent_active_eq := hurga,
          send_cold_active_ts_offer_eq := hato,
          send_cold_crossing_eq := hcro }
      split at hs1
      · rw [TcpLayerTopTimersEmitSent.sent_zwp_spec] at hs1
        obtain rfl := ok_inj hs1
        split
        · exact hbase
        · dsimp only
          split <;> exact hbase.trans (by sent_core_rfl)
      · obtain rfl := ok_inj hs1; exact hbase
    obtain ⟨⟨e_ecn, _⟩, he_ecn, ht⟩ := bind_ok_inv ht; simp only [uncurry_apply_pair, lift, bind_ok] at ht
    have he_eq : e_ecn = s1.incarnation.agreed.ecn := by
      cases hh : s1.incarnation.agreed.ecn <;> rw [hh] at he_ecn <;> exact (Prod.mk.inj (ok_inj he_ecn)).1.symm
    obtain ⟨s2, hs2, ht⟩ := bind_ok_inv ht
    have hs2_p : SentCorePreserved r s2 := by
      have hid := conn_agreed_ecn_id s1 e_ecn he_eq
      split at hs2
      · let s1_cwr : conn.Conn B E :=
          { s1 with incarnation := { s1.incarnation with
              agreed := { s1.incarnation.agreed with ecn := e_ecn },
              ecn := { s1.incarnation.ecn with cwr_owed := false } } }
        obtain ⟨mask, hmask, hcm_def⟩ := TcpLayerTopTimersTickRow.refresh_cold_mask_spec bR bM eR eM s1_cwr
        rw [hmask] at hs2; obtain rfl := ok_inj hs2
        have hp_cwr : SentCorePreserved s1 s1_cwr := by
          have heq_cwr : s1_cwr = { s1 with incarnation := { s1.incarnation with ecn := { s1.incarnation.ecn with cwr_owed := false } } } := by
            dsimp only [s1_cwr]
            have hag : { s1.incarnation.agreed with ecn := e_ecn } = s1.incarnation.agreed := by
              cases hh : s1.incarnation.agreed; rw [hh] at he_eq; simp only at he_eq; subst e_ecn; rfl
            rw [hag]
          rw [heq_cwr]; sent_core_rfl
        exact (hs1_p.trans hp_cwr).trans { SentCorePreserved.refl s1_cwr with deferred_bit_eq := hcm_def }
      · obtain rfl := ok_inj hs2; rw [hid]; exact hs1_p
    obtain ⟨⟨r_rec, _⟩, hr_rec, ht⟩ := bind_ok_inv ht; simp only [uncurry_apply_pair, lift, bind_ok] at ht
    have hr_eq : r_rec = s2.incarnation.congestion.recovery := by
      cases hh : s2.incarnation.congestion.recovery <;> rw [hh] at hr_rec <;> exact (Prod.mk.inj (ok_inj hr_rec)).1.symm
    obtain ⟨sc0, hsc0, ht⟩ := bind_ok_inv ht
    have hsc0_u : sc0.urgent = s2.incarnation.send_cold.urgent ∧
        sc0.urgent_active = s2.incarnation.send_cold.urgent_active ∧
        sc0.active_ts_offer = s2.incarnation.send_cold.active_ts_offer ∧
        sc0.crossing = s2.incarnation.send_cold.crossing := by
      split at hsc0
      · obtain ⟨_, _, hsc0⟩ := bind_ok_inv hsc0; obtain ⟨_, _, hsc0⟩ := bind_ok_inv hsc0
        obtain rfl := ok_inj hsc0; exact ⟨rfl, rfl, rfl, rfl⟩
      · obtain rfl := ok_inj hsc0; exact ⟨rfl, rfl, rfl, rfl⟩
    obtain ⟨_, _, ht⟩ := bind_ok_inv ht
    obtain ⟨sc1, hsc1, ht⟩ := bind_ok_inv ht
    have hsc1_u : sc1.urgent = sc0.urgent ∧ sc1.urgent_active = sc0.urgent_active ∧
        sc1.active_ts_offer = sc0.active_ts_offer ∧ sc1.crossing = sc0.crossing := by
      split at hsc1
      · obtain ⟨_, rfl⟩ := TcpLayerTopTimersEmitSent.round_sent_ok hsc1; exact ⟨rfl, rfl, rfl, rfl⟩
      · obtain rfl := ok_inj hsc1; exact ⟨rfl, rfl, rfl, rfl⟩
    obtain ⟨_, _, ht⟩ := bind_ok_inv ht
    obtain ⟨i4, _, ht⟩ := bind_ok_inv ht
    obtain ⟨⟨st_s, _⟩, hst_s, ht⟩ := bind_ok_inv ht; simp only [uncurry_apply_pair] at ht
    have hst_eq : st_s = s2.incarnation.agreed.stamps := by
      cases hh : s2.incarnation.agreed.stamps <;> rw [hh] at hst_s <;> exact (Prod.mk.inj (ok_inj hst_s)).1.symm
    have hid_s2 := conn_stamps_rec_id s2 st_s r_rec hst_eq hr_eq
    have finish (sc_f : conn.SendCold)
        (hu1 : sc_f.urgent = sc1.urgent)
        (hu2 : sc_f.urgent_active = sc1.urgent_active)
        (hu3 : sc_f.active_ts_offer = sc1.active_ts_offer)
        (hu4 : sc_f.crossing = sc1.crossing) :
        SentCorePreserved r
          { s2 with incarnation := { s2.incarnation with
              agreed := { s2.incarnation.agreed with stamps := st_s },
              congestion := { s2.incarnation.congestion with recovery := r_rec },
              send_cold := sc_f } } := by
      let s2_sr : conn.Conn B E :=
        { s2 with incarnation := { s2.incarnation with
            agreed := { s2.incarnation.agreed with stamps := st_s },
            congestion := { s2.incarnation.congestion with recovery := r_rec } } }
      change SentCorePreserved r { s2_sr with incarnation := { s2_sr.incarnation with send_cold := sc_f } }
      rw [show s2_sr = s2 from hid_s2]
      exact hs2_p.trans { SentCorePreserved.refl s2 with
        send_cold_urgent_eq := hu1.trans (hsc1_u.1.trans hsc0_u.1),
        send_cold_urgent_active_eq := hu2.trans (hsc1_u.2.1.trans hsc0_u.2.1),
        send_cold_active_ts_offer_eq := hu3.trans (hsc1_u.2.2.1.trans hsc0_u.2.2.1),
        send_cold_crossing_eq := hu4.trans (hsc1_u.2.2.2.trans hsc0_u.2.2.2) }
    split at ht
    · split at ht
      · obtain rfl := ok_inj ht; exact finish _ rfl rfl rfl rfl
      · obtain rfl := ok_inj ht; exact finish _ rfl rfl rfl rfl
    · obtain rfl := ok_inj ht; exact finish _ rfl rfl rfl rfl
  have hrun := hr'
  rw [TcpLayerTopTimersEmitSent.sent_cold_eq] at hrun
  dsimp only at hrun
  let sc_lim := TcpLayerTopTimersEmitSent.scLimited r pl pm
  let sc_cnt : conn.SendCold := { sc_lim with iw_sent := (TcpLayerTopTimersEmitSent.scIW r pl pm ex).iw_sent }
  split at hrun
  · split at hrun
    · obtain rfl := ok_inj hrun
      sent_core_rfl
    · exact htail sc_cnt r' rfl rfl rfl rfl hrun hdef
  · exact htail sc_lim r' rfl rfl rfl rfl hrun hdef

private theorem exists_bind_step {α B E : Type} {c : conn.Conn B E}
    {m m' : Result α} {v : α} {k : α → Result (conn.Conn B E)}
    (hv : m' = ok v) (heq : m = m')
    (hrest : ∃ c1, k v = ok c1 ∧ SentCorePreserved c c1) :
    ∃ c1, Bind.bind m k = ok c1 ∧ SentCorePreserved c c1 := by
  rw [heq, hv]
  change ∃ c1, Aeneas.Std.bind (ok v) k = ok c1 ∧ SentCorePreserved c c1
  rw [bind_ok]; exact hrest

private theorem exists_bind_bind_step {α β B E : Type} {c : conn.Conn B E}
    {m m' : Result α} {v : α} {k1 : α → Result β} {k2 : β → Result (conn.Conn B E)}
    (hv : m' = ok v) (heq : m = m')
    (hrest : ∃ c1, Bind.bind (k1 v) k2 = ok c1 ∧ SentCorePreserved c c1) :
    ∃ c1, Bind.bind (Bind.bind m k1) k2 = ok c1 ∧ SentCorePreserved c c1 := by
  rw [heq, hv]
  change ∃ c1, Bind.bind (Aeneas.Std.bind (ok v) k1) k2 = ok c1 ∧ SentCorePreserved c c1
  rw [bind_ok]; exact hrest

private theorem exists_bind3_step {α β γ B E : Type} {c : conn.Conn B E}
    {m m' : Result α} {v : α} {k1 : α → Result β} {k2 : β → Result γ}
    {k3 : γ → Result (conn.Conn B E)}
    (hv : m' = ok v) (heq : m = m')
    (hrest : ∃ c1, Bind.bind (Bind.bind (k1 v) k2) k3 = ok c1 ∧ SentCorePreserved c c1) :
    ∃ c1, Bind.bind (Bind.bind (Bind.bind m k1) k2) k3 = ok c1 ∧ SentCorePreserved c c1 := by
  rw [heq, hv]
  change ∃ c1, Bind.bind (Bind.bind (Aeneas.Std.bind (ok v) k1) k2) k3 = ok c1 ∧ SentCorePreserved c c1
  rw [bind_ok]; exact hrest

private theorem exists_bind_ok_step {α B E : Type} {c : conn.Conn B E}
    {m : Result α} {v : α} {k : α → Result (conn.Conn B E)}
    (heq : m = ok v)
    (hrest : ∃ c1, k v = ok c1 ∧ SentCorePreserved c c1) :
    ∃ c1, Bind.bind m k = ok c1 ∧ SentCorePreserved c c1 :=
  exists_bind_step rfl heq hrest

private theorem exists_bind_bind_ok_step {α β B E : Type} {c : conn.Conn B E}
    {m : Result α} {v : α} {k1 : α → Result β} {k2 : β → Result (conn.Conn B E)}
    (heq : m = ok v)
    (hrest : ∃ c1, Bind.bind (k1 v) k2 = ok c1 ∧ SentCorePreserved c c1) :
    ∃ c1, Bind.bind (Bind.bind m k1) k2 = ok c1 ∧ SentCorePreserved c c1 :=
  exists_bind_bind_step rfl heq hrest

private theorem sent_finish_after_cold {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c self6 : conn.Conn B E) (now : U64) (idle tc1 : Bool)
    (hp6 : SentCorePreserved c self6) :
    ∃ c1 : conn.Conn B E,
      (do
        let unsent ← conn.Conn.unsent bR bM eR eM self6
        let (i27, tc2) ←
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
          if tc2 then do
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
        if ((((((¬ self9.incarnation.ack_owed) && (¬ more_text)) && b8) && b9) && (¬ b10)) && b11) &&
            (self9.incarnation.send.next != self9.incarnation.send.iss) then
          ok { self9 with
            incarnation := { self9.incarnation with
              resend := r9,
              keep_alive_owed := ka1,
              send := { self9.incarnation.send with fin := f } },
            owes := false,
            reset := r10 }
        else
          ok { self9 with
            incarnation := { self9.incarnation with
              resend := r9,
              keep_alive_owed := ka1,
              send := { self9.incarnation.send with fin := f } },
            reset := r10 }) = ok c1 ∧
      SentCorePreserved c c1 := by
  obtain ⟨u, hu, _⟩ := TcpLayerTopTimersPlan.unsent_total bR bM eR eM self6
  rw [hu, bind_ok]
  have hpers : ∃ (pers1 : U64) (tc2 : Bool),
      (if (u = 0#u64) || (self6.incarnation.send.max != self6.incarnation.send.una) then
        if self6.incarnation.timers.persist != seq.FAR then ok (seq.FAR, true)
        else ok (self6.incarnation.timers.persist, tc1)
       else
        if self6.incarnation.timers.persist = seq.FAR then do
          let i28 ← output.Conn.persist_ms bR bM eR eM self6
          ok (core.num.U64.saturating_add now i28, true)
        else ok (self6.incarnation.timers.persist, tc1)) = ok (pers1, tc2) := by
    split
    · split <;> exact ⟨_, _, rfl⟩
    · split
      · obtain ⟨d, hd, _⟩ := TcpLayerTopTimersEmitRow.persist_ms_spec bR bM eR eM self6
        rw [hd, bind_ok]; exact ⟨_, _, rfl⟩
      · exact ⟨_, _, rfl⟩
  obtain ⟨pers1, tc2, hpers_eq⟩ := hpers
  rw [hpers_eq, bind_ok]; simp only [uncurry_apply_pair]
  let pre7 : conn.Conn B E :=
    { self6 with incarnation := { self6.incarnation with timers := { self6.incarnation.timers with persist := pers1 } } }
  have hp_pre7 : SentCorePreserved c pre7 := hp6.trans (by sent_core_rfl)
  have hs7_ex : ∃ self7 : conn.Conn B E,
      (if idle then alive.Conn.arm_idle bR bM eR eM pre7 else ok pre7) = ok self7 ∧
      SentCorePreserved c self7 := by
    cases idle with
    | false => exact ⟨pre7, rfl, hp_pre7⟩
    | true =>
      simp only [↓reduceIte]
      obtain ⟨_, _, _, _, harm, _⟩ := TcpLayerTopHandshakeConnSpecs.arm_idle_spec bR bM eR eM pre7
      exact ⟨_, harm, hp_pre7.trans (by sent_core_rfl)⟩
  obtain ⟨self7, hs7, hp7⟩ := hs7_ex
  apply exists_bind_step hs7 rfl
  have hs8_ex : ∃ self8 : conn.Conn B E,
      (if tc2 then do
          let t1 ← conn.Timers.settle self7.incarnation.timers
          ok { self7 with incarnation := { self7.incarnation with timers := t1 } }
        else ok self7) = ok self8 ∧
      SentCorePreserved c self8 := by
    cases tc2 with
    | false => exact ⟨self7, rfl, hp7⟩
    | true =>
      simp only [↓reduceIte]
      obtain ⟨_, hsettle, _⟩ := TcpLayerTopHandshakeConnSpecs.timers_settle_spec self7.incarnation.timers
      rw [hsettle, bind_ok]
      exact ⟨_, rfl, hp7.trans (by sent_core_rfl)⟩
  obtain ⟨self8, hs8, hp8⟩ := hs8_ex
  apply exists_bind_step hs8 rfl
  have hs9_ex : ∃ (self9 : conn.Conn B E) (more_text : Bool),
      (if u > 0#u64 then do
          let (n, b8) ← match self8.settings.nagle with
            | conn.Nagle.On => ok (conn.Nagle.On, false)
            | conn.Nagle.Off => ok (conn.Nagle.Off, true)
          let b9 ← seq.reached self8.incarnation.timers.persist self8.now
          ok ({ self8 with settings := { self8.settings with nagle := n } },
            (((u >= self8.incarnation.agreed.send_mss) || b8) ||
              (self8.incarnation.send.next = self8.incarnation.send.una)) || b9)
        else ok (self8, false)) = ok (self9, more_text) ∧
      SentCorePreserved c self9 := by
    split
    · obtain ⟨b9, hb9, _⟩ := TcpLayerTopTimersPlan.reached_exists self8.incarnation.timers.persist self8.now
      cases hnag : self8.settings.nagle
      · simp only [bind_ok, uncurry_apply_pair, hb9]
        rw [conn_nagle_id self8 .On hnag]; exact ⟨self8, _, rfl, hp8⟩
      · simp only [bind_ok, uncurry_apply_pair, hb9]
        rw [conn_nagle_id self8 .Off hnag]; exact ⟨self8, _, rfl, hp8⟩
    · exact ⟨self8, false, rfl, hp8⟩
  obtain ⟨self9, more_text, hs9, hp9⟩ := hs9_ex
  apply exists_bind_step hs9 rfl; simp only [uncurry_apply_pair]
  have htail_r (f : conn.Fin) (r9 : conn.Resend) (ka1 : conn.KeepAlive) (r10 : conn.Reset)
      (hr10 : r10 = self9.reset) (ow_new : Bool) :
      SentCorePreserved c
        { self9 with
          incarnation := { self9.incarnation with
            resend := r9,
            keep_alive_owed := ka1,
            send := { self9.incarnation.send with fin := f } },
          owes := ow_new,
          reset := r10 } :=
    hp9.trans { SentCorePreserved.refl self9 with reset_eq := hr10 }
  cases hf9 : self9.incarnation.send.fin <;>
    cases hr9 : self9.incarnation.resend <;>
    cases hka9 : self9.incarnation.keep_alive_owed <;>
    cases hrst9 : self9.reset <;>
    (simp only [bind_ok, uncurry_apply_pair]
     split
     · exact ⟨_, rfl, htail_r _ _ _ _ (by simp [hrst9]) false⟩
     · exact ⟨_, rfl, htail_r _ _ _ _ (by simp [hrst9]) self9.owes⟩)

private theorem sent_finish_syn_fin_cold {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c c_tup : conn.Conn B E) (pl : output.Plan) (now : U64) (syn_fin : U8) (end1 : U64)
    (idle tc1 : Bool)
    (hp_tup : SentCorePreserved c c_tup)
    (hcms_tup : pl.text = 0#u64 → ColdMaskSound c_tup) :
    ∃ c1 : conn.Conn B E,
      (do
        let self6 ←
          if syn_fin != 0#u8 then
            if pl.text = 0#u64 then
              if (c_tup.incarnation.cold_mask &&& conn.COLD_TX) != 0#u8 then
                output.Conn.sent_cold bR bM eR eM c_tup pl c.incarnation.send.max end1 now
              else ok c_tup
            else ok c_tup
          else ok c_tup
        let unsent ← conn.Conn.unsent bR bM eR eM self6
        let (i27, tc2) ←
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
          if tc2 then do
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
        if ((((((¬ self9.incarnation.ack_owed) && (¬ more_text)) && b8) && b9) && (¬ b10)) && b11) &&
            (self9.incarnation.send.next != self9.incarnation.send.iss) then
          ok { self9 with
            incarnation := { self9.incarnation with
              resend := r9,
              keep_alive_owed := ka1,
              send := { self9.incarnation.send with fin := f } },
            owes := false,
            reset := r10 }
        else
          ok { self9 with
            incarnation := { self9.incarnation with
              resend := r9,
              keep_alive_owed := ka1,
              send := { self9.incarnation.send with fin := f } },
            reset := r10 }) = ok c1 ∧
      SentCorePreserved c c1 := by
  have hs6_ex : ∃ self6 : conn.Conn B E,
      (if syn_fin != 0#u8 then
        if pl.text = 0#u64 then
          if (c_tup.incarnation.cold_mask &&& conn.COLD_TX) != 0#u8 then
            output.Conn.sent_cold bR bM eR eM c_tup pl c.incarnation.send.max end1 now
          else ok c_tup
        else ok c_tup
       else ok c_tup) = ok self6 ∧
      SentCorePreserved c self6 := by
    split
    · split
      · rename_i ht0
        split
        · obtain ⟨sc0, hsc0, hp_sc0, _⟩ := sent_cold_core bR bM eR eM c_tup pl c.incarnation.send.max end1 now (hcms_tup ht0)
          exact ⟨sc0, hsc0, hp_tup.trans hp_sc0⟩
        · exact ⟨c_tup, rfl, hp_tup⟩
      · exact ⟨c_tup, rfl, hp_tup⟩
    · exact ⟨c_tup, rfl, hp_tup⟩
  obtain ⟨self6, hs6, hp6⟩ := hs6_ex
  rw [hs6, bind_ok]
  exact sent_finish_after_cold bR bM eR eM c self6 now idle tc1 hp6

private theorem sent_close_arm {B E : Type}
    (c self5 s7 : conn.Conn B E) (pl : output.Plan) (end1 now rto pers0 : U64) (tc2 : Bool)
    (hcms7 : pl.text = 0#u64 → ColdMaskSound s7) :
    ∃ (i49 : U64) (rl2 : conn.RetransLimits) (es2 : conn.EcnState) (b14 : Bool),
      (if (end1 != pl.seq) && ((self5.incarnation.timers.retransmit = seq.FAR) ||
          (c.incarnation.send.max = self5.incarnation.send.una)) then do
        let (fh, first_deferred) ← match s7.incarnation.retrans.first_handoff with
          | conn.FirstHandoff.None => ok (conn.FirstHandoff.None, false)
          | conn.FirstHandoff.Deferred => ok (conn.FirstHandoff.Deferred, true)
        let wireSince ←
          if c.incarnation.send.max = s7.incarnation.send.una then
            if end1 > c.incarnation.send.max then ok now else ok s7.incarnation.retrans.una_since
          else ok s7.incarnation.retrans.una_since
        let (i50, i51, fh1, b15, es3) ←
          if first_deferred then do
            let fh2 ← if end1 > c.incarnation.send.max then ok conn.FirstHandoff.None else ok fh
            ok (s7.incarnation.retrans.retry_since, s7.incarnation.retrans.retransmissions,
              fh2, s7.incarnation.retrans.r1_advised, s7.incarnation.ecn)
          else do
            let (i52, i53, b16) ←
              if ((s7.incarnation.timers.retransmit = seq.FAR) || s7.incarnation.ecn.timer_hold) &&
                  (c.incarnation.send.max = s7.incarnation.send.una) then
                ok (now, 0#u8, false)
              else
                ok (s7.incarnation.retrans.retry_since, s7.incarnation.retrans.retransmissions,
                  s7.incarnation.retrans.r1_advised)
            ok (i52, i53, fh, b16, s7.incarnation.ecn)
        let (es4, at1) ←
          if first_deferred then do
            let i52 ← if es3.timer_hold then ok s7.incarnation.timers.retransmit
              else ok (core.num.U64.saturating_add now rto)
            ok (es3, i52)
          else
            ok (es3, core.num.U64.saturating_add now rto)
        let (i52, b16) ←
          if ((s7.incarnation.timers.retransmit = seq.FAR) && (¬ es4.timer_hold)) || (at1 > s7.incarnation.timers.retransmit) then
            ok (at1, true)
          else ok (s7.incarnation.timers.retransmit, tc2)
        ok (i52, s7.incarnation.send,
          { s7.incarnation.retrans with
            una_since := wireSince,
            retry_since := i50,
            retransmissions := i51,
            first_handoff := fh1,
            r1_advised := b15 },
          es4, b16)
      else do
        let (i50, b16) ←
          if ((end1 != pl.seq) && (pl.seq = self5.incarnation.send.una)) &&
            (pl.seq < c.incarnation.send.max)
          then
            if core.num.U64.saturating_add now rto > s7.incarnation.timers.retransmit then
              ok (core.num.U64.saturating_add now rto, true)
            else ok (s7.incarnation.timers.retransmit, tc2)
          else ok (s7.incarnation.timers.retransmit, tc2)
        ok (i50, s7.incarnation.send, s7.incarnation.retrans, s7.incarnation.ecn, b16)) =
        ok (i49, s7.incarnation.send, rl2, es2, b14) ∧
      es2.enabled = s7.incarnation.ecn.enabled ∧
      es2.timer_hold = s7.incarnation.ecn.timer_hold ∧
      rl2.negative_advice_owed = s7.incarnation.retrans.negative_advice_owed ∧
      (pl.text = 0#u64 →
        ColdMaskSound { s7 with
          incarnation := { s7.incarnation with
            timers := { s7.incarnation.timers with retransmit := i49, persist := pers0 },
            retrans := rl2,
            ecn := es2 } }) := by
  split
  · let wireClock : U64 :=
      if c.incarnation.send.max = s7.incarnation.send.una then
        if end1 > c.incarnation.send.max then now else s7.incarnation.retrans.una_since
      else s7.incarnation.retrans.una_since
    have wireRun : (if c.incarnation.send.max = s7.incarnation.send.una then
        if end1 > c.incarnation.send.max then ok now else ok s7.incarnation.retrans.una_since
      else ok s7.incarnation.retrans.una_since) = ok wireClock := by
      dsimp only [wireClock]
      split
      · split <;> rfl
      · rfl
    cases hfh : s7.incarnation.retrans.first_handoff <;>
      simp only [bind_ok, uncurry_apply_pair, ↓reduceIte, Bool.false_eq_true, wireRun]
    · let arm_rst : Bool := ((s7.incarnation.timers.retransmit = seq.FAR) || s7.incarnation.ecn.timer_hold) &&
        (c.incarnation.send.max = s7.incarnation.send.una)
      set i52_arm : U64 := if arm_rst then now else s7.incarnation.retrans.retry_since
      set i53_arm : U8 := if arm_rst then 0#u8 else s7.incarnation.retrans.retransmissions
      set b16_arm : Bool := if arm_rst then false else s7.incarnation.retrans.r1_advised
      have hp_arm : (if ((s7.incarnation.timers.retransmit = seq.FAR) || s7.incarnation.ecn.timer_hold) &&
            (c.incarnation.send.max = s7.incarnation.send.una)
          then ok (now, 0#u8, false)
          else ok (s7.incarnation.retrans.retry_since, s7.incarnation.retrans.retransmissions,
            s7.incarnation.retrans.r1_advised)) = ok (i52_arm, i53_arm, b16_arm) := by
        dsimp only [i52_arm, i53_arm, b16_arm, arm_rst]; split <;> rfl
      rw [hp_arm]; simp only [bind_ok, uncurry_apply_pair]
      set at2 := core.num.U64.saturating_add now rto
      set i52 : U64 := if ((s7.incarnation.timers.retransmit = seq.FAR) && (¬ s7.incarnation.ecn.timer_hold)) || (at2 > s7.incarnation.timers.retransmit) then at2 else s7.incarnation.timers.retransmit
      set b16 : Bool := if ((s7.incarnation.timers.retransmit = seq.FAR) && (¬ s7.incarnation.ecn.timer_hold)) || (at2 > s7.incarnation.timers.retransmit) then true else tc2
      have hi52 : (if ((s7.incarnation.timers.retransmit = seq.FAR) && (¬ s7.incarnation.ecn.timer_hold)) || (at2 > s7.incarnation.timers.retransmit)
          then ok (at2, true) else ok (s7.incarnation.timers.retransmit, tc2)) = ok (i52, b16) := by
        dsimp only [i52, b16]; split <;> rfl
      rw [hi52, bind_ok]; simp only [uncurry_apply_pair]
      refine ⟨i52, _, s7.incarnation.ecn, b16, rfl, rfl, rfl, rfl, fun ht0 => ?_⟩
      have hc7 := hcms7 ht0
      refine ⟨hc7.1, fun hcr => hc7.2 ?_⟩
      dsimp only [b16_arm] at hcr
      split at hcr
      · cases hr1 : s7.retrans.r1_advised
        · unfold coldRx
          rw [hr1]
          exact hcr
        · unfold coldRx
          simp only [hr1, Bool.true_or, Bool.or_true]
      · exact hcr
    · set fh2 : conn.FirstHandoff := if end1 > c.incarnation.send.max then .None else .Deferred
      have hfh2 : (if end1 > c.incarnation.send.max then ok conn.FirstHandoff.None else ok conn.FirstHandoff.Deferred) = ok fh2 := by
        dsimp only [fh2]; split <;> rfl
      set at1 : U64 := if s7.incarnation.ecn.timer_hold then s7.incarnation.timers.retransmit else core.num.U64.saturating_add now rto
      have hat1 : (if s7.incarnation.ecn.timer_hold then ok s7.incarnation.timers.retransmit else ok (core.num.U64.saturating_add now rto)) = ok at1 := by
        dsimp only [at1]; split <;> rfl
      set i52 : U64 := if ((s7.incarnation.timers.retransmit = seq.FAR) && (¬ s7.incarnation.ecn.timer_hold)) || (at1 > s7.incarnation.timers.retransmit) then at1 else s7.incarnation.timers.retransmit
      set b16 : Bool := if ((s7.incarnation.timers.retransmit = seq.FAR) && (¬ s7.incarnation.ecn.timer_hold)) || (at1 > s7.incarnation.timers.retransmit) then true else tc2
      have hi52 : (if ((s7.incarnation.timers.retransmit = seq.FAR) && (¬ s7.incarnation.ecn.timer_hold)) || (at1 > s7.incarnation.timers.retransmit)
          then ok (at1, true) else ok (s7.incarnation.timers.retransmit, tc2)) = ok (i52, b16) := by
        dsimp only [i52, b16]; split <;> rfl
      rw [hfh2, bind_ok, bind_ok]; simp only [uncurry_apply_pair]
      rw [hat1, bind_ok, bind_ok]; simp only [uncurry_apply_pair]
      rw [hi52, bind_ok]; simp only [uncurry_apply_pair]
      exact ⟨i52, _, s7.incarnation.ecn, b16, rfl, rfl, rfl, rfl, fun ht0 => hcms7 ht0⟩
  · -- the fast-retransmit rearm (N14) moves only the retransmit deadline
    split
    · split <;> simp only [bind_ok, uncurry_apply_pair] <;>
        exact ⟨_, _, _, _, rfl, rfl, rfl, rfl, fun ht0 => hcms7 ht0⟩
    · simp only [bind_ok, uncurry_apply_pair]
      exact ⟨_, _, _, _, rfl, rfl, rfl, rfl, fun ht0 => hcms7 ht0⟩

/-- Combined totality and `SentCorePreserved` of `output.Conn.sent` on a prepared row. -/
theorem sent_total_and_core {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (b : output.Built) (len : Usize) (now : U64)
    (ready : PreparedRowReady bR bM eR eM c b len)
    (hcms : ColdMaskSound c)
    (hsack : TcpLayerSackInv.SackBoardInv lwE c)
    (hspan_max : c.incarnation.send.max.val - c.incarnation.send.una.val ≤ 1073741826)
    (hspan_txt : TcpLayerSegmentFin.PlanTextSpan c b.plan)
    (hrx_sh : c.incarnation.agreed.receive_shift.val ≤ 14)
    (hrx_edge_lt : c.incarnation.recv.edge.val < seq.LIMIT.val - 1)
    (hrx_nxt_le : c.incarnation.recv.next.val ≤ c.incarnation.recv.edge.val)
    (hmss : c.incarnation.congestion.mss.val ≤ 65535) :
    ∃ c1 : conn.Conn B E,
      output.Conn.sent bR bM eR eM c b now = ok c1 ∧
      SentCorePreserved c c1 := by
  have hlim_val : seq.LIMIT.val = 4611686018427387904 := by unfold seq.LIMIT; rfl
  have hu64_max : UScalar.max .U64 = 18446744073709551615 := by rw [UScalar.max_def]; decide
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
  unfold output.Conn.sent
  -- Step 1: `resent` / `resend_waits`
  have hrb : ∃ (r : conn.Resend) (b0 : Bool),
      (match c.incarnation.resend with
        | conn.Resend.No => ok (conn.Resend.No, true)
        | conn.Resend.First => ok (conn.Resend.First, false)
        | conn.Resend.Lost => ok (conn.Resend.Lost, false)) = ok (r, b0) ∧
      r = c.incarnation.resend := by
    cases c.incarnation.resend <;> exact ⟨_, _, rfl, rfl⟩
  obtain ⟨r_init, b0_init, hrb_eq, hr_init_eq⟩ := hrb
  apply exists_bind_step hrb_eq rfl; simp only [uncurry_apply_pair]
  have hstep1 : ∃ self1 : conn.Conn B E,
      (if b0_init then
        ok ({ c with incarnation := { c.incarnation with resend := r_init } }, b.plan)
      else do
        let c0 ←
          if b.plan.text > 0#u64 then
            output.Conn.resent bR bM eR eM
              { c with incarnation := { c.incarnation with resend := r_init } }
              b.plan.seq b.plan.text c.incarnation.send.max
          else do
            let b1 ←
              output.Conn.resend_waits bR bM eR eM
                { c with incarnation := { c.incarnation with resend := r_init } } b.plan
            if b1 then
              ok { c with incarnation := { c.incarnation with resend := r_init } }
            else
              output.Conn.resent bR bM eR eM
                { c with incarnation := { c.incarnation with resend := r_init } }
                b.plan.seq b.plan.text c.incarnation.send.max
        ok (c0, b.plan)) = ok (self1, b.plan) ∧
      SentCorePreserved c self1 ∧ ColdMaskSound self1 ∧
      self1.incarnation.congestion.mss = c.incarnation.congestion.mss ∧
      self1.incarnation.recv = c.incarnation.recv := by
    have hc_id := conn_resend_id c r_init hr_init_eq
    rw [hc_id]
    have hres_tot : ∃ c0, output.Conn.resent bR bM eR eM c
          b.plan.seq b.plan.text c.incarnation.send.max = ok c0 ∧
        SentCorePreserved c c0 ∧ ColdMaskSound c0 ∧
        c0.incarnation.congestion.mss = c.incarnation.congestion.mss ∧
        c0.incarnation.recv = c.incarnation.recv := by
      obtain ⟨c0, hc0, h1, h2⟩ := TcpLayerTopTimersEmitSent.resent_spec bR bM eR eM c
        b.plan.seq b.plan.text c.incarnation.send.max
        (fun _ _ => by
          have hm : c.incarnation.send.max.val < seq.LIMIT.val := hmax_lt
          simp [U64.max, U64.numBits] at *
          omega)
      refine ⟨c0, hc0, ?_⟩
      by_cases hsk : c.incarnation.send.max.val ≤ b.plan.seq.val ∨ b.plan.text = 0#u64
      · rw [h1 hsk]; exact ⟨by sent_core_rfl, hcms, rfl, rfl⟩
      · have hnsk : b.plan.seq.val < c.incarnation.send.max.val ∧ b.plan.text ≠ 0#u64 :=
          ⟨by omega, fun he => hsk (Or.inr he)⟩
        obtain ⟨_, _, _, _, hrf, hrnf⟩ := h2 hnsk
        by_cases hrf_c : c.incarnation.resend = .First
        · rw [hrf hrf_c]; exact ⟨by sent_core_rfl, hcms, rfl, rfl⟩
        · rw [hrnf hrf_c]; exact ⟨by sent_core_rfl, hcms, rfl, rfl⟩
    cases b0_init with
    | true =>
      simp only [↓reduceIte]
      exact ⟨c, rfl, SentCorePreserved.refl c, hcms, rfl, rfl⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      split
      · obtain ⟨c0, hc0, hp⟩ := hres_tot
        rw [hc0, bind_ok]; exact ⟨c0, rfl, hp⟩
      · obtain ⟨w, hw⟩ := resend_waits_total bR bM eR eM lwE c b.plan hsack hmss ready.una_max hmax_lt hspan_max
        rw [hw, bind_ok]
        cases w with
        | true => simp only [↓reduceIte, bind_ok]; exact ⟨c, rfl, SentCorePreserved.refl c, hcms, rfl, rfl⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          obtain ⟨c0, hc0, hp⟩ := hres_tot
          rw [hc0, bind_ok]; exact ⟨c0, rfl, hp⟩
  obtain ⟨self1, hs1, hp1, hcms1, hmss1, hrecv1⟩ := hstep1
  rw [hs1, bind_ok]; simp only [uncurry_apply_pair, lift, bind_ok]
  -- Step 2: `idle_on` + `idle_sent`
  have hidle_ex : ∃ idle : Bool, alive.Conn.idle_on bR bM eR eM self1 = ok idle := by
    unfold alive.Conn.idle_on; cases self1.incarnation.idle <;> exact ⟨_, rfl⟩
  obtain ⟨idle, hidle_on⟩ := hidle_ex
  rw [hidle_on, bind_ok]
  have hs2_ex : ∃ self2 : conn.Conn B E,
      (if idle then alive.Conn.idle_sent bR bM eR eM self1 b.plan now else ok self1) = ok self2 ∧
      SentCorePreserved c self2 ∧ ColdMaskSound self2 ∧
      self2.incarnation.congestion.mss = c.incarnation.congestion.mss ∧
      self2.incarnation.recv = c.incarnation.recv := by
    cases idle with
    | false => exact ⟨self1, rfl, hp1, hcms1, hmss1, hrecv1⟩
    | true =>
      simp only [↓reduceIte, TcpLayerTopTimersEmitSent.idle_sent_spec]
      exact ⟨_, rfl, hp1.trans (by sent_core_rfl), ⟨fun h => hcms1.1 h, fun h => hcms1.2 h⟩, hmss1, hrecv1⟩
  obtain ⟨self2, hs2, hp2, hcms2, hmss2, hrecv2⟩ := hs2_ex
  rw [hs2, bind_ok]
  -- Step 3: `end` + `after_fin_sent`
  obtain ⟨i3, hi3, hi3v⟩ := ok_of_spec (UScalar.add_spec (x := b.plan.seq) (y := b.plan.text) (by omega))
  set syn_fin := b.plan.flags &&& (arrive.SYN ||| arrive.FIN)
  set fin_u64 : U64 := core.convert.num.FromU64Bool.from ((syn_fin &&& arrive.FIN) != 0#u8)
  set syn_u64 : U64 := core.convert.num.FromU64Bool.from ((syn_fin &&& arrive.SYN) != 0#u8)
  have hs3_ex : ∃ (self3 : conn.Conn B E) (end1 : U64),
      (if syn_fin = 0#u8 then do
          let end1 ← b.plan.seq + b.plan.text
          ok (self2, end1)
        else do
          let self4 ←
            if fin_u64 != 0#u64 then do
              let i3' ← b.plan.seq + b.plan.text
              output.Conn.after_fin_sent bR bM eR eM
                { self2 with incarnation := { self2.incarnation with send := { self2.incarnation.send with fin := conn.Fin.Sent i3' } } }
            else ok self2
          let i3' ← b.plan.seq + b.plan.text
          let i4 ← i3' + syn_u64
          let end1 ← i4 + fin_u64
          ok (self4, end1)) = ok (self3, end1) ∧
      SentCorePreserved c self3 ∧ ColdMaskSound self3 ∧
      self3.incarnation.congestion.mss = c.incarnation.congestion.mss ∧
      self3.incarnation.recv = c.incarnation.recv := by
    split
    · rw [hi3, bind_ok]; exact ⟨self2, i3, rfl, hp2, hcms2, hmss2, hrecv2⟩
    · have hsyn_le : syn_u64.val ≤ 1 := by dsimp only [syn_u64]; cases ((syn_fin &&& arrive.SYN) != 0#u8) <;> decide
      have hfin_le : fin_u64.val ≤ 1 := by dsimp only [fin_u64]; cases ((syn_fin &&& arrive.FIN) != 0#u8) <;> decide
      obtain ⟨i4, hi4, hi4v⟩ := ok_of_spec (UScalar.add_spec (x := i3) (y := syn_u64) (by omega))
      obtain ⟨end1, hend1, _⟩ := ok_of_spec (UScalar.add_spec (x := i4) (y := fin_u64) (by omega))
      split
      · rw [hi3, bind_ok, TcpLayerTopTimersEmitSent.after_fin_sent_spec, bind_ok, bind_ok, hi4, bind_ok, hend1, bind_ok]
        refine ⟨_, end1, rfl, ?_, ?_, hmss2, hrecv2⟩
        · refine hp2.trans { SentCorePreserved.refl self2 with state_step := ?_, fresh_back := ?_ }
          · cases self2.incarnation.state <;> simp
          · intro hs
            revert hs
            cases self2.incarnation.state <;> simp
        · constructor
          · intro hct; apply hcms2.1
            unfold coldTx conn.Conn.state at hct ⊢
            dsimp only at hct ⊢
            cases hst : self2.incarnation.state <;> simp only [hst] at hct ⊢ <;> exact hct
          · intro hcr; apply hcms2.2
            cases htw : self2.reopen.from_tw
            · unfold coldRx at hcr ⊢
              dsimp only at hcr ⊢
              cases hst : self2.incarnation.state <;>
                simp only [hst, htw, Bool.false_eq_true, ↓reduceIte] at hcr ⊢ <;> exact hcr
            · unfold coldRx; simp [htw]
      · rw [hi3, bind_ok, bind_ok, hi4, bind_ok, hend1, bind_ok]
        exact ⟨self2, end1, rfl, hp2, hcms2, hmss2, hrecv2⟩
  obtain ⟨self3, end1, hs3, hp3, hcms3, hmss3, hrecv3⟩ := hs3_ex
  apply exists_bind_step hs3 rfl; simp only [uncurry_apply_pair]
  -- Step 4: `sent_karn`
  have hsb1 : ∃ (s_st : conn.Stamps) (b1 : Bool),
      (match self3.incarnation.agreed.stamps with
        | conn.Stamps.Off => ok (conn.Stamps.Off, true)
        | conn.Stamps.On => ok (conn.Stamps.On, false)) = ok (s_st, b1) ∧
      self3.incarnation.agreed.stamps = s_st := by
    cases self3.incarnation.agreed.stamps <;> exact ⟨_, _, rfl, rfl⟩
  obtain ⟨s_st, b1_st, hsb1_eq, hs_st_eq⟩ := hsb1
  apply exists_bind_step hsb1_eq rfl; simp only [uncurry_apply_pair]
  have hs4_ex : ∃ self4 : conn.Conn B E,
      (if (end1 != b.plan.seq) && b1_st then
        output.Conn.sent_karn bR bM eR eM
          { self3 with incarnation := { self3.incarnation with agreed := { self3.incarnation.agreed with stamps := s_st } } }
          b.plan.seq end1 c.incarnation.send.max now
      else
        ok { self3 with incarnation := { self3.incarnation with agreed := { self3.incarnation.agreed with stamps := s_st } } }) = ok self4 ∧
      SentCorePreserved c self4 ∧ ColdMaskSound self4 ∧
      self4.incarnation.congestion.mss = c.incarnation.congestion.mss ∧
      self4.incarnation.recv = c.incarnation.recv := by
    rw [conn_agreed_stamps_id self3 s_st hs_st_eq]
    split
    · rw [TcpLayerTopTimersEmitSent.sent_karn_spec]
      refine ⟨_, rfl, ?_, ?_, ?_, ?_⟩
      · split <;> [exact hp3.trans (by sent_core_rfl); (split <;> exact hp3.trans (by sent_core_rfl))]
      · split <;> [exact hcms3; (split <;> exact hcms3)]
      · split <;> [exact hmss3; (split <;> exact hmss3)]
      · split <;> [exact hrecv3; (split <;> exact hrecv3)]
    · exact ⟨self3, rfl, hp3, hcms3, hmss3, hrecv3⟩
  obtain ⟨self4, hs4, hp4, hcms4, hmss4, hrecv4⟩ := hs4_ex
  rw [hs4, bind_ok]
  -- Step 5: `next`, `max`, `offer_window` / `offered`
  set next1 : U64 := if (end1 != b.plan.seq) && (end1 > self4.incarnation.send.next) then end1 else self4.incarnation.send.next
  set max1 : U64 := if end1 > self4.incarnation.send.max then end1 else self4.incarnation.send.max
  have hnext_ok : (if (end1 != b.plan.seq) && (end1 > self4.incarnation.send.next) then ok end1 else ok self4.incarnation.send.next) = ok next1 := by
    dsimp only [next1]; split <;> rfl
  have hmax_ok : (if end1 > self4.incarnation.send.max then ok end1 else ok self4.incarnation.send.max) = ok max1 := by
    dsimp only [max1]; split <;> rfl
  rw [hnext_ok, bind_ok, hmax_ok, bind_ok]
  have hs5_ex : ∃ (self5 : conn.Conn B E) (tc0 : Bool),
      (if (b.plan.flags &&& arrive.ACK) != 0#u8 then do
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
        ok (self5, tc0) ∧
      SentCorePreserved c self5 ∧ ColdMaskSound self5 ∧
      self5.incarnation.congestion.mss = c.incarnation.congestion.mss := by
    split
    · rename_i hack_b
      set i4_ack : U64 := if self4.incarnation.timers.ack != seq.FAR then seq.FAR else self4.incarnation.timers.ack
      set tc1 : Bool := if self4.incarnation.timers.ack != seq.FAR then true else idle
      have hack_t : (if self4.incarnation.timers.ack != seq.FAR then ok (seq.FAR, true)
          else ok (self4.incarnation.timers.ack, idle)) = ok (i4_ack, tc1) := by
        dsimp only [i4_ack, tc1]; split <;> rfl
      rw [hack_t, bind_ok]; simp only [uncurry_apply_pair]
      let base5 : conn.Conn B E :=
        { self4 with
          incarnation := { self4.incarnation with
            ack_owed := false,
            last_ack_sent := self4.incarnation.recv.next,
            timers := { self4.incarnation.timers with ack := i4_ack },
            send := { self4.incarnation.send with next := next1, max := max1 },
            recv := { self4.incarnation.recv with unacknowledged := 0#u8 } } }
      let base5syn : conn.Conn B E :=
        { base5 with
          incarnation.send_cold := { self4.incarnation.send_cold with
            first_syn_ack := conn.FirstSynAck.Gone } }
      have hp_b5 : SentCorePreserved c base5 := hp4.trans (by sent_core_rfl)
      have hcms_b5 : ColdMaskSound base5 := hcms4
      have hp_b5syn : SentCorePreserved c base5syn := hp4.trans (by sent_core_rfl)
      have hcms_b5syn : ColdMaskSound base5syn := hcms4
      split
      · obtain ⟨_, how, _⟩ := TcpLayerTopTimersEmitSent.offered_syn_spec bR bM eR eM base5syn b.window
          (by change self4.incarnation.recv.next.val < seq.LIMIT.val - 1; rw [hrecv4]; omega)
        rw [how, bind_ok]
        exact ⟨_, tc1, rfl, hp_b5syn.trans (by sent_core_rfl), hcms_b5syn, hmss4⟩
      · obtain ⟨_, hof, _⟩ := TcpLayerTopTimersEmitSent.offered_spec bR bM eR eM base5 b.window
          (by change self4.incarnation.agreed.receive_shift.val ≤ 14; rw [hp4.agreed_eq]; exact hrx_sh)
          (by change self4.incarnation.recv.next.val < seq.LIMIT.val - 1; rw [hrecv4]; omega)
        rw [hof, bind_ok]
        exact ⟨_, tc1, rfl, hp_b5.trans (by sent_core_rfl), hcms_b5, hmss4⟩
    · exact ⟨_, idle, rfl, hp4.trans (by sent_core_rfl), hcms4, hmss4⟩
  obtain ⟨self5, tc0, hs5, hp5, hcms5, _⟩ := hs5_ex
  apply exists_bind_step hs5 rfl; simp only [uncurry_apply_pair]
  -- Step 6: tuple block + `sent_finish_syn_fin_cold`, zero `simp` on 57-tuples!
  split
  · obtain ⟨rto, hrto, _⟩ := TcpLayerTopHandshakeConnSpecs.rto_ms_spec bR bM eR eM self5
    apply exists_bind_bind_step hrto rfl
    split
    · -- `b.plan.text > 0#u64` (`b.plan.text = 0#u64` is vacuously false!)
      rename_i htxt_gt
      have hnot_zero : ∀ h0 : b.plan.text = 0#u64, False := fun h0 => by
        have : 0 < b.plan.text.val := htxt_gt
        rw [h0] at this; exact Nat.lt_irrefl 0 this
      obtain ⟨i49, hi49, _⟩ := TcpLayerTopTimersPlan.max64_exists
        self5.incarnation.send_cold.largest_flight_segment b.plan.text
      apply exists_bind3_step hi49 rfl
      let s5_lfs : conn.Conn B E :=
        { self5 with
          incarnation := { self5.incarnation with
            send_cold := { self5.incarnation.send_cold with largest_flight_segment := i49 } } }
      have hs6_txt : ∃ self6 : conn.Conn B E,
          (if (self5.incarnation.cold_mask &&& ((conn.COLD_TX ||| conn.COLD_IW) ||| conn.COLD_LIMITED)) != 0#u8 then
            output.Conn.sent_cold bR bM eR eM s5_lfs b.plan c.incarnation.send.max end1 now
           else ok s5_lfs) = ok self6 ∧
          SentCorePreserved c self6 := by
        split
        · obtain ⟨sc0, hsc0, hp_sc0, _⟩ := sent_cold_core bR bM eR eM s5_lfs b.plan
            c.incarnation.send.max end1 now hcms5
          exact ⟨sc0, hsc0, (hp5.trans (by sent_core_rfl)).trans hp_sc0⟩
        · exact ⟨s5_lfs, rfl, hp5.trans (by sent_core_rfl)⟩
      obtain ⟨self6, hs6_t, hp6_t⟩ := hs6_txt
      apply exists_bind3_step hs6_t rfl
      set pers0 : U64 := if self6.incarnation.timers.persist != seq.FAR then seq.FAR else self6.incarnation.timers.persist
      set b14 : Bool := if self6.incarnation.timers.persist != seq.FAR then true else tc0
      have hp_eq : (if self6.incarnation.timers.persist != seq.FAR then ok (seq.FAR, true)
          else ok (self6.incarnation.timers.persist, tc0)) = ok (pers0, b14) := by
        dsimp only [pers0, b14]; split <;> rfl
      apply exists_bind3_step hp_eq rfl
      apply exists_bind_bind_ok_step rfl
      let s6_ls : conn.Conn B E := { self6 with incarnation := { self6.incarnation with last_send := now } }
      have hp6_ls : SentCorePreserved c s6_ls := hp6_t.trans (by sent_core_rfl)
      obtain ⟨i49', rl2, es2, b14', harm_eq, hes_en, held, hrl_neg, hcms_arm⟩ :=
        sent_close_arm c self5 s6_ls b.plan end1 now rto pers0 b14 (fun h0 => (hnot_zero h0).elim)
      apply exists_bind_bind_step harm_eq rfl
      apply exists_bind_ok_step rfl
      exact sent_finish_syn_fin_cold bR bM eR eM c
        { s6_ls with
          incarnation := { s6_ls.incarnation with
            timers := { s6_ls.incarnation.timers with retransmit := i49', persist := pers0 },
            retrans := rl2,
            ecn := es2 } }
        b.plan now syn_fin end1 idle b14'
        (hp6_ls.trans { SentCorePreserved.refl s6_ls with ecn_enabled_eq := hes_en, ecn_hold_eq := held, neg_advice_eq := hrl_neg })
        hcms_arm
    · -- `¬ (b.plan.text > 0#u64)`
      apply exists_bind_bind_ok_step rfl
      obtain ⟨i49', rl2, es2, b14', harm_eq, hes_en, held, hrl_neg, hcms_arm⟩ :=
        sent_close_arm c self5 self5 b.plan end1 now rto self5.incarnation.timers.persist tc0 (fun _ => hcms5)
      apply exists_bind_bind_step harm_eq rfl
      apply exists_bind_ok_step rfl
      exact sent_finish_syn_fin_cold bR bM eR eM c
        { self5 with
          incarnation := { self5.incarnation with
            timers := { self5.incarnation.timers with retransmit := i49', persist := self5.incarnation.timers.persist },
            retrans := rl2,
            ecn := es2 } }
        b.plan now syn_fin end1 idle b14'
        (hp5.trans { SentCorePreserved.refl self5 with ecn_enabled_eq := hes_en, ecn_hold_eq := held, neg_advice_eq := hrl_neg })
        hcms_arm
  · apply exists_bind_ok_step rfl
    exact sent_finish_syn_fin_cold bR bM eR eM c self5 b.plan now syn_fin end1 idle tc0 hp5 (fun _ => hcms5)

/-- Unconditional concrete execution of `(tcpTakes mem).LayerInst.emit s' now out` when
`prepare s now = ok (some hd, s')` selects `s'.prepared = .Row at_`. -/
theorem emit_row_exec_spec {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {l es : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit))
    (at_ : Usize) (out : Slice U8)
    (rel : TcpTopRel mem laws config key s l h)
    (prep : (tcpTakes mem).LayerInst.prepare s now = ok (some hd, s'))
    (selected : s'.prepared = .Row at_)
    (rel' : TcpTopRel mem laws config key s' (l ++ es) h)
    (hout : out.length = hd.len.val) :
    ∃ (s'' : Tcp M Bf Rn Rw Ow) (out' : Slice U8) (row row' : conn.Conn Bf Rn),
      (tcpTakes mem).LayerInst.emit s' now out = ok (s'', out') ∧
      out'.length = hd.len.val ∧
      SlotSome mem s' at_ row ∧
      SlotSome mem s'' at_ row' ∧
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s''.rows =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.count s'.rows ∧
      (∀ j, j ≠ at_ → mem.fictionet_corelayerRowsSelf_RowsConnInst.row s''.rows j =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows j) ∧
      output.Conn.write mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row s'.built out = ok (true, out') ∧
      output.Conn.sent mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row s'.built s'.clock = ok row' ∧
      SentCorePreserved row row' ∧
      s''.clock = s'.clock ∧
      s''.key = s'.key ∧
      s''.owed = s'.owed ∧
      s''.owed_start = s'.owed_start ∧
      s''.owed_len = s'.owed_len ∧
      s''.deferred_mask = s'.deferred_mask ∧
      s''.deferred_at = s'.deferred_at ∧
      s''.reports_owed = s'.reports_owed ∧
      s''.advice_owed = s'.advice_owed ∧
      s''.prepared = .Nothing ∧
      (∀ n, mem.fictionet_corelayerRowsSelf_RowsConnInst.count s''.rows = ok n →
        0 < n.val → s''.turn.val < n.val) := by
  obtain ⟨row, hslot, ready, _, hspan, _, heff_eq, hrow_now, _⟩ :=
    prepare_row_origin_spec now hd at_ rel prep selected rel'
  obtain ⟨cs', _, hRows', _, _⟩ := rel'.witness
  have hwf0 := hRows'.slot_wf at_ row hslot
  have hwf_sb := hwf0.send_ring
  have hsack := hwf0.sack_board
  have hft_wf := hwf0.connected
  obtain ⟨_, _, _, _, _, hspan_max, _, _, _, hrx_sh, _, _, hrx_nxt_le, _, _, hrx_edge_lt,
    _, _, _, _, _, _, _, _, _, hcong_wf, _, _, _, _, _, _, _⟩ := hft_wf ready.live
  have hcms := hRows'.cold_mask_sound at_ row hslot
  have hmss_le : row.incarnation.congestion.mss.val ≤ 65535 := hcong_wf.1
  obtain ⟨out', hwr, hout'_len⟩ := write_total_of_ready
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    (bufLaw laws) row s'.built hd.len out ready hwf_sb hspan hout
  obtain ⟨row', hsent, hcore⟩ := sent_total_and_core
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    (runsLaw laws) row s'.built hd.len s'.clock ready hcms hsack
    (span_of_room hspan_max) hspan hrx_sh hrx_edge_lt hrx_nxt_le hmss_le
  -- Execute `Tcp.write_chosen mem s' now out`.
  have ⟨cnt, hcnt, hat_lt, hrow_at⟩ := hslot
  obtain ⟨o0, back0, hrow0, hmut0⟩ := laws.rows.1 s'.rows at_
  rw [hrow_at] at hrow0; obtain rfl := (ok_inj hrow0).symm
  obtain ⟨hcnt_back, hread_back⟩ := laws.rows.2.1 s'.rows at_ row back0 hmut0 row'
  have hat_add : at_.val + (1#usize).val ≤ UScalar.max .Usize := by
    have hc := cnt.hBounds
    rw [UScalar.max_def]
    have h1 : (1#usize).val = 1 := rfl
    rw [h1]
    omega
  obtain ⟨next_turn, hnext_turn, hnext_val⟩ := ok_of_spec (UScalar.add_spec (x := at_) (y := 1#usize) hat_add)
  have hstep_s' : stepped s' now = s' := by
    unfold stepped
    split
    · rename_i hgt
      have hgt_v : s'.clock.val < (TcpLayerStepClock.clockAt now).val := hgt
      have := TcpLayerStepClock.clockAt_val now
      have hev := congrArg UScalar.val heff_eq
      rw [effNow_val] at hev; omega
    · rfl
  let turn' : Usize := if next_turn < cnt then next_turn else 0#usize
  let s'' : Tcp M Bf Rn Rw Ow :=
    { s' with rows := back0 (some row'), turn := turn', prepared := .Nothing }
  have hemit : (tcpTakes mem).LayerInst.emit s' now out = ok (s'', out') := by
    change Tcp.write_chosen mem s' now out = ok (s'', out')
    unfold Tcp.write_chosen
    rw [step_clock_eq, bind_ok]
    simp only [uncurry_apply_pair, hstep_s', selected, heff_eq]
    rw [hmut0, bind_ok]; simp only [uncurry_apply_pair]
    rw [hwr, bind_ok]; simp only [uncurry_apply_pair, ↓reduceIte]
    simp only [rowAtClock_result_same hrow_now, bind_ok, hsent, uncurry_apply_pair]
    rw [hnext_turn, bind_ok, hcnt_back.trans hcnt, bind_ok]
    dsimp only [s'', turn']
    split <;> rfl
  refine ⟨s'', out', row, row', hemit, hout'_len, hslot,
    ⟨cnt, hcnt_back.trans hcnt, hat_lt, by change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back0 (some row')) at_ = _; rw [hread_back at_]; simp⟩,
    hcnt_back,
    fun j hj => by change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back0 (some row')) j = _; rw [hread_back j]; simp [hj],
    hwr, hsent, hcore, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  intro n hn hpos
  change _ at hn
  have hcnt' : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s''.rows = ok cnt := hcnt_back.trans hcnt
  rw [hcnt'] at hn; obtain rfl := ok_inj hn
  dsimp only [s'', turn']
  split
  · rename_i hlt_n; exact hlt_n
  · exact hpos

end WriteSentEmitTotal

/-! ## Section 3: Wire segment decoding and `tcpReading.down` -/

section WireDecodeAndDown

/-- Canonical network translation of `ends.network`. -/
def rowNet (n : fictionet_proto_tcp.segment.Network) : TcpProtoSpec.Network :=
  match n with
  | .V4 s d => TcpProtoSpec.Network.ipv4 s.bv d.bv
  | .V6 s d => TcpProtoSpec.Network.ipv6 s.bv d.bv

/-- Record when the first SYN's ISS was selected. Its transmission
time is independent of the clock retained across lower deferrals. -/
def emitIsnChosenAt {B E : Type} (row : conn.Conn B E) (seg : TcpProtoSpec.Segment) : Option Nat :=
  if seg.header.flags.syn && decide (row.send.max = row.send.iss) then
    some row.incarnation.isn_chosen_at.val
  else none

/-- Canonical `SendMore` for a connection row `row`. -/
def rowSendMore {B E : Type} (row : conn.Conn B E) (pair : Lookup.Pair Address) : SendMore :=
  { diffserv := row.settings.tos.val / 4
    ttl := match row.settings.hop_limit with
      | none => tcpEndpointConfig.ttl
      | some v => v.val
    localAddress := pair.localSocket.address
    sourceRoute := none }

/-- Unconditional wire decoding and `tcpReading.down` correspondence for a prepared row
segment written by `output.Conn.write`. -/
theorem emit_row_wire_spec {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {l es : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit))
    (at_ : Usize) (row : conn.Conn Bf Rn) (pair : Lookup.Pair Address) (out out' : Slice U8)
    (rel : TcpTopRel mem laws config key s l h)
    (prep : (tcpTakes mem).LayerInst.prepare s now = ok (some hd, s'))
    (selected : s'.prepared = .Row at_)
    (rel' : TcpTopRel mem laws config key s' (l ++ es) h)
    (hslot : SlotSome mem s' at_ row)
    (hpair : endsToPair row.ends = pair)
    (hout' : out'.length = hd.len.val)
    (hwr : output.Conn.write mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row s'.built out = ok (true, out')) :
    ∃ (seg : TcpProtoSpec.Segment),
      TcpProtoSpec.Encodes (rowNet row.ends.network) seg (tcpOcts out'.val) ∧
      TcpProtoSpec.decode (rowNet row.ends.network) (tcpOcts out'.val) = .ok seg ∧
      seg.header.seq = UInt32.ofNat s'.built.plan.seq.val ∧
      (seg.header.flags.ack = true → seg.header.ack = UInt32.ofNat row.incarnation.recv.next.val) ∧
      seg.data.length = s'.built.plan.text.val ∧
      seg.header.flags.syn = s'.built.plan.flags.val.testBit 1 ∧
      seg.header.flags.fin = s'.built.plan.flags.val.testBit 0 ∧
      tcpReading.down (.unit hd.requested out'.val)
        (.conn pair.localSocket.address pair.remoteSocket.address
          (.segment (tcpOcts out'.val)
            ((hd.requested.tos.val % 4 == 2) || (hd.requested.tos.val % 4 == 1))
            true (rowSendMore row pair))) := by
  obtain ⟨row0, hslot0, ready, _, hspan, _, _, _, tos, _, hsend, htos_div, _⟩ :=
    prepare_row_origin_spec now hd at_ rel prep selected rel'
  have ⟨_, _, _, hr0⟩ := hslot0
  have ⟨_, _, _, hr⟩ := hslot
  have hrow_eq : row0 = row := Option.some.inj (ok_inj (hr0.symm.trans hr))
  subst row0
  obtain ⟨_, _, hRows', _, _⟩ := rel'.witness
  have hwf0 := hRows'.slot_wf at_ row hslot
  have hwf_sb := hwf0.send_ring
  have hft_wf := hwf0.connected
  obtain ⟨_, _, _, _, _, hspan_max, _⟩ := hft_wf ready.live
  have htxt_le : s'.built.plan.text.val ≤ 1073741826 := by
    obtain ⟨_, htot_le, hmax_le, _, _⟩ := build_header_and_len
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row s'.built.plan s'.built ready.cold_tx_sound ready.tx_ok ready.built_ok
    by_cases h0 : s'.built.plan.text.val = 0
    · omega
    · have hp := Nat.pos_of_ne_zero h0
      have htv : (UScalar.cast .Usize s'.built.plan.text).val = s'.built.plan.text.val := by
        rw [UScalar.cast_val_eq]
        have h1 := (hspan hp).1
        have h2 := (hspan hp).2.1
        have h3 := row.send_buffer.len.hBounds
        exact Nat.mod_eq_of_lt (by omega)
      omega
  have hpow : 4294967296 ≤ 2 ^ System.Platform.numBits := by
    rcases System.Platform.numBits_eq with e | e <;> rw [e] <;> norm_num
  have hmax_u : 4294967295 ≤ Usize.max := by
    rw [Usize.max_def]; rcases System.Platform.numBits_eq with e | e <;> simp [Usize.numBits, e]
  obtain ⟨_, s0, _, _, hencs, h1, h2, h3, hsyn, hfin, hdl, _⟩ :=
    TcpLayerSegmentOut.write_facts
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row s'.built out out'
      (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
      ready.tx_ok.1 ready.tx_ok.2 ⟨_, (bufLaw laws).as_ref row.send_buffer.storage⟩ hwr
  rw [Nat.mod_eq_of_lt (by omega : s'.built.plan.text.val < 2 ^ System.Platform.numBits)] at hdl
  set seg := TcpProtoSpec.WireRoundTrip.sent (rowNet row.ends.network) s0
  have hencs' : TcpProtoSpec.Encodes (rowNet row.ends.network) seg (tcpOcts out'.val) := hencs
  -- Unpack `send_of_with` (`hsend`) to match `tcpReading.down`.
  unfold send_of_with at hsend
  obtain ⟨⟨src_ip, dst_ip⟩, haddr, hsend⟩ := bind_ok_inv hsend
  obtain ⟨plen, hplen, hsend⟩ := bind_ok_inv hsend
  have hreq_eq := (ok_inj hsend).symm
  have hplen_val : plen.val = hd.len.val := by
    obtain ⟨_, hml_le, _⟩ := build_header_and_len
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row s'.built.plan s'.built ready.cold_tx_sound ready.tx_ok ready.built_ok
    have hlen65 : hd.len.val ≤ 65535 := by rw [ready.len_eq]; omega
    unfold fictionet_interface_datagrams.length at hplen
    simp only [lift, bind_ok] at hplen
    have hlt_m : ¬ (hd.len > (UScalar.cast .Usize core.num.U32.MAX)) := by
      intro hgt
      have hgt_v : (UScalar.cast .Usize core.num.U32.MAX).val < hd.len.val := hgt
      rw [UScalar.cast_val_eq] at hgt_v
      have hm32 : core.num.U32.MAX.val = 4294967295 := by simp [core.num.U32.MAX, U32.rMax]
      have hpow_u : 4294967295 < 2 ^ UScalarTy.Usize.numBits := by
        change 4294967295 < 2 ^ System.Platform.numBits; omega
      rw [hm32, Nat.mod_eq_of_lt hpow_u] at hgt_v
      omega
    simp only [hlt_m, ↓reduceIte] at hplen
    obtain rfl := ok_inj hplen
    rw [UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; omega)
  have hsrc_dst : tcpToAddr src_ip = pair.localSocket.address ∧
      tcpToAddr dst_ip = pair.remoteSocket.address := by
    rw [← hpair]
    cases hn : row.incarnation.ends.network with
    | V4 s4 d4 =>
      rw [hn, TcpLayerHost.addresses_of_v4] at haddr
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj haddr)
      simp [endsToPair, hn, tcpToAddr, AddressOctets.u32_from_to]
    | V6 s6 d6 =>
      rw [hn, TcpLayerHost.addresses_of_v6] at haddr
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj haddr)
      simp [endsToPair, hn, tcpToAddr, AddressOctets.u128_from_to]
  refine ⟨seg, hencs', hencs'.1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [seg, TcpProtoSpec.WireRoundTrip.sent, TcpProtoSpec.WireRoundTrip.frame]; exact h1
  · simp only [seg, TcpProtoSpec.WireRoundTrip.sent, TcpProtoSpec.WireRoundTrip.frame]
    intro ha; rw [h3] at ha; exact h2 ha
  · simp only [seg, TcpProtoSpec.WireRoundTrip.sent]; exact hdl
  · simp only [seg, TcpProtoSpec.WireRoundTrip.sent, TcpProtoSpec.WireRoundTrip.frame]
    simpa only [TcpProtoSpec.Flags.ofNat] using hsyn
  · simp only [seg, TcpProtoSpec.WireRoundTrip.sent, TcpProtoSpec.WireRoundTrip.frame]
    simpa only [TcpProtoSpec.Flags.ofNat] using hfin
  · dsimp only [tcpReading]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, rfl, ?_, rfl⟩
    · rw [hreq_eq]; exact hsrc_dst.1
    · rw [hreq_eq]; exact hsrc_dst.2
    · rw [hreq_eq]; unfold PROTOCOL; rfl
    · rw [hreq_eq]
    · rw [hreq_eq]; exact htos_div
    · intro v hv; rw [hreq_eq] at hv; dsimp only at hv; simp only [rowSendMore, hv]
    · rw [hreq_eq]; exact hplen_val.trans hout'.symm

end WireDecodeAndDown

/-! ## Section 4: Explicit two-clock-domain split (`#576`)

1. **Ordinary retry clock domain (`ordinaryRtoStallSince` / `retrans.retry_since`)**:
   * Fresh wire send (`first_handoff = .None`, `timers.retransmit = seq.FAR`) -> `retry_since = now`,
     `retransmissions = 0`, matching `ordinaryRtoStallSince = some retry_since.val`.
   * First wire send after `.lowerDeferred` (`deferredRtoOrigin = some origin`,
     `first_handoff = .Deferred`) -> `output.Conn.sent` clears `first_handoff := .None` when
     `endSeq > send.max` while retaining `retry_since` at `origin.time`, matching
     `ordinaryRtoStallSince = some retry_since.val` (`first_deferred_retry_readback`).
   * Already-armed flight send -> retains `retry_since` and `retransmissions`, matching
     `ordinaryRtoStallSince = some retry_since.val` (`armed_retry_readback_after_send`).

2. **Physical wire stall clock domain (`stalledSince` / `idle_sent`'s `outstanding_since`)**:
   * When `row.idle = .On` and `(0 < text ∨ syn_fin ≠ 0) ∧ send.max = send.una`,
     `alive.Conn.idle_sent` inside `output.Conn.sent` writes `row'.outstanding_since = now`,
     matching physical `stalledSince = some now.val`.
-/

section ClockDomains

/-- **Domain A (1/3) — Fresh ordinary retry clock:** a fresh control wire send starts
`retry_since = now` and `retransmissions = 0`, matching `ordinaryRtoStallSince` and
`retransmissionTimeouts`. -/
theorem emit_row_ordinary_retry_fresh {B E Message : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (old row' : conn.Conn B E) (b : output.Built) (now : U64)
    (a : Agreed) (tr : List (Entry Message)) (x : Tx) (m : SendMore)
    (hsent : output.Conn.sent bR bM eR eM old b now = ok row')
    (_hcore : SentCorePreserved old row')
    (hnoText : b.plan.text = 0#u64)
    (hctrl : (b.plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8)
    (hunarmed : old.incarnation.timers.retransmit = seq.FAR)
    (hstopped : old.incarnation.send.max = old.incarnation.send.una)
    (hfresh : old.retrans.first_handoff = .None)
    (hxt : x.t = now.val)
    (hinactive : earliestRtoPosition a tr ≠ some (UInt32.ofNat row'.send.una.val))
    (hnoDef : deferredRtoOrigin a tr = none)
    (hnoStall : stalledSince a tr (UInt32.ofNat row'.send.una.val) = none)
    (hstream : streamSend a (proj tr) x.seg = true)
    (hocc : TcpProtoSpec.occupies x.seg (UInt32.ofNat row'.send.una.val) = true)
    (holdest : earliestOutstanding a (proj (tr ++ [.sent x m])) = some (UInt32.ofNat row'.send.una.val)) :
    row'.incarnation.retrans.retry_since = now ∧
    row'.incarnation.retrans.retransmissions = 0#u8 ∧
    ordinaryRtoStallSince a (tr ++ [.sent x m]) (UInt32.ofNat row'.send.una.val) =
      some row'.retrans.retry_since.val ∧
    row'.retrans.retransmissions.val = min
      (retransmissionTimeouts a (tr ++ [.sent x m]) (UInt32.ofNat row'.send.una.val)) U8.max := by
  obtain ⟨hclk, hcnt⟩ := sent_starts_wire_retry bR bM eR eM now old row' b hnoText hctrl hunarmed hstopped hfresh hsent
  have hrd := first_wire_retry_readback row' a tr x m hinactive hnoDef hnoStall hstream hocc holdest
    (by change row'.incarnation.retrans.retry_since.val = x.t; rw [hclk, hxt]) hcnt
  exact ⟨hclk, hcnt, hrd.1, hrd.2⟩

/-- **Domain A (2/3) — Post-deferral ordinary retry clock:** on the first wire send
after `.lowerDeferred`, `output.Conn.sent` retains `retry_since` (`= origin.time`) and
`retransmissions` (while clearing `first_handoff := .None` when `endSeq > old.send.max`),
preserving `ordinaryRtoStallSince` and `retransmissionTimeouts`. -/
theorem emit_row_ordinary_retry_deferred {B E Message : Type}
    (old row' : conn.Conn B E)
    (a : Agreed) (tr : List (Entry Message)) (x : Tx) (m : SendMore) (origin : DeferredSend)
    (hcore : SentCorePreserved old row')
    (hdef : deferredRtoOrigin a tr = some origin)
    (hpos : origin.seq = UInt32.ofNat old.send.una.val)
    (hclk_kept : row'.retrans.retry_since = old.retrans.retry_since)
    (hcnt_kept : row'.retrans.retransmissions = old.retrans.retransmissions)
    (holdest : earliestOutstanding a (proj (tr ++ [.sent x m])) = some (UInt32.ofNat row'.send.una.val))
    (hclk0 : ordinaryRtoStallSince a tr (UInt32.ofNat old.send.una.val) = some old.retrans.retry_since.val)
    (hcnt0 : old.retrans.retransmissions.val =
      min (retransmissionTimeouts a tr (UInt32.ofNat old.send.una.val)) U8.max) :
    ordinaryRtoStallSince a (tr ++ [.sent x m]) (UInt32.ofNat row'.send.una.val) =
      some row'.retrans.retry_since.val ∧
    row'.retrans.retransmissions.val = min
      (retransmissionTimeouts a (tr ++ [.sent x m]) (UInt32.ofNat row'.send.una.val)) U8.max :=
  first_deferred_retry_readback old row' a tr x m origin hdef hpos hcore.send_una_eq
    hclk_kept hcnt_kept holdest hclk0 hcnt0

/-- **Domain A (3/3) — Armed-flight ordinary retry clock:** a send that retains the armed
retry fields at `SND.UNA` preserves `ordinaryRtoStallSince` and `retransmissionTimeouts`. -/
theorem emit_row_ordinary_retry_armed {B E Message : Type}
    (old row' : conn.Conn B E)
    (a : Agreed) (tr : List (Entry Message)) (x : Tx) (m : SendMore)
    (hcore : SentCorePreserved old row')
    (hclk_kept : row'.retrans.retry_since = old.retrans.retry_since)
    (hcnt_kept : row'.retrans.retransmissions = old.retrans.retransmissions)
    (holdest : earliestOutstanding a (proj (tr ++ [.sent x m])) = some (UInt32.ofNat row'.send.una.val))
    (hclk0 : ordinaryRtoStallSince a tr (UInt32.ofNat old.send.una.val) = some old.retrans.retry_since.val)
    (hcnt0 : old.retrans.retransmissions.val =
      min (retransmissionTimeouts a tr (UInt32.ofNat old.send.una.val)) U8.max) :
    ordinaryRtoStallSince a (tr ++ [.sent x m]) (UInt32.ofNat row'.send.una.val) =
      some row'.retrans.retry_since.val ∧
    row'.retrans.retransmissions.val = min
      (retransmissionTimeouts a (tr ++ [.sent x m]) (UInt32.ofNat row'.send.una.val)) U8.max :=
  armed_retry_readback_after_send old row' a tr x m hcore.send_una_eq
    hclk_kept hcnt_kept holdest hclk0 hcnt0

/-- **Domain B — Physical wire stall clock (`#576`):** `alive.Conn.idle_sent` writes
`outstanding_since := now` on the first occupied wire send (`(0 < text ∨ syn_fin ≠ 0) ∧
send.max = send.una`), matching physical `stalledSince a (tr ++ [.sent x m]) = some now.val`
even when `first_handoff = .Deferred` had an earlier deferral origin time. -/
theorem emit_row_physical_idle_sent {B E Message : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row after : conn.Conn B E) (pl : output.Plan) (now : U64)
    (a : Agreed) (tr : List (Entry Message)) (x : Tx) (m : SendMore)
    (hidle_run : alive.Conn.idle_sent bR bM eR eM row pl now = ok after)
    (hocc_plan : 0 < pl.text.val ∨ (pl.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8)
    (hempty_flight : row.incarnation.send.max = row.incarnation.send.una)
    (hxt : x.t = now.val)
    (hnoStall : stalledSince a tr (UInt32.ofNat row.incarnation.send.una.val) = none)
    (hstream : streamSend a (proj tr) x.seg = true)
    (hocc_seg : TcpProtoSpec.occupies x.seg (UInt32.ofNat row.incarnation.send.una.val) = true) :
    after.incarnation.outstanding_since = now ∧
    stalledSince a (tr ++ [.sent x m]) (UInt32.ofNat row.incarnation.send.una.val) =
      some after.incarnation.outstanding_since.val := by
  rw [TcpLayerTopTimersEmitSent.idle_sent_spec] at hidle_run
  obtain rfl := ok_inj hidle_run
  have hcond : (decide (0 < pl.text.val ∨ (pl.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8) &&
      decide (row.incarnation.send.max = row.incarnation.send.una)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hocc_plan, hempty_flight⟩
  have hout_eq : (if decide (0 < pl.text.val ∨ (pl.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8) &&
        decide (row.incarnation.send.max = row.incarnation.send.una)
      then now else row.incarnation.outstanding_since) = now := by
    rw [hcond]; rfl
  refine ⟨hout_eq, ?_⟩
  rw [hout_eq, ← hxt]
  unfold stalledSince at hnoStall ⊢
  rw [TcpLayerTopHandshakeUserTrace.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil, hnoStall]
  simp [hstream, hocc_seg]

end ClockDomains

/-! ## Section 5: Call-layer emit burst, `Kept`, `HostReads`, `SlotStep`, `OnTime`, and `timer_row_emit` -/

section HostBurstAndAssembly

/-- Host-log `Tagged` entry for the emitted wire segment. -/
def emitSentTag (pair : Lookup.Pair Address) (tx : Tx) (more : SendMore) : Tagged Msg :=
  ⟨some pair, none, .entry (.sent tx more)⟩

/-- Host-log `Tagged` entry for a post-send `TimerAuxEntry` (e.g. idle-restart `.congestion`
or `.cwndReduced`). -/
def emitAuxTag (pair : Lookup.Pair Address) (t : Nat) (k : TimerAuxEntry) : Tagged Msg :=
  ⟨some pair, none, .entry (k.toEntry t)⟩

/-- Full per-connection `Tagged` burst for a `Layer.emit` row send followed by optional
post-send `aux` entries. -/
def emitTags (pair : Lookup.Pair Address) (t : Nat) (tx : Tx) (more : SendMore)
    (aux : List TimerAuxEntry) : List (Tagged Msg) :=
  emitSentTag pair tx more :: aux.map (emitAuxTag pair t)

/-- Call-layer event list emitted by `Layer.emit` on slot `(at_, row)`. -/
def emitCallsEvs (nm : Nat) (pair : Lookup.Pair Address) (t : Nat) (tx : Tx) (more : SendMore)
    (aux : List TimerAuxEntry) : List (CallsEv Msg) :=
  (emitTags pair t tx more aux).map (fun tg => CallsEv.host (.conn nm tg))

private theorem toHostLog_emitCallsEvs (nm : Nat) (pair : Lookup.Pair Address) (t : Nat)
    (tx : Tx) (more : SendMore) (aux : List TimerAuxEntry) :
    toHostLog (emitCallsEvs nm pair t tx more aux) =
      (emitTags pair t tx more aux).map (HostEv.conn nm) := by
  unfold emitCallsEvs
  induction emitTags pair t tx more aux with
  | nil => rfl
  | cons tg rest ih => simp [toHostLog, ih]

private theorem emitAuxTag_silent (nm : Nat) (pair : Lookup.Pair Address) (t : Nat)
    (k : TimerAuxEntry) (hk : (∃ c, k = .congestion c) ∨ k = .cwndReduced) :
    (CallsEv.host (.conn nm (emitAuxTag pair t k))).below = [] ∧
    (CallsEv.host (.conn nm (emitAuxTag pair t k))).above = [] ∧
    (CallsEv.host (.conn nm (emitAuxTag pair t k))).up = [] ∧
    (CallsEv.host (.conn nm (emitAuxTag pair t k))).down = [] := by
  rcases hk with ⟨c, rfl⟩ | rfl <;> exact ⟨rfl, rfl, rfl, rfl⟩

private theorem emitCallsEvs_projections (nm : Nat) (pair : Lookup.Pair Address) (t : Nat)
    (tx : Tx) (more : SendMore) (aux : List TimerAuxEntry)
    (haux : ∀ k ∈ aux, (∃ c, k = .congestion c) ∨ k = .cwndReduced) (hxt : tx.t = t) :
    (emitCallsEvs nm pair t tx more aux).flatMap CallsEv.below = [] ∧
    (emitCallsEvs nm pair t tx more aux).flatMap CallsEv.above = [] ∧
    (emitCallsEvs nm pair t tx more aux).flatMap CallsEv.up = [] ∧
    (emitCallsEvs nm pair t tx more aux).flatMap CallsEv.down =
      [.conn pair.localSocket.address pair.remoteSocket.address
        (.segment tx.bytes tx.ect tx.dontFragment more)] ∧
    (∀ e ∈ emitCallsEvs nm pair t tx more aux, e.time = some t) ∧
    (∀ st, ∀ e ∈ emitCallsEvs nm pair t tx more aux, owedStep st e = some st) ∧
    (∀ prs, ∀ e ∈ emitCallsEvs nm pair t tx more aux, reportsStep prs e = some prs) ∧
    NoWireClose (toHostLog (emitCallsEvs nm pair t tx more aux)) ∧
    NoRttClearLog (toHostLog (emitCallsEvs nm pair t tx more aux)) := by
  have haux_b : (aux.map (fun k => CallsEv.host (.conn nm (emitAuxTag pair t k)))).flatMap CallsEv.below = [] := by
    rw [List.flatMap_eq_nil_iff]
    intro e he; obtain ⟨k, hk, rfl⟩ := List.mem_map.mp he
    exact (emitAuxTag_silent nm pair t k (haux k hk)).1
  have haux_a : (aux.map (fun k => CallsEv.host (.conn nm (emitAuxTag pair t k)))).flatMap CallsEv.above = [] := by
    rw [List.flatMap_eq_nil_iff]
    intro e he; obtain ⟨k, hk, rfl⟩ := List.mem_map.mp he
    exact (emitAuxTag_silent nm pair t k (haux k hk)).2.1
  have haux_u : (aux.map (fun k => CallsEv.host (.conn nm (emitAuxTag pair t k)))).flatMap CallsEv.up = [] := by
    rw [List.flatMap_eq_nil_iff]
    intro e he; obtain ⟨k, hk, rfl⟩ := List.mem_map.mp he
    exact (emitAuxTag_silent nm pair t k (haux k hk)).2.2.1
  have haux_d : (aux.map (fun k => CallsEv.host (.conn nm (emitAuxTag pair t k)))).flatMap CallsEv.down = [] := by
    rw [List.flatMap_eq_nil_iff]
    intro e he; obtain ⟨k, hk, rfl⟩ := List.mem_map.mp he
    exact (emitAuxTag_silent nm pair t k (haux k hk)).2.2.2
  have hmap_eq : emitCallsEvs nm pair t tx more aux =
      CallsEv.host (.conn nm (emitSentTag pair tx more)) ::
        aux.map (fun k => CallsEv.host (.conn nm (emitAuxTag pair t k))) := by
    simp [emitCallsEvs, emitTags, List.map_map]
  rw [hmap_eq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [List.flatMap_cons, haux_b]; rfl
  · rw [List.flatMap_cons, haux_a]; rfl
  · rw [List.flatMap_cons, haux_u]; rfl
  · rw [List.flatMap_cons, haux_d]; rfl
  · intro e he
    rcases List.mem_cons.mp he with rfl | hmem
    · simp [CallsEv.time, HostEv.time, emitSentTag, Ev.time, Entry.time, hxt]
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hmem
      rcases haux k hk with ⟨c, rfl⟩ | rfl <;> rfl
  · intro st e he
    rcases List.mem_cons.mp he with rfl | hmem
    · rfl
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hmem
      rcases haux k hk with ⟨c, rfl⟩ | rfl <;> rfl
  · intro prs e he
    rcases List.mem_cons.mp he with rfl | hmem
    · rfl
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hmem
      rcases haux k hk with ⟨c, rfl⟩ | rfl <;> rfl
  · rw [← hmap_eq, toHostLog_emitCallsEvs]
    intro n0 tg t0 hmem
    obtain ⟨tg0, htg0, hinj⟩ := List.mem_map.mp hmem
    obtain ⟨_, rfl⟩ := HostEv.conn.inj hinj
    rcases List.mem_cons.mp htg0 with rfl | hm
    · intro hc; cases hc
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hm
      rcases haux k hk with ⟨c, rfl⟩ | rfl <;> (intro hc; cases hc)
  · rw [← hmap_eq, toHostLog_emitCallsEvs]
    intro n0 tg t0 hmem
    obtain ⟨tg0, htg0, hinj⟩ := List.mem_map.mp hmem
    obtain ⟨_, rfl⟩ := HostEv.conn.inj hinj
    rcases List.mem_cons.mp htg0 with rfl | hm
    · intro hc; cases hc
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hm
      rcases haux k hk with ⟨c, rfl⟩ | rfl <;> (intro hc; cases hc)

/-- `ChangedPairs` when the updated row keeps `ends`, `bound`, `HasFourTuple`, and non-`Listen`
status (handling `after_fin_sent` transitions `.SynReceived`/`.Established` -> `.FinWait1` and
`.CloseWait` -> `.LastAck`). -/
theorem changedPairs_of_fourTuple {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {cs cs' : Nat → List (Inc Msg)}
    {l evs : List (CallsEv Msg)} {tq : Nat} {at_ : Usize}
    {row row' : conn.Conn Bf Rn} {init : List (Inc Msg)} {inc inc2 : Inc Msg}
    (H : SlotStep mem laws s s' cs cs' l evs tq at_ row row' init inc inc2)
    (hRows : RowsInv mem laws config key s cs l)
    (hcore : SentCorePreserved row row')
    (hft : HasFourTuple row.state) :
    ChangedPairs mem s' at_ row' where
  unique_tcb := fun j r2 hj hs2 _ hf2 => by
    rw [show row'.ends = row.ends from hcore.ends_eq]
    exact hRows.unique_tcb at_ j row r2 hj H.slot (slot_other_before H hj hs2) hft hf2
  unique_listen_left := fun _ _ _ _ hl1 _ _ =>
    absurd hl1 (hcore.ne_closed_listen hft).2
  unique_listen_right := fun _ _ _ _ _ hl2 _ =>
    absurd hl2 (hcore.ne_closed_listen hft).2

private theorem forall2_append {α β : Type} {R : α → β → Prop} {l₁ l₂ : List α} {r₁ r₂ : List β}
    (h1 : List.Forall₂ R l₁ r₁) (h2 : List.Forall₂ R l₂ r₂) :
    List.Forall₂ R (l₁ ++ l₂) (r₁ ++ r₂) := by
  induction h1 with
  | nil => exact h2
  | cons hr _ ih => exact List.Forall₂.cons hr ih

/-- `Kept` preservation across `emitCallsEvs`, appending `[.down (.unit rq octets)]` to `h`. -/
theorem kept_append_emit_burst {receiveBytes : Usize} {key : Std.Array U8 32#usize}
    {l : List (CallsEv Msg)} {h : List LayerEv}
    {nm : Nat} {pair : Lookup.Pair Address} {t : Nat} {tx : Tx} {more : SendMore}
    {aux : List TimerAuxEntry} {cs' : Nat → List (Inc Msg)}
    {rq : fictionet_interface_datagrams.IpSend U32 Unit} {octets : List U8}
    (hKept : Kept (tcpHostForm receiveBytes key) tcpReading l h)
    (haux : ∀ k ∈ aux, (∃ c, k = .congestion c) ∨ k = .cwndReduced)
    (hxt : tx.t = t)
    (hR' : HostReads (tcpLocalConfigOf receiveBytes) key 0 tcpEndpointConfig
      (toHostLog (l ++ emitCallsEvs nm pair t tx more aux)) cs')
    (hrd : tcpReading.down (.unit rq octets)
      (.conn pair.localSocket.address pair.remoteSocket.address
        (.segment tx.bytes tx.ect tx.dontFragment more)))
    (howed : ∃ ost', owedState (l ++ emitCallsEvs nm pair t tx more aux) = some ost')
    (hprs : ∃ prs', pendingReports (l ++ emitCallsEvs nm pair t tx more aux) = some prs')
    (hnd : NonDecreasing (l ++ emitCallsEvs nm pair t tx more aux)) :
    Kept (tcpHostForm receiveBytes key) tcpReading
      (l ++ emitCallsEvs nm pair t tx more aux) (h ++ [.down (.unit rq octets)]) := by
  obtain ⟨hb_nil, ha_nil, hu_nil, hd_one, _, _, _, _⟩ :=
    emitCallsEvs_projections nm pair t tx more aux haux hxt
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨⟨cs', hR'⟩, howed, hprs, hnd, ?_,
      TcpLayerTopRecoverable.hostChallengeThrottleOk_without_host_limit rfl⟩
    apply unmatchedIcmpOk_append hKept.allowed.2.2.2.2.1
    intro event memEv t0 fb eq
    rw [eq] at memEv
    unfold emitCallsEvs at memEv
    obtain ⟨_, _, hcontra⟩ := List.mem_map.mp memEv
    cases hcontra
  · change (l ++ emitCallsEvs nm pair t tx more aux).flatMap CallsEv.below =
      tookBelow tcpReading [] (h ++ [.down (.unit rq octets)])
    rw [List.flatMap_append, hb_nil, List.append_nil, tookBelow_append]
    change l.flatMap CallsEv.below = tookBelow tcpReading [] h ++ ([] ++ [])
    rw [List.append_nil, List.append_nil]
    exact hKept.below
  · change (l ++ emitCallsEvs nm pair t tx more aux).flatMap CallsEv.above =
      tookAbove tcpReading [] (h ++ [.down (.unit rq octets)])
    rw [List.flatMap_append, ha_nil, List.append_nil, tookAbove_append]
    change l.flatMap CallsEv.above = tookAbove tcpReading [] h ++ ([] ++ [])
    rw [List.append_nil, List.append_nil]
    exact hKept.above
  · change List.Forall₂ tcpReading.up (ups (h ++ [.down (.unit rq octets)]))
      ((l ++ emitCallsEvs nm pair t tx more aux).flatMap CallsEv.up)
    rw [ups_append, List.flatMap_append, hu_nil, List.append_nil]
    have hu_down : ups ([.down (.unit rq octets)] : List LayerEv) = [] := rfl
    rw [hu_down, List.append_nil]
    exact hKept.up
  · change List.Forall₂ tcpReading.down (downs (h ++ [.down (.unit rq octets)]))
      ((l ++ emitCallsEvs nm pair t tx more aux).flatMap CallsEv.down)
    rw [downs_append, List.flatMap_append, hd_one]
    simp only [downs_cons, asDown_down, Option.toList_some, List.singleton_append, List.append_nil]
    exact forall2_append hKept.down (List.Forall₂.cons hrd List.Forall₂.nil)

/-- Fold `endpointTraceUntimed_and_noPending_snoc_aux` across a post-send `aux` list
starting from `tr₁ = tr ++ [.sent tx more]` (where `NotInRxOrLossReaction tr₁` holds
automatically because `(Entry.sent tx more).isReaction = false`). -/
def AuxTraceChainOk {Secret M : Type} (cfgOf : Secret → LocalConfig) (secret : Secret)
    (net : Network) (cfg : EndpointConfig) (a : Agreed) :
    List (Entry M) → Nat → List TimerAuxEntry → Prop
  | _, _, [] => True
  | tr, t, k :: ks =>
      ValidTraceUntimed cfgOf secret net 0 a (proj (tr ++ [k.toEntry t])) ∧
      TimerAuxCond net cfg a tr t k ∧
      (match k with
       | .congestion c => CongestionRecordOk (cfgOf secret) net a tr c
       | _ => True) ∧
      AuxTraceChainOk cfgOf secret net cfg a (tr ++ [k.toEntry t]) t ks

private theorem notInRxOrLossReaction_snoc_sent {M : Type} (tr : List (Entry M)) (x : Tx) (m : SendMore) :
    NotInRxOrLossReaction (tr ++ [Entry.sent x m]) :=
  notInRxOrLossReaction_snoc_barrier tr (.sent x m) rfl
    (fun _ _ h => by cases h) (fun _ _ h => by cases h)

private theorem endpointTrace_snoc_aux_list {Secret M : Type}
    (cfgOf : Secret → LocalConfig) (secret : Secret) (net : Network) (cfg : EndpointConfig)
    (a : Agreed) (reopened : Bool) (t : Nat) :
    ∀ (tr : List (Entry M)) (aux : List TimerAuxEntry),
      EndpointTraceUntimed cfgOf secret net 0 cfg a tr reopened →
      NoPendingEndpointObligations cfg a tr reopened →
      NotInRxOrLossReaction tr →
      (∀ y ∈ tr, y.time ≤ t) →
      AuxTraceChainOk cfgOf secret net cfg a tr t aux →
      EndpointTraceUntimed cfgOf secret net 0 cfg a
        (tr ++ aux.map (TimerAuxEntry.toEntry t)) reopened ∧
      NoPendingEndpointObligations cfg a
        (tr ++ aux.map (TimerAuxEntry.toEntry t)) reopened
  | tr, [], htr, hno, _, _, _ => by simpa using ⟨htr, hno⟩
  | tr, k :: ks, htr, hno, hbar, ht, ⟨hvu, hcond, hrec, hrest⟩ => by
    obtain ⟨htr1, hno1, hbar1⟩ := endpointTraceUntimed_and_noPending_snoc_aux
      cfgOf secret net 0 cfg a tr reopened t k htr hno ht (fun _ => hbar) hvu hcond hrec
    have ht1 : ∀ y ∈ tr ++ [k.toEntry t], y.time ≤ t := by
      intro y hy
      rcases List.mem_append.mp hy with hy0 | hy1
      · exact ht y hy0
      · obtain rfl := List.mem_singleton.mp hy1
        cases k <;> exact le_refl t
    have htail := endpointTrace_snoc_aux_list cfgOf secret net cfg a reopened t
      (tr ++ [k.toEntry t]) ks htr1 hno1 hbar1 ht1 hrest
    simpa only [List.map_cons, List.append_assoc, List.singleton_append] using htail

private theorem activeOpen_of_open_not_listens_local (l : List (Ev Msg))
    (hany : (entries l).any Entry.openCall = true) (hnl : listens l = false) :
    activeOpen l = true := by
  unfold activeOpen
  unfold listens at hnl
  generalize entries l = tr at hany hnl ⊢
  unfold lastCall at hnl ⊢
  induction tr using List.reverseRecOn with
  | nil => simp at hany
  | append_singleton tr e ih =>
    rw [List.reverse_append, List.reverse_singleton, List.singleton_append, List.filterMap_cons] at hnl ⊢
    cases e with
    | user t c =>
      cases c with
      | openActive la rb rt => rfl
      | openPassive la => simp at hnl
      | _ =>
        simp only [List.any_append, List.any_cons, List.any_nil, Entry.openCall, Bool.or_false] at hany
        exact ih hany hnl
    | _ =>
      simp only [List.any_append, List.any_cons, List.any_nil, Entry.openCall, Bool.or_false] at hany
      exact ih hany hnl

theorem not_reopened_of_early_phase {Secret Message : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {log : List (Tagged Message)} {zs : List (Inc Message)} {k : Nat} {inc : Inc Message}
    (reads : RecReads cfgOf secret tolPpm cfg log zs) (atInc : zs[k]? = some inc)
    (early : phase inc.agreed inc.proto = .start ∨ phase inc.agreed inc.proto = .synSent) :
    inc.start.isReopened = false := by
  have noPeer : peerSyn inc.proto = none := by
    cases peer : peerSyn inc.proto with
    | none => rfl
    | some y =>
      have phaseAfter : phase inc.agreed inc.proto = .synReceived ∨
          phase inc.agreed inc.proto = .synchronized := by
        unfold phase
        simp only [peer, Option.isSome_some, Bool.true_and, ↓reduceIte]
        split <;> simp
      rcases phaseAfter with ha | ha <;> rw [ha] at early <;> simp at early
  cases hs : inc.start with
  | reopened =>
    exfalso
    cases k with
    | zero => rw [(Uniq.first_of_recReads reads atInc).1] at hs; cases hs
    | succ j =>
      have inside := (List.getElem?_eq_some_iff.mp atInc).1
      have atPrev : zs[j]? = some zs[j] := List.getElem?_eq_getElem (by omega)
      obtain ⟨_, ⟨_, _, carried⟩, _, _⟩ :=
        Uniq.follows_at none zs j zs[j] inc reads.2.1 atPrev atInc
      rw [hs] at carried
      obtain ⟨_, y, m, _, action, carried⟩ := carried
      have proto : inc.proto = [.received y] ++ proj (entries inc.own) := by
        change proj (entries (inc.carried ++ inc.own)) = _
        rw [carried, Uniq.entries_append, Uniq.proj_append, reopenCarried_proj]
      obtain ⟨net, _, _, trace⟩ := reads.2.2.2.2.2.2.2.2 inc (List.mem_of_getElem? atInc)
      have valid : ValidTraceUntimed cfgOf secret net tolPpm inc.agreed inc.proto :=
        trace.2.2.2.2.1
      rw [proto] at valid
      have event := valid.2.2.2.2.2.2.2.2.2.2 ([], .received y)
        (Uniq.mem_withPrefix_split [] _ _)
      have recv : RecvOk net (cfgOf secret) inc.agreed [] y := event.2.2.2.2.2.2
      have ok := recv.2.2.2.2.2.2.2.1
      split at ok
      · rw [action] at ok; cases ok
      · have syn : y.seg.isSyn = true := by
          unfold ActionOk at ok
          have start : phase inc.agreed [] = .start := rfl
          rw [start] at ok
          cases hs0 : y.seg.header.flags.syn
          · cases ha0 : y.seg.header.flags.ack <;> cases hr0 : y.seg.header.flags.rst <;>
              simp [hs0, ha0, hr0, action] at ok
          · exact hs0
        have peer : (peerSyn inc.proto).isSome = true := by
          rw [proto]
          apply Uniq.peerSyn_isSome_mono
          simp [peerSyn, rxs, Event.rx?, syn, action]
        rw [noPeer] at peer
        cases peer
  | resumed b =>
    obtain ⟨_, _, p, _, _, _, _, proto, _, peer, _⟩ := Uniq.resumed_shape reads atInc hs
    have found := Uniq.peerSyn_isSome_mono p (Uniq.pevs inc) peer
    rw [← proto, noPeer] at found
    cases found
  | _ => rfl


/-- An emitted initial SYN belongs to the active OPEN of the selected row. -/
theorem openedActively_of_initial_send {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat}
    {log : List (Tagged Msg)} {zs : List (Inc Msg)} {k : Nat} {net : Network} {tx : Tx} {more : SendMore}
    (matched : RowMatchesInc lwB lwE l nm row inc) (live : HasFourTuple row.state)
    (reads : RecReads cfgOf secret tolPpm tcpEndpointConfig log zs) (atInc : zs[k]? = some inc)
    (valid : ValidTraceUntimed cfgOf secret net tolPpm inc.agreed (proj (entries inc.log ++ [.sent tx more])))
    (initial : tx.seg.isInitialSyn = true) :
    openedActively (entries inc.log) = true := by
  have validSent : ValidTraceUntimed cfgOf secret net tolPpm inc.agreed (inc.proto ++ [.sent tx]) := by
    rwa [Uniq.proj_append, show proj [Entry.sent tx more] = [.sent tx] from rfl] at valid
  have send : SendOk net (cfgOf secret) inc.agreed inc.proto tx :=
    (validSent.2.2.2.2.2.2.2.2.2.2 (inc.proto, .sent tx) (Uniq.mem_withPrefix_split _ _ [])).2.2.2.2.2.2
  have flags : tx.seg.header.flags.syn = true ∧ tx.seg.header.flags.ack = false := by
    simpa [Segment.isInitialSyn] using initial
  have early := send.2.1.2.2.2.2.1 flags.1 flags.2
  have state : row.state = .SynSent := by
    rw [matched.phase_eq] at early
    cases hs : row.state with
    | SynSent => rfl
    | Closed => simp [HasFourTuple, hs] at live
    | Listen => simp [HasFourTuple, hs] at live
    | _ => simp [rowPhase, hs] at early
  have notReopened := not_reopened_of_early_phase reads atInc early
  have openCall : (entries inc.log).any Entry.openCall = true := by
    have alive := (matched.live_sync live).1
    simp only [connectionLive, notReopened, Bool.false_and, Bool.or_false, Bool.and_eq_true] at alive
    exact alive.1
  exact activeOpen_of_open_not_listens_local inc.log openCall ((matched.live_sync live).2 state)


#print axioms openedActively_of_initial_send

private theorem mem_stateOf_tcbs_eq_pair (init : List (Inc Msg)) (d : Inc Msg)
    (aw : Option (Lookup.Awaits Address)) {p : Lookup.Pair Address}
    (hp : p ∈ (stateOf (init ++ [d]) (TcpLayerTopRecoverable.total init + d.own.length) aw).tcbs) :
    p = d.pair := by
  unfold stateOf at hp
  rw [TcpLayerTopRecoverable.current_last d init] at hp
  dsimp only at hp
  split at hp
  · simp at hp
  · split at hp
    · split at hp
      · cases aw <;> simp at hp
      · split at hp
        · simpa using hp
        · simp at hp
    · simpa using hp

private theorem pair_mem_stateOf_tcbs_of_fourTuple {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (init : List (Inc Msg)) (aw : Option (Lookup.Awaits Address))
    (hrm : RowMatchesInc lwB lwE l nm row inc) (hft : HasFourTuple row.state) :
    inc.pair ∈ (stateOf (init ++ [inc]) (TcpLayerTopRecoverable.total init + inc.own.length) aw).tcbs := by
  unfold stateOf
  rw [TcpLayerTopRecoverable.current_last inc init]
  dsimp only
  have hlog : inc.carried ++ inc.own = inc.log := rfl
  have hpr : proj (entries (inc.carried ++ inc.own)) = inc.proto := rfl
  rw [hpr, hrm.not_ended]
  by_cases hph : phase inc.agreed inc.proto = .start
  · have hst : row.state = .SynSent := by
      have h1 : rowPhase row = .start := hrm.phase_eq.symm.trans hph
      unfold rowPhase at h1
      cases hst : row.state with
      | SynSent => rfl
      | Closed => simp [HasFourTuple, hst] at hft
      | Listen => simp [HasFourTuple, hst] at hft
      | _ => rw [hst] at h1; simp at h1
    have hnl : listens inc.log = false := (hrm.live_sync hft).2 hst
    have hlive := (hrm.live_sync hft).1
    have hph' : phase inc.agreed (proj (entries inc.log)) = .start := hph
    have hany : (entries inc.log).any Entry.openCall = true := by
      unfold connectionLive at hlive
      simp only [hph', bne_self_eq_false, Bool.and_false, Bool.or_false, Bool.and_eq_true] at hlive
      exact hlive.1
    have hao := activeOpen_of_open_not_listens_local inc.log hany hnl
    rw [hlog]
    simp [hph, hnl, hao]
  · simp [hph]

/-- Factored per-row semantic and frame obligations for `timer_row_emit` over bare `TcpTopRel`
(`#576` & `#584`):
* `valid_sent`: `ValidTraceUntimed` for `inc.proto ++ [.sent tx]` (`SendOk`, port/timestamp/ISN);
* `sent_obl`: `SentEndpointObl` for `Entry.sent tx more` (`#583`/`#584` modularized around
  `rtoZwp` / side-record `RowRecovery`/`RowPathCong`/`RowSackCong`);
* `syn_ack_ts`: passive `<SYN,ACK>` timestamp option consistency when `tx.seg.isSynAck`;
* `aux` & `aux_ok`: optional post-send `TimerAuxEntry` burst (e.g. `sent_idle_restart`
  `.congestion` and `.cwndReduced`) with `AuxTraceChainOk` and non-report/non-deferred tags;
* `kept_obs` & `touched_holds`: `TcpLayerTopFrame.rowMatchesInc_frame` delta obligations on
  `emitChangedParts` (zero 61-field constructors; isolates `#576`'s `DeferredStallSync` on
  `Fld.retrans_sync` when `old.retrans.first_handoff = .Deferred`);
* `changed_rows`, `changed_nb`, `changed_due`: single-slot frame clauses for `rowsInv_after`,
  `notBefore_after`, and `due_after`. -/
structure RowEmitInputs {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (config : memory.Config) (key : Std.Array U8 32#usize) : Prop where
  step_of_prepared :
    ∀ {s' s'' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
      {l : List (CallsEv Msg)} {at_ : Usize}
      {row row' : conn.Conn Bf Rn} {init : List (Inc Msg)} {inc : Inc Msg}
      {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
      {out out' : Slice U8} {seg : TcpProtoSpec.Segment},
      let nm := slotRecordId at_ row
      let net := rowNet row.ends.network
      let t := s'.clock.val
      let more := rowSendMore row inc.pair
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
      ∃ (loc : SendLocal) (aux : List TimerAuxEntry) (keptObs : List Obs),
        let tx : Tx :=
          { t := t
            seg := seg
            bytes := tcpOcts out'.val
            ect := ((hd.requested.tos.val % 4 == 2) || (hd.requested.tos.val % 4 == 1))
            dontFragment := true
            loc := loc
            isnChosenAt := emitIsnChosenAt row seg }
        let evs := emitCallsEvs nm inc.pair t tx more aux
        let sfx : List (Ev Msg) :=
          .entry (.sent tx more) :: aux.map (fun k => .entry (k.toEntry t))
        let inc2 := Inc.appendOwn inc sfx
        let cs' := TcpLayerTopTimersTickReads.csAppend cs nm init inc sfx
        tx.seg.header.srcPort = inc.pair.localSocket.port ∧
        tx.seg.header.dstPort = inc.pair.remoteSocket.port ∧
        tx.seg.header.flags.rst = false ∧
        (∀ k ∈ aux, (∃ c, k = .congestion c) ∨ k = .cwndReduced) ∧
        ValidTraceUntimed (tcpLocalConfigOf config.receive_bytes) key net 0 inc.agreed
          (proj (entries inc.log ++ [Entry.sent tx more])) ∧
        SentEndpointObl net (tcpLocalConfigOf config.receive_bytes key) tcpEndpointConfig
          inc.agreed (entries inc.log) tx more inc.start.isReopened ∧
        (tx.seg.isSynAck = true → !(ourSyns inc.proto).any (·.isInitialSyn) = true →
          ∀ syn, peerInitialSyn inc.proto = some syn →
            (!tx.seg.tsValues.isEmpty) =
              (match (txs inc.proto).find? (fun u => u.seg.isSynAck) with
               | some first => !first.seg.tsValues.isEmpty
               | none => passiveSynOffer inc.agreed (entries inc.log) inc.start.isReopened &&
                   !syn.tsValues.isEmpty)) ∧
        AuxTraceChainOk (tcpLocalConfigOf config.receive_bytes) key net tcpEndpointConfig
          inc.agreed (entries inc.log ++ [Entry.sent tx more]) t aux ∧
        IncReopens (tcpLocalConfigOf config.receive_bytes) key 0 (init ++ [inc2]) ∧
        (∀ o ∈ keptObs, o.Kept nm l inc (l ++ evs) sfx) ∧
        (∀ f : Fld, f.Touched emitChangedParts keptObs = true →
          f.holds (bufLaw laws) (runsLaw laws) (l ++ evs) nm row' inc2) ∧
        (RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ evs) nm row' inc2 →
          ChangedRows mem laws config key s'' cs' (l ++ evs) at_ row' inc2 ∧
          ChangedNotBefore mem laws s'' cs' (l ++ evs) at_ row' inc2 ∧
          ChangedDue mem laws s'' cs' (l ++ evs) at_ row' inc2)

private theorem extendMany_eq_appendOwn (c : Inc Msg) (sfx : List (Ev Msg)) :
    TcpLayerTopTimersTickReads.extendMany c sfx = Inc.appendOwn c sfx := by
  cases c; rfl

private theorem entries_append_local (xs ys : List (Ev Msg)) :
    entries (xs ++ ys) = entries xs ++ entries ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [entries, ih]

private theorem entries_map_toEntry (t : Nat) (aux : List TimerAuxEntry) :
    entries (aux.map (fun k => Ev.entry (Message := Msg) (k.toEntry t))) =
      aux.map (TimerAuxEntry.toEntry (M := Msg) t) := by
  induction aux with
  | nil => rfl
  | cons k ks ih => simp [entries, ih]

private theorem entries_appendOwn_emit (inc : Inc Msg) (t : Nat) (tx : Tx) (more : SendMore)
    (aux : List TimerAuxEntry) :
    entries (Inc.appendOwn inc (.entry (.sent tx more) :: aux.map (fun k => .entry (k.toEntry t)))).log =
      (entries inc.log ++ [Entry.sent tx more]) ++ aux.map (TimerAuxEntry.toEntry t) := by
  rw [appendOwn_log, entries_append_local]
  simp only [entries, entries_map_toEntry, List.append_assoc, List.singleton_append]

private theorem proto_appendOwn_emit (t : Nat) (tx : Tx)
    (aux : List TimerAuxEntry)
    (haux : ∀ k ∈ aux, (∃ c, k = .congestion c) ∨ k = .cwndReduced)
    (hxt : tx.t = t) :
    ∀ e ∈ Event.sent tx :: (aux.map (TimerAuxEntry.toEntry (M := Msg) t)).filterMap Entry.event?,
      (∀ rx, e ≠ Event.received rx) ∧ e.time = t := by
  intro e he
  rcases List.mem_cons.mp he with rfl | hmem
  · exact ⟨fun _ hc => (by cases hc), hxt⟩
  · obtain ⟨en, hen, hev⟩ := List.mem_filterMap.mp hmem
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hen
    rcases haux k hk with ⟨c, rfl⟩ | rfl
    · simp [TimerAuxEntry.toEntry, Entry.event?] at hev
    · simp only [TimerAuxEntry.toEntry, Entry.event?, Option.some.injEq] at hev
      subst hev
      exact ⟨fun _ hc => (by cases hc), rfl⟩

/-- Top-level `timerRowEmit` discharge (`TcpLayerTopAssemblyDischarges:677-690`), proved from
the concrete `prepare` + `emit` execution, wire segment decoding, frame theorems
(`rowMatchesInc_frame`, `rowsInv_after`, `notBefore_after`, `due_after`), and `RowEmitInputs`. -/
theorem timer_row_emit {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    (inputs : RowEmitInputs mem laws config key)
    {s s' : Tcp M Bf Rn Rw Ow} {l es : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit))
    (at_ : Usize)
    (rel : TcpTopRel mem laws config key s l h)
    (prep : (tcpTakes mem).LayerInst.prepare s now = ok (some hd, s'))
    (selected : s'.prepared = .Row at_)
    (rel' : TcpTopRel mem laws config key s' (l ++ es) h)
    (out : Slice U8) (hout : out.length = hd.len.val) :
    let m := tcpTakes mem
    let r := tcpHostForm config.receive_bytes key
    ∃ s'' out' es', m.LayerInst.emit s' now out = ok (s'', out') ∧ out'.length = hd.len.val ∧
      TcpTopRel mem laws config key s'' (l ++ es ++ es') (h ++ [.down (.unit hd.requested out'.val)]) ∧
      r.At (r.clock (l ++ es) now) es' ∧
      OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now) := by
  obtain ⟨row0, hslot0, ready0, hfinOk0, hspan0, _, heff_eq, hrow_now0, _⟩ :=
    prepare_row_origin_spec now hd at_ rel prep selected rel'
  obtain ⟨s'', out', row, row', hemit, hout'_len, hslot, hslot'', hcnt_eq, hother_eq,
    hwr, hsent, hcore, hs''_clk, hs''_key, hs''_owed, hs''_os, hs''_ol, hs''_dm, hs''_da,
    hs''_ro, hs''_ao, _, hs''_turn⟩ :=
    emit_row_exec_spec now hd at_ out rel prep selected rel' hout
  have ⟨_, _, _, hr0_at⟩ := hslot0
  have ⟨_, _, _, hr_at⟩ := hslot
  have ⟨_, _, _, hr''_at⟩ := hslot''
  have hrow0_eq : row0 = row := Option.some.inj (ok_inj (hr0_at.symm.trans hr_at))
  subst row0
  obtain ⟨cs, hR, hRows, hNB, hDue⟩ := rel'.witness
  set nm := slotRecordId at_ row
  -- Extract active incarnation `inc` for `(at_, row)` from `RowsInv.slot_wf`.
  have hwf_ft := (hRows.slot_wf at_ row hslot).connected ready0.live
  obtain ⟨inc, hlast_inc, hrm0, _⟩ := hwf_ft.matched
  obtain ⟨init, hcs_nm⟩ := List.getLast?_eq_some_iff.mp hlast_inc
  have hpair_eq : endsToPair row.ends = inc.pair := hrm0.pair_eq ready0.live
  -- Decode the emitted wire segment and verify `tcpReading.down`.
  obtain ⟨seg, hencs, _, hseq, hack, hdlen, hsyn, hfin, hrd_down⟩ :=
    emit_row_wire_spec now hd at_ row inc.pair out out' rel prep selected rel' hslot
      hpair_eq hout'_len hwr
  -- Instantiate `RowEmitInputs`.
  obtain ⟨loc, aux, keptObs, hsrcPort, hdstPort, hno_rst, haux_kinds, hvu_sent, hsent_obl,
    hsyn_ack_ts, haux_chain, hreopens, hkept_obs, htouched, hpost_clauses⟩ :=
    inputs.step_of_prepared hR hRows hNB hDue hslot hslot'' hcnt_eq hother_eq hs''_clk
      hs''_ro hs''_ao ready0 hfinOk0 hspan0 hrow_now0 hwr hsent hcore hcs_nm hrm0
      hencs hseq hack hdlen hsyn hfin ⟨_, rel'⟩ ⟨_, _, prep⟩ selected
  set t := s'.clock.val
  set more := rowSendMore row inc.pair
  let tx : Tx :=
    { t := t
      seg := seg
      bytes := tcpOcts out'.val
      ect := ((hd.requested.tos.val % 4 == 2) || (hd.requested.tos.val % 4 == 1))
      dontFragment := true
      loc := loc
      isnChosenAt := emitIsnChosenAt row seg }
  set evs := emitCallsEvs nm inc.pair t tx more aux
  set sfx : List (Ev Msg) := .entry (.sent tx more) :: aux.map (fun k => .entry (k.toEntry t))
  set inc2 := Inc.appendOwn inc sfx
  set cs' := TcpLayerTopTimersTickReads.csAppend cs nm init inc sfx
  -- Prove `RowMatchesInc` via `TcpLayerTopFrame.rowMatchesInc_frame` (ZERO 61-field constructor!).
  have hrm' : RowMatchesInc (bufLaw laws) (runsLaw laws) ((l ++ es) ++ evs) nm row' inc2 :=
    rowMatchesInc_frame hrm0 (rowBounds_of_rowsInv hRows hslot) emitChangedParts
      hcore.same_untouched keptObs hkept_obs htouched
  obtain ⟨hC_rows, hC_nb, hC_due⟩ := hpost_clauses hrm'
  -- Prove `HostReads` on `toHostLog ((l ++ es) ++ evs)` via `hostReads_append_entries`.
  have hci := rel'.clock_inv
  have hq := rel'.host_queue
  have hsfx_map : (emitTags inc.pair t tx more aux).map (·.ev) = sfx := by
    simp [emitTags, emitSentTag, emitAuxTag, sfx, List.map_map]
  have hinc_mem : inc ∈ cs nm := by rw [hcs_nm]; simp
  obtain ⟨net0, hnet0, hown0, htr0⟩ := (hR.1 nm hrm0.in_names).2.2.2.2.2.2.2.2 inc hinc_mem
  have hnet_eq : net0 = rowNet row.ends.network := by
    rw [← hpair_eq] at hnet0
    cases hn : row.ends.network <;> simp [endsToPair, tcpToAddr, network, rowNet, hn] at hnet0 ⊢ <;>
      exact hnet0.symm
  subst net0
  have hent_time : ∀ y ∈ entries inc.log, y.time ≤ t :=
    TcpLayerTopRecoverable.entries_time_le_of_hostReads hR hci.host_time_le hrm0.in_names inc hinc_mem
  obtain ⟨htr_sent, hno_sent⟩ := endpointTraceUntimed_and_noPending_snoc_sent
    (tcpLocalConfigOf config.receive_bytes) key (rowNet row.ends.network) 0 tcpEndpointConfig
    inc.agreed (entries inc.log) inc.start.isReopened tx more htr0 hrm0.no_pending_obl hent_time
    (fun hr => by rw [hno_rst] at hr; cases hr) hrm0.not_ended hrm0.no_abort_call
    hvu_sent hsent_obl hsyn_ack_ts
    (by
      have read := hR.1 nm hrm0.in_names
      rw [hcs_nm] at read
      exact openedActively_of_initial_send hrm0 ready0.live read
        (show (init ++ [inc])[init.length]? = some inc by simp) hvu_sent)
  have ht_sent : ∀ y ∈ entries inc.log ++ [Entry.sent tx more], y.time ≤ t := by
    intro y hy
    rcases List.mem_append.mp hy with hy0 | hy1
    · exact hent_time y hy0
    · obtain rfl := List.mem_singleton.mp hy1
      exact le_refl t
  obtain ⟨htr_final, _⟩ := endpointTrace_snoc_aux_list
    (tcpLocalConfigOf config.receive_bytes) key (rowNet row.ends.network) tcpEndpointConfig
    inc.agreed inc.start.isReopened t (entries inc.log ++ [Entry.sent tx more]) aux
    htr_sent hno_sent (notInRxOrLossReaction_snoc_sent _ _ _) ht_sent haux_chain
  have hinc2_ok : inc2.Ok (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig := by
    refine ⟨rowNet row.ends.network, hnet0, fun ev0 hev0 => ?_, ?_⟩
    · have hown_eq : inc2.own = inc.own ++ sfx := by cases inc; rfl
      rw [hown_eq, List.mem_append] at hev0
      rcases hev0 with h1 | h2
      · exact hown0 ev0 h1
      · rcases List.mem_cons.mp h2 with rfl | hm
        · trivial
        · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hm
          rcases haux_kinds k hk with ⟨c, rfl⟩ | rfl <;> trivial
    · rw [entries_appendOwn_emit]
      exact htr_final
  have hR' : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (toHostLog ((l ++ es) ++ evs)) cs' := by
    rw [toHostLog_append, toHostLog_emitCallsEvs]
    have htags_time : ∀ x ∈ emitTags inc.pair t tx more aux, x.ev.time = some t := by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hm
      · rfl
      · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hm
        rcases haux_kinds k hk with ⟨c, rfl⟩ | rfl <;> rfl
    have htags_pair : ∀ x ∈ emitTags inc.pair t tx more aux, TagOk inc.pair x := by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hm
      · unfold TagOk Fits
        refine ⟨fun q hq => Option.some.inj hq.symm, fun _ => rfl, fun lp rp la h0 => ?_,
          by simp [emitSentTag, Ev.openCall, OpensOk]⟩
        simp only [emitSentTag, Ev.ends, Option.some.injEq, Prod.mk.injEq] at h0
        obtain ⟨rfl, rfl, rfl⟩ := h0
        exact ⟨hsrcPort, hdstPort, rfl⟩
      · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hm
        rcases haux_kinds k hk with ⟨c, rfl⟩ | rfl <;>
          exact ⟨fun q hq => Option.some.inj hq.symm, fun _ => rfl,
            fun lp rp la h0 => by simp [emitAuxTag, TimerAuxEntry.toEntry, Ev.ends] at h0,
            by simp [emitAuxTag, TimerAuxEntry.toEntry, Ev.openCall, OpensOk]⟩
    have htags_open : ∀ x ∈ emitTags inc.pair t tx more aux, x.ev.openCall = none := by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hm
      · rfl
      · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hm
        rcases haux_kinds k hk with ⟨c, rfl⟩ | rfl <;> rfl
    have htags_evok : ∀ x ∈ emitTags inc.pair t tx more aux,
        ∀ (cs₀ : Nat → List (Inc Msg)) P, EvOk cs₀ P (HostEv.conn nm x) := by
      intro x hx _ _
      rcases List.mem_cons.mp hx with rfl | hm
      · simp [EvOk, emitSentTag]
      · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hm
        rcases haux_kinds k hk with ⟨c, rfl⟩ | rfl <;> simp [EvOk, emitAuxTag, TimerAuxEntry.toEntry]
    have hext_eq : TcpLayerTopTimersTickReads.extendMany inc ((emitTags inc.pair t tx more aux).map (·.ev)) = inc2 := by
      rw [hsfx_map, extendMany_eq_appendOwn]
    have hnot_ended2 : ended inc2.toConn.proto = false := hrm'.not_ended
    have hhr := TcpLayerTopTimersTickReads.hostReads_append_entries hR hrm0.in_names hcs_nm
      (emitTags inc.pair t tx more aux) hci.host_time_le htags_time htags_pair htags_open htags_evok
      (fun hend => by rw [hext_eq, hnot_ended2] at hend; cases hend)
      (by
        intro ys _ _ p hp
        have hlen_ys : TcpLayerTopRecoverable.total init + inc.own.length + ys.length =
            TcpLayerTopRecoverable.total init +
              (TcpLayerTopTimersTickReads.extendMany inc (ys.map (·.ev))).own.length := by
          rw [TcpLayerTopTimersTickReads.extendMany_own_length, List.length_map, Nat.add_assoc]
        rw [hlen_ys] at hp
        have hp_eq : p = inc.pair :=
          mem_stateOf_tcbs_eq_pair init (TcpLayerTopTimersTickReads.extendMany inc (ys.map (·.ev))) _ hp
        subst p
        exact pair_mem_stateOf_tcbs_of_fourTuple init _ hrm0 ready0.live)
      (by rw [hext_eq]; exact hinc2_ok)
      (by rw [hext_eq]; exact hreopens)
    simpa only [hsfx_map] using hhr
  -- Build `SlotStep` for `(at_, row)` -> `(at_, row')`.
  obtain ⟨_, _, _, _, hevs_time, hevs_owed, hevs_prs, hevs_nwc, hevs_nrc⟩ :=
    emitCallsEvs_projections nm inc.pair t tx more aux haux_kinds rfl
  have hquiet : ∀ h0 ∈ toHostLog evs, TcpLayerTopDataGeneralProcEvs.QuietOf nm t h0 := by
    rw [toHostLog_emitCallsEvs]
    intro h0 hh0
    obtain ⟨tg, htg, rfl⟩ := List.mem_map.mp hh0
    rcases List.mem_cons.mp htg with rfl | hm
    · exact ⟨emitSentTag inc.pair tx more, rfl, rfl, rfl⟩
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hm
      rcases haux_kinds k hk with ⟨c, rfl⟩ | rfl <;>
        exact ⟨emitAuxTag inc.pair t _, rfl, rfl, rfl⟩
  have hStep : SlotStep mem laws s' s'' cs cs' (l ++ es) evs t at_ row row' init inc inc2 :=
    { slot := hslot
      at_row := hr''_at
      count := hcnt_eq
      other := hother_eq
      generation_eq := hcore.generation_eq
      cs_nm := hcs_nm
      cs'_nm := by simp [cs', nm, TcpLayerTopTimersTickReads.csAppend, extendMany_eq_appendOwn, inc2]
      cs'_other := fun n hn => by simp [cs', nm, TcpLayerTopTimersTickReads.csAppend, hn]
      start_eq := rfl
      pair_eq := rfl
      carried_eq := rfl
      agreed_eq := rfl
      match0 := hrm0
      quiet := hquiet
      clk_le := by rw [hs''_clk]
      reports_owed := fun hr => by rw [hs''_ro]; exact hr }
  -- Prove `ClockInv` and `HostQueueInv` on `s''` and `(l ++ es) ++ evs`.
  have hnd' : NonDecreasing ((l ++ es) ++ evs) :=
    TcpLayerTopTimersTickShared.nonDecreasing_append_list hci.non_decreasing
      (TcpLayerTopTimersReset.calls_time_le_clock hci) hevs_time
  have hlat' : (tcpHostForm config.receive_bytes key).latest ((l ++ es) ++ evs) = t :=
    TcpLayerTopTimersTickShared.latest_append_const _ hci.clock_eq.symm hevs_time
  have hClk'' : ClockInv mem laws config.receive_bytes key s'' ((l ++ es) ++ evs) := by
    refine hci.frame [.log, .clock, .turn, .count, .rows] ?_ ?_
    · clock_same
      case clockLe => rw [hs''_clk]
    · clock_rest
      case clock_lt_far => rw [hs''_clk]; exact hci.clock_lt_far
      case non_decreasing => exact hnd'
      case clock_eq => rw [hs''_clk, hlat']
      case host_time_le =>
        intro e he ta hta
        rw [hs''_clk]
        rw [toHostLog_append, toHostLog_emitCallsEvs, List.mem_append] at he
        rcases he with he | he
        · exact hci.host_time_le e he ta hta
        · obtain ⟨tg, htg, rfl⟩ := List.mem_map.mp he
          change tg.ev.time = some ta at hta
          rcases List.mem_cons.mp htg with rfl | hm
          · have ht_eq : (emitSentTag inc.pair tx more).ev.time = some t := rfl
            rw [ht_eq] at hta; obtain rfl := Option.some.inj hta; exact le_refl _
          · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hm
            rcases haux_kinds k hk with ⟨c, rfl⟩ | rfl
            · have ht_eq : (emitAuxTag inc.pair t (.congestion c)).ev.time = some t := rfl
              rw [ht_eq] at hta; obtain rfl := Option.some.inj hta; exact le_refl _
            · have ht_eq : (emitAuxTag inc.pair t .cwndReduced).ev.time = some t := rfl
              rw [ht_eq] at hta; obtain rfl := Option.some.inj hta; exact le_refl _
      case turn_bound => exact hs''_turn
      case row_now_le =>
        intro j r0 hs0
        rw [hs''_clk]
        rcases slot_after hStep j r0 hs0 with ⟨hj, hr0⟩ | ⟨_, hs_old⟩
        · subst j; subst r0
          rw [hcore.now_eq]; exact hci.row_now_le at_ row hslot
        · exact hci.row_now_le j r0 hs_old
      case row_ecn_hold_clock =>
        intro j r0 hs0
        rw [hs''_clk]
        rcases slot_after hStep j r0 hs0 with ⟨hj, hr0⟩ | ⟨_, previous⟩
        · subst j; subst r0
          intro _ live held far
          have liveBefore : row.state ≠ .TimeWait := by
            intro tw
            change row.incarnation.state = .TimeWait at tw
            rcases hcore.state_step with same | ⟨oldState, _⟩ | ⟨oldState, _⟩ | ⟨oldState, _⟩
            · exact live (same.trans tw)
            · rw [tw] at oldState; cases oldState
            · rw [tw] at oldState; cases oldState
            · rw [tw] at oldState; cases oldState
          have heldBefore : row.ecn.timer_hold = true := hcore.ecn_hold_eq.symm.trans held
          obtain ⟨_, _, timer, _, _⟩ := sent_retransmit_timer _ _ _ _ s'.clock row row'
            s'.built ready0.rto_ge hsent
          rcases timer with retained | allocated
          · exact hci.row_ecn_hold_clock at_ row hslot ready0.live liveBefore heldBefore
              (retained.symm.trans far)
          · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, cap, _⟩ :=
              (hRows.slot_wf at_ row hslot).connected ready0.live
            change row'.timers.retransmit.val =
              min (s'.clock.val + min row.rtt.rto.val seq.FAR.val) U64.max at allocated
            rw [far] at allocated
            apply rto_clock_near_max cap
            omega
        · exact hci.row_ecn_hold_clock j r0 previous
      case row_fresh_isn =>
        intro j r0 hs0
        rw [hs''_clk]
        rcases slot_after hStep j r0 hs0 with ⟨hj, hr0⟩ | ⟨_, previous⟩
        · subst j; subst r0
          obtain ⟨_, cursor⟩ := TcpLayerTopTimersBurstSent.sent_cursor _ _ _ _ s'.clock row row'
            s'.built hsent
          have issMax : row.incarnation.send.iss.val ≤ row.incarnation.send.max.val := by
            have a := ((hRows.slot_wf at_ row hslot).connected ready0.live).iss_le_una
            have b := ((hRows.slot_wf at_ row hslot).connected ready0.live).una_le_next
            have c := ((hRows.slot_wf at_ row hslot).connected ready0.live).next_le_max
            change row.incarnation.send.iss.val ≤ row.incarnation.send.una.val at a
            change row.incarnation.send.una.val ≤ row.incarnation.send.next.val at b
            change row.incarnation.send.next.val ≤ row.incarnation.send.max.val at c
            omega
          exact TcpLayerTopTimersRowEmit.SentCorePreserved.freshIsnClock hcore
            (by rw [cursor.max_val]; exact Nat.le_max_right _ _) issMax
            (hci.row_fresh_isn at_ row hslot) (Nat.le_refl _)
        · exact hci.row_fresh_isn j r0 previous
  -- Prove `RowsInv`, `NotBeforeInv`, `DueInv` via `rowsInv_after`, `notBefore_after`, `due_after`.
  have hPairs : ChangedPairs mem s'' at_ row' :=
    changedPairs_of_fourTuple hStep hRows hcore ready0.live
  have hRows'' : RowsInv mem laws config key s'' cs' ((l ++ es) ++ evs) :=
    rowsInv_after hStep hR hRows hR' hClk'' hC_rows hPairs
  have hNB'' : NotBeforeInv mem laws s'' cs' ((l ++ es) ++ evs) :=
    notBefore_after hStep hRows hNB hC_nb
  have hDue'' : DueInv mem laws s'' cs' ((l ++ es) ++ evs) :=
    due_after hStep hRows hDue hC_due
  -- Prove `HostQueueInv`.
  obtain ⟨ost, host0, hq1, hq2, hq3, hq4, hq5⟩ := hq.owed_match
  have host' : owedState ((l ++ es) ++ evs) = some ost := by
    unfold owedState at host0 ⊢
    rw [owedFrom_append, host0]
    exact TcpLayerTopTimersTickShared.owedFrom_append_unchanged (hevs_owed ost)
  obtain ⟨prs, hprs0, hprs_nd, hp2, hp3⟩ := hq.pending_reports_match
  have hprs' : pendingReports ((l ++ es) ++ evs) = some prs := by
    unfold pendingReports at hprs0 ⊢
    rw [pendingReportsFrom_append, hprs0]
    exact TcpLayerTopTimersTickShared.pendingReportsFrom_append_unchanged (hevs_prs prs)
  have hlive' : row'.state ≠ .Closed := (hcore.ne_closed_listen ready0.live).1
  have hlive0 : row.state ≠ .Closed := by
    intro hc; have hf : HasFourTuple row.state := ready0.live; rw [hc] at hf; exact hf
  have hQ'' : HostQueueInv mem laws s'' ((l ++ es) ++ evs) :=
    { owed_match := by
        refine ⟨ost, host', by rw [hs''_ol]; exact hq1,
          fun k hk => by rw [hs''_ol] at hk; rw [hs''_owed, hs''_os]; exact hq2 k hk,
          hq3, ?_, ?_⟩
        · intro n entry hmem
          obtain ⟨j, r0, ends, sq, tos0, hop0, tp, tv, te, hs0, hidr, hrs, hm⟩ := hq4 n entry hmem
          rcases slot_before hStep j r0 hs0 with ⟨hj, hr0⟩ | ⟨_, hs_new⟩
          · subst j; subst r0
            exact ⟨at_, row', ends, sq, tos0, hop0, tp, tv, te, hslot'',
              (recordId_eq hStep).trans hidr, hcore.reset_eq.trans hrs, hm⟩
          · exact ⟨j, r0, ends, sq, tos0, hop0, tp, tv, te, hs_new, hidr, hrs, hm⟩
        · intro j r0 ends sq tos0 hop0 tp tv te hs0 hrs
          rcases slot_after hStep j r0 hs0 with ⟨hj, hr0⟩ | ⟨_, hs_old⟩
          · subst j; subst r0
            rw [recordId_eq hStep]
            exact hq5 at_ row ends sq tos0 hop0 tp tv te hslot (hcore.reset_eq.symm.trans hrs)
          · exact hq5 j r0 ends sq tos0 hop0 tp tv te hs_old hrs
      deferred_rows_sync := fun ⟨j, r0, hs0, hst0, hbit⟩ => by
        rw [hs''_dm]
        rcases slot_after hStep j r0 hs0 with ⟨hj, hr0⟩ | ⟨_, hs_old⟩
        · subst j; subst r0
          rw [show (row'.cold_mask.val &&& conn.COLD_DEFERRED.val) =
              (row.cold_mask.val &&& conn.COLD_DEFERRED.val) from hcore.deferred_bit_eq] at hbit
          exact hq.deferred_rows_sync ⟨at_, row, hslot, hlive0, hbit⟩
        · exact hq.deferred_rows_sync ⟨j, r0, hs_old, hst0, hbit⟩
      deferred_row_logged := fun j r0 hs0 hst0 hbit => by
        rw [hs''_da]
        rcases slot_after hStep j r0 hs0 with ⟨hj, hr0⟩ | ⟨_, hs_old⟩
        · subst j; subst r0
          rw [recordId_eq hStep]
          rw [show (row'.cold_mask.val &&& conn.COLD_DEFERRED.val) =
              (row.cold_mask.val &&& conn.COLD_DEFERRED.val) from hcore.deferred_bit_eq] at hbit
          exact List.mem_append_left _ (hq.deferred_row_logged at_ row hslot hlive0 hbit)
        · exact List.mem_append_left _ (hq.deferred_row_logged j r0 hs_old hst0 hbit)
      deferred_tw_live := fun j r0 hs0 hst0 hbit => by
        rw [hs''_da]
        rcases slot_after hStep j r0 hs0 with ⟨hj, hr0⟩ | ⟨_, hs_old⟩
        · subst j; subst r0
          rw [show (row'.cold_mask.val &&& conn.COLD_DEFERRED.val) =
              (row.cold_mask.val &&& conn.COLD_DEFERRED.val) from hcore.deferred_bit_eq] at hbit
          exact hcore.deferredTwLive (hq.deferred_tw_live at_ row hslot hlive0 hbit)
        · deferred_tw (hq.deferred_tw_live j r0 hs_old hst0 hbit)
      deferred_owed_imp := fun hm => by
        rw [hs''_dm] at hm; rw [hs''_ol]; exact hq.deferred_owed_imp hm
      deferred_mask_bits := by rw [hs''_dm]; exact hq.deferred_mask_bits
      deferred_at_far := fun hm => by
        rw [hs''_dm] at hm; rw [hs''_da]; exact hq.deferred_at_far hm
      reports_owed_sound := fun hro0 j r0 hs0 => by
        rw [hs''_ro] at hro0
        rcases slot_after hStep j r0 hs0 with ⟨hj, hr0⟩ | ⟨_, hs_old⟩
        · subst j; subst r0
          rw [hcore.reports_eq]; exact hq.reports_owed_sound hro0 at_ row hslot
        · exact hq.reports_owed_sound hro0 j r0 hs_old
      advice_owed_sound := fun hao0 j r0 hs0 => by
        rw [hs''_ao] at hao0
        rcases slot_after hStep j r0 hs0 with ⟨hj, hr0⟩ | ⟨_, hs_old⟩
        · subst j; subst r0
          have hna : row'.retrans.negative_advice_owed = row.retrans.negative_advice_owed :=
            hcore.neg_advice_eq
          rw [hna]
          exact hq.advice_owed_sound hao0 at_ row hslot
        · exact hq.advice_owed_sound hao0 j r0 hs_old
      pending_reports_match := by
        refine ⟨prs, hprs', hprs_nd, fun j r0 hs0 => ?_, fun n rp => ?_⟩
        · rcases slot_after hStep j r0 hs0 with ⟨hj, hr0⟩ | ⟨_, hs_old⟩
          · subst j; subst r0
            unfold rowPendingReports; rw [hcore.reports_eq]
            exact hp2 at_ row hslot
          · exact hp2 j r0 hs_old
        · rw [hp3 n rp]
          constructor
          · rintro ⟨j, r0, hs0, hidr, hr⟩
            rcases slot_before hStep j r0 hs0 with ⟨hj, hr0⟩ | ⟨_, hs_new⟩
            · subst j; subst r0
              exact ⟨at_, row', hslot'', (recordId_eq hStep).trans hidr,
                by unfold rowPendingReports at hr ⊢; rw [hcore.reports_eq]; exact hr⟩
            · exact ⟨j, r0, hs_new, hidr, hr⟩
          · rintro ⟨j, r0, hs0, hidr, hr⟩
            rcases slot_after hStep j r0 hs0 with ⟨hj, hr0⟩ | ⟨_, hs_old⟩
            · subst j; subst r0
              exact ⟨at_, row, hslot, (recordId_eq hStep).symm.trans hidr,
                by unfold rowPendingReports at hr ⊢; rw [← hcore.reports_eq]; exact hr⟩
            · exact ⟨j, r0, hs_old, hidr, hr⟩ }
  -- Prove `Kept` and `TcpTopRel`.
  have hKept'' : Kept (tcpHostForm config.receive_bytes key) tcpReading
      ((l ++ es) ++ evs) (h ++ [.down (.unit hd.requested out'.val)]) :=
    kept_append_emit_burst rel'.kept haux_kinds rfl hR' hrd_down ⟨ost, host'⟩ ⟨prs, hprs'⟩ hnd'
  have noActiveOpen : NoActiveOpen (toHostLog evs) := by
    rw [toHostLog_emitCallsEvs]
    apply NoActiveOpen.taggedList
    intro tag member _ _ _ _ equal
    rcases List.mem_cons.mp member with rfl | member
    · cases equal
    · obtain ⟨kind, present, rfl⟩ := List.mem_map.mp member
      rcases haux_kinds kind present with ⟨c, rfl⟩ | rfl <;> cases equal
  have hRel'' : TcpTopRel mem laws config key s'' ((l ++ es) ++ evs)
      (h ++ [.down (.unit hd.requested out'.val)]) :=
    ⟨hKept'', hClk'', hQ'', ⟨cs', hR', hRows'', hNB'', hDue''⟩,
      rel'.no_wire_close.appendCalls hevs_nwc, rel'.no_rtt_cleared.appendCalls hevs_nrc, rel'.open_first.appendCalls noActiveOpen⟩
  -- Prove `r.At` and `OnTime`.
  have hclk_form : (tcpHostForm config.receive_bytes key).clock (l ++ es) now = t := by
    rw [← TcpLayerTopTimersReset.effNow_eq_clock now hci, heff_eq]
  have hAt : (tcpHostForm config.receive_bytes key).At
      ((tcpHostForm config.receive_bytes key).clock (l ++ es) now) evs := by
    rw [hclk_form]
    exact TcpLayerTopTimersTickShared.at_of_time_list _ hevs_time
  -- Extract protocol extension `inc2.proto = inc.proto ++ ext` with no `.received` events at `t`.
  let ext : List Event := Event.sent tx :: (aux.map (TimerAuxEntry.toEntry (M := Msg) t)).filterMap Entry.event?
  have hproto_ext : inc2.proto = inc.proto ++ ext := by
    show proj (entries inc2.log) = proj (entries inc.log) ++ ext
    rw [entries_appendOwn_emit, TcpLayerTopDataRfc.proj_append, TcpLayerTopDataRfc.proj_append]
    simp [proj, Entry.event?, ext, List.append_assoc]
  have hext_props : (∀ e ∈ ext, ∀ rx, e ≠ Event.received rx) ∧ (∀ e ∈ ext, e.time = t) := by
    have hp := proto_appendOwn_emit t tx aux haux_kinds rfl
    exact ⟨fun e he rx => (hp e he).1 rx, fun e he => (hp e he).2⟩
  have howned : ActiveRowOwns mem laws s'' ((l ++ es) ++ evs) nm inc2 :=
    ⟨at_, row', hslot'', hlive', recordId_eq hStep, hrm'⟩
  have hno_unm : ∀ e ∈ evs, ∀ t0 fb, e ≠ .unmatchedIcmp t0 fb := by
    intro e he _ _ heq
    rw [heq] at he
    unfold evs emitCallsEvs at he
    obtain ⟨_, _, hc⟩ := List.mem_map.mp he
    cases hc
  have hOnTime : OnTime (tcpHostForm config.receive_bytes key) (l ++ es) evs
      ((tcpHostForm config.receive_bytes key).clock (l ++ es) now)
      ((tcpHostForm config.receive_bytes key).clock (l ++ es) now) := by
    rw [hclk_form]
    apply TcpLayerTopCloseHelpers.onTime_of_close_abort_step hci hR hRows hClk'' hQ'' hR' hRows''
      (le_refl t) (by rw [hs''_clk]) (active_before hStep hlive0) hStep.cs_nm hStep.cs'_nm
      hStep.cs'_other (fun n named => (names_after hStep n).mp named) hStep.agreed_eq ?_
      (Or.inl ⟨⟨ext, hproto_ext, hext_props.1, hext_props.2⟩, howned⟩) hno_unm
    intro j r0 cur hact
    rcases active_after hStep hRows j r0 cur hact with ⟨hj, hr0, hcur⟩ | ⟨hne_j, hprev⟩
    · subst j; subst r0; subst cur
      exact Or.inl ⟨rfl, rfl, ⟨ext, hproto_ext, hext_props.1⟩, recordId_eq hStep⟩
    · exact Or.inr ⟨hne_j, other_id_ne j r0 hne_j, hprev⟩
  exact ⟨s'', out', evs, hemit, hout'_len,
    by simpa only [List.append_assoc] using hRel'', hAt, hOnTime⟩

end HostBurstAndAssembly

#print axioms plan_row_fin_span
#print axioms prepare_row_origin_spec
#print axioms write_total_of_ready
#print axioms resend_waits_total
#print axioms sent_total_and_core
#print axioms emit_row_exec_spec
#print axioms emit_row_wire_spec
#print axioms emit_row_ordinary_retry_fresh
#print axioms emit_row_ordinary_retry_deferred
#print axioms emit_row_ordinary_retry_armed
#print axioms emit_row_physical_idle_sent
#print axioms kept_append_emit_burst
#print axioms timer_row_emit

end TcpLayerTopTimersRowEmit
