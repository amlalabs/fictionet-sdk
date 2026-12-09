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
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Arrive.ArriveAckWithGoSenderKept
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.HandleEceRearmHeld
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.IngestSackBlocksTotalSpec
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Stages.AckStall
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Sync
import TcpLayer.Lemmas.Close.Arrive.Spec.StampBytes
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.Inner.AdvanceUnaTimers
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.Cong.EpisodeSpanOfSavedFlight
import TcpLayer.Lemmas.Data.Fast.ArriveSackRecoverySpec
import TcpLayer.Lemmas.Data.Take.OpenRowWfOfSlot
import TcpLayer.Lemmas.Data.Tick.AliveIdleDueSpec
import TcpLayer.Lemmas.Data.Tick.OutputTickSpec
import TcpLayer.Lemmas.Data.User.UserSendDataSpec
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.Timers.Tick.Row.ArmIdleSpec
import TcpLayer.Effect.Tcp.TickRowForTake
import TcpLayer.Effect.Seq.Reached
import TcpLayer.Effect.Conn.TimeWaitDue
import TcpLayer.Effect.Output.Tick

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopDataRing TcpLayerTopDataUser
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
  set now' := if now > c.now then now else c.now
  have hnow'v : now'.val = max now.val c.now.val := by
    dsimp only [now']
    by_cases h : now > c.now
    · have : c.now.val < now.val := h; simp only [h, ↓reduceIte]; omega
    · have : ¬ c.now.val < now.val := h; simp only [h, ↓reduceIte]; omega
  have htw_due : conn.Conn.time_wait_due bR bM eR eM (TcpEffect.tickClocked c now) now = ok false := by
    rewrite [conn.Conn.time_wait_due_eq]
    have hos := hwf.open_state
    cases hst : c.incarnation.state <;> simp [IsOpenDataState, hst] at hos ⊢
  by_cases hw : TcpEffect.tickWakeDue c now = true
  · by_cases orphan : TcpEffect.isFinWait2Due c now = true
    · obtain ⟨closed, discard, frame, reports⟩ :=
        discard_and_close_spec lwB (TcpEffect.tickOwedRow c now) hwf.wf_tx hwf.wf_rx
      exact ⟨closed, (TcpEffect.tick_effect bR bM eR eM c now closed).mpr
        (.fin_wait_2_deleted htw_due hw orphan discard),
        ⟨frame.send_wf, frame.recv_wf, by rw [frame.send_storage], by rw [frame.recv_storage],
          by rw [frame.early_rows], by rw [frame.sacked_rows], fun _ => frame.sacked_len,
          by rw [frame.rtt_config]; exact hwf.rtt_cfg, by rw [frame.rtt]; exact hwf.rtt_b,
          frame.generation, frame.ends, by rw [reports]; exact id, Or.inl frame.state_closed⟩,
        by rw [frame.now]; exact hnow'v⟩
    have notOrphan : TcpEffect.isFinWait2Due c now = false := Bool.eq_false_iff.mpr orphan
    obtain ⟨closed, c1, hidle, hcl_t, hcl_f⟩ :=
      alive_idle_due_spec lwB lwE (TcpEffect.tickOwedRow c now) now hwf.wf_tx hwf.wf_rx
    cases closed with
    | true =>
      have hst1 := (hcl_t rfl).state_closed
      have htx1 := (hcl_t rfl).send_wf
      have hrx1 := (hcl_t rfl).recv_wf
      have htxst1 := (hcl_t rfl).send_storage
      have hrxst1 := (hcl_t rfl).recv_storage
      have he1 := (hcl_t rfl).early_rows
      have hs1 := (hcl_t rfl).sacked_rows
      have hslen1 := (hcl_t rfl).sacked_len
      have hrtt_c1 := (hcl_t rfl).rtt_config
      have hrtt_b1 := (hcl_t rfl).rtt
      have hrep1 := (hcl_t rfl).pending
      have hgen1 := (hcl_t rfl).generation
      have hends1 := (hcl_t rfl).ends
      have hnow1 := (hcl_t rfl).now
      exact ⟨c1, (TcpEffect.tick_effect bR bM eR eM c now c1).mpr
        (.idle_closed htw_due hw notOrphan hidle),
        ⟨htx1, hrx1, by rw [htxst1], by rw [hrxst1], by rw [he1], by rw [hs1],
          fun _ => hslen1, by rw [hrtt_c1]; exact hwf.rtt_cfg, by rw [hrtt_b1]; exact hwf.rtt_b,
          hgen1, hends1, fun _ => hrep1, Or.inl hst1⟩,
        by rw [hnow1]; exact hnow'v⟩
    | false =>
      have hc1eq := (hcl_f rfl).row_eq
      have hc1_da := (hcl_f rfl).delayed_ack
      have hwf1 : OpenRowWf lwB lwE c1 :=
        { hwf with
          open_state := by rw [hc1eq]; exact hwf.open_state
          wf_tx := by rw [hc1eq]; exact hwf.wf_tx
          flight := by rw [hc1eq]; exact hwf.flight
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
      have hc2_ex : ∃ c2, TcpEffect.TickRetransRun bR bM eR eM c1 now c2 ∧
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
        · have hret_true : seq.reached c1.incarnation.timers.retransmit now = ok true := by
            rw [TcpLayerTier1.reached_eq_le_lt, hr]
          by_cases hhold : ((c1.incarnation.send.max = c1.incarnation.send.una) && c1.incarnation.ecn.timer_hold) = true
          swap
          · have hhold_f : ((c1.incarnation.send.max = c1.incarnation.send.una) &&
                c1.incarnation.ecn.timer_hold) = false := Bool.eq_false_iff.mpr hhold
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
            refine ⟨c2, .timeout hret_true hhold_f hc2, htx2, hrx2,
              by rw [htxst, hc1eq], by rw [hrxst, hc1eq],
              by rw [hest, hc1eq], by rw [hsst, hc1eq], fun _ => hsack0, hrttc2, hrttb2,
              by rw [hgen2, hc1eq], by rw [hends2, hc1eq], ?_, ?_,
              by rw [hnow2, hc1eq]; exact hnow'v⟩
            · rcases hdisj with ⟨-, hrep_cl⟩ | ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hrep2, -⟩
              · intro _; exact hrep_cl.1
              · intro h; exact hrep2 (by rw [hc1eq]; exact h)
            · rcases hdisj with ⟨hcl, -⟩ | ⟨hst2, hiss2, huna2, hmax2, hwin2, hmaxw2, hsb2, hfin2, hrecv2,
                hrb2, hel2, hag2, -, hack2, -, -, -, -, -, -, -, htxb2, htxm2, hdef2, -, hm2, hrec2, -, -, -, -, -, hnxt2⟩
              · exact Or.inl hcl
              · have hflight2 := hnxt2.2.2
                have hnxt2 : _ ∧ _ := ⟨hnxt2.1, hnxt2.2.1⟩
                have flight2 : FlightSlotWf lwE c2.flight c2.incarnation.send.iss c2.incarnation.send.una
                    c2.incarnation.send.max c2.send_buffer.len := by
                  rw [hflight2, hiss2, huna2, hmax2, hsb2]; exact hwf1.flight.cancelled
                have hwf2 : OpenRowWf lwB lwE c2 :=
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
                      hrec2.elim (fun hr => hr.elim (fun h => by rw [h]; exact hwf1.cong_wf.2.1)
                        (fun h => by
                          rw [h.2]; have := hwf1.send_cycle; have := hwf1.send_iss_una
                          have := hwf1.send_una_nxt; have := hwf1.send_nxt_max
                          have : c1.incarnation.send.max.val ≠ c1.incarnation.send.una.val :=
                            fun e => h.1 (UScalar.eq_of_val_eq e)
                          omega))
                        (fun h => by rw [h.2]; have := hwf1.send_cycle; have := hwf1.send_iss_una; omega),
                      hrec2.elim (fun hr => hr.elim (fun h => by rw [h]; exact hwf1.cong_wf.2.2)
                        (fun h => by rw [h.2]; have := hwf1.send_max_lim; omega))
                        (fun h => by
                          rw [h.2]; have := hwf1.send_una_nxt; have := hwf1.send_nxt_max
                          have := hwf1.send_max_lim; omega)⟩
                    tx_cache := by
                      have h := hwf1.tx_cache
                      unfold TxChecksumAndMtuOk at h ⊢
                      simp only [conn.Conn.ends, conn.Conn.tx_base_sum, conn.Conn.tx_max_len] at h ⊢
                      rw [hends2, htxb2, htxm2]; exact h }
                exact Or.inr ⟨hwf2, by rw [hdef2, hc1eq], fun h => hack2.owed_mono (hc1_da.owed_mono h)⟩
          · -- The hold release restores a retained deadline and runs the ordinary retry when due.
            cases hfh : c1.incarnation.retrans.first_handoff with
            | None =>
              obtain ⟨c2, hc2, hc2eq, hdef2, hsync2⟩ := refresh_cold_mask_sack_sync_spec bR bM eR eM
                (TcpEffect.tickEcnReleased c1 seq.FAR (TcpLayerTier1.eceDataEnd c1.incarnation.send))
              have hwf2 : OpenRowWf lwB lwE c2 :=
                { hwf1 with
                  open_state := by rw [hc2eq]; exact hwf1.open_state
                  wf_tx := by rw [hc2eq]; exact hwf1.wf_tx
                  flight := by rw [hc2eq]; exact hwf1.flight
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
              exact ⟨c2,
                .ecn_hold_none hret_true hhold hfh (TcpLayerTier1.eceDataEnd_read c1.incarnation.send) hc2,
                hwf2.wf_tx, hwf2.wf_rx, by rw [hc2eq, hc1eq], by rw [hc2eq, hc1eq],
                by rw [hc2eq, hc1eq], by rw [hc2eq, hc1eq], hsync2, hwf2.rtt_cfg, hwf2.rtt_b,
                by rw [hc2eq, hc1eq], by rw [hc2eq, hc1eq], fun h => by rw [hc2eq, hc1eq]; exact h,
                Or.inr ⟨hwf2, by rw [hdef2]; dsimp only; rw [hc1eq],
                  fun h => by rw [hc2eq]; exact hc1_da.owed_mono h⟩,
                by rw [hc2eq, hc1eq]; exact hnow'v⟩
            | Deferred =>
              obtain ⟨r, hr, _⟩ := TcpEffect.rto_ms_exists bR bM eR eM (TcpEffect.tickEcnUnhold c1)
              let deadline := core.num.U64.saturating_add c1.incarnation.retrans.retry_since r
              by_cases hdue : ((deadline <= now) && (deadline < seq.FAR)) = true
              · have hdl_true : seq.reached
                    (core.num.U64.saturating_add c1.incarnation.retrans.retry_since r) now = ok true := by
                  rw [TcpLayerTier1.reached_eq_le_lt]; exact congrArg ok hdue
                obtain ⟨c2, hc2, hc2eq, hdef2, hsync2⟩ := refresh_cold_mask_sack_sync_spec bR bM eR eM
                  (TcpEffect.tickEcnReleased c1 deadline (TcpLayerTier1.eceDataEnd c1.incarnation.send))
                have hwf2 : OpenRowWf lwB lwE c2 :=
                  { hwf1 with
                    open_state := by rw [hc2eq]; exact hwf1.open_state
                    wf_tx := by rw [hc2eq]; exact hwf1.wf_tx
                    flight := by rw [hc2eq]; exact hwf1.flight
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
                obtain ⟨c3, hc3, htx2, hrx2, htxst, hrxst, hest, hsst, hsack_fl, hsack_any, hrttc2, hrttb2,
                  hgen2, hends2, hnow2, hdisj⟩ :=
                  TcpLayerTopDataTick.output_retransmit_timeout_guarded_spec lwB lwE c2 now
                    (open_ne_synr hwf2.open_state)
                    hwf2.wf_tx hwf2.wf_rx hwf2.cong_wf.1 hwf2.rtt_cfg hwf2.rtt_b
                have hsack0 : c3.sacked.len = 0#usize := by
                  by_cases hfl : c2.incarnation.send.max = c2.incarnation.send.una
                  · rcases hsack_any with h0 | hsame
                    · exact h0
                    · have hinv := hwf2.sack_inv
                      unfold SackBoardInv at hinv
                      rw [hfl] at hinv
                      have hs := TcpLayerSackInv.runsInv_to_sliceRunsOk hinv
                      rw [hsame]
                      apply UScalar.eq_of_val_eq
                      show c2.sacked.len.val = 0
                      by_contra hne
                      obtain ⟨hb1, hb2, hb3⟩ := hs.bounds 0 (Nat.pos_of_ne_zero hne)
                      omega
                  · exact hsack_fl hfl
                refine ⟨c3,
                  .ecn_hold_deferred_due hret_true hhold hfh hr hdl_true
                    (TcpLayerTier1.eceDataEnd_read c1.incarnation.send) hc2 hc3,
                  htx2, hrx2, by rw [htxst, hc2eq, hc1eq], by rw [hrxst, hc2eq, hc1eq],
                  by rw [hest, hc2eq, hc1eq], by rw [hsst, hc2eq, hc1eq], fun _ => hsack0, hrttc2, hrttb2,
                  by rw [hgen2, hc2eq, hc1eq], by rw [hends2, hc2eq, hc1eq], ?_, ?_,
                  by rw [hnow2, hc2eq, hc1eq]; exact hnow'v⟩
                · rcases hdisj with ⟨-, hrep_cl⟩ | ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hrep2, -⟩
                  · intro _; exact hrep_cl.1
                  · intro h; exact hrep2 (by rw [hc2eq, hc1eq]; exact h)
                · rcases hdisj with ⟨hcl, -⟩ | ⟨hst2, hiss2, huna2, hmax2, hwin2, hmaxw2, hsb2, hfin2, hrecv2,
                    hrb2, hel2, hag2, -, hack2, -, -, -, -, -, -, -, htxb2, htxm2, hdef3, -, hm2, hrec2, -, -, -, -, -, hnxt2⟩
                  · exact Or.inl hcl
                  · have hflight3 := hnxt2.2.2
                    have hnxt2 : _ ∧ _ := ⟨hnxt2.1, hnxt2.2.1⟩
                    have flight3 : FlightSlotWf lwE c3.flight c3.incarnation.send.iss c3.incarnation.send.una
                        c3.incarnation.send.max c3.send_buffer.len := by
                      rw [hflight3, hiss2, huna2, hmax2, hsb2]; exact hwf2.flight.cancelled
                    have hwf3 : OpenRowWf lwB lwE c3 :=
                      { open_state := by rw [hst2]; exact hwf2.open_state
                        wf_tx := htx2
                        wf_rx := hrx2
                        sack_inv := sackBoardInv_of_empty lwE c3 hsack0
                        sack_sync := fun _ => hsack0
                        early_inv := by rw [hrecv2, hrb2, hel2]; exact hwf2.early_inv
                        send_cycle := by rw [hiss2]; exact hwf2.send_cycle
                        send_iss_una := by rw [hiss2, huna2]; exact hwf2.send_iss_una
                        send_una_nxt := by
                          by_cases hfl : c2.incarnation.send.max = c2.incarnation.send.una
                          · rw [huna2, hnxt2.2 hfl]; exact hwf2.send_una_nxt
                          · rw [huna2, hnxt2.1 hfl]
                        send_nxt_max := by
                          by_cases hfl : c2.incarnation.send.max = c2.incarnation.send.una
                          · rw [hmax2, hnxt2.2 hfl]; exact hwf2.send_nxt_max
                          · rw [hmax2, hnxt2.1 hfl]; have := hwf2.send_una_nxt; have := hwf2.send_nxt_max; omega
                        send_max_lim := by rw [hmax2]; exact hwf2.send_max_lim
                        send_span := by rw [hmax2, huna2]; exact hwf2.send_span
                        send_win := by rw [hwin2]; exact hwf2.send_win
                        send_max_win := by rw [hmaxw2]; exact hwf2.send_max_win
                        send_shift := by rw [hag2]; exact hwf2.send_shift
                        recv_shift := by rw [hag2]; exact hwf2.recv_shift
                        recv_cycle := by rw [hrecv2]; exact hwf2.recv_cycle
                        recv_irs_nxt := by rw [hrecv2]; exact hwf2.recv_irs_nxt
                        recv_nxt_edge := by rw [hrecv2]; exact hwf2.recv_nxt_edge
                        recv_win := by rw [hrecv2]; exact hwf2.recv_win
                        recv_nxt_lim := by rw [hrecv2]; exact hwf2.recv_nxt_lim
                        rtt_cfg := hrttc2
                        rtt_b := hrttb2
                        cong_wf := ⟨by rw [hm2]; exact hwf2.cong_wf.1,
                          hrec2.elim (fun hr => hr.elim (fun h => by rw [h]; exact hwf2.cong_wf.2.1)
                            (fun h => by
                              rw [h.2]; have := hwf2.send_cycle; have := hwf2.send_iss_una
                              have := hwf2.send_una_nxt; have := hwf2.send_nxt_max
                              have : c2.incarnation.send.max.val ≠ c2.incarnation.send.una.val :=
                                fun e => h.1 (UScalar.eq_of_val_eq e)
                              omega))
                            (fun h => by rw [h.2]; have := hwf2.send_cycle; have := hwf2.send_iss_una; omega),
                          hrec2.elim (fun hr => hr.elim (fun h => by rw [h]; exact hwf2.cong_wf.2.2)
                            (fun h => by rw [h.2]; have := hwf2.send_max_lim; omega))
                            (fun h => by
                              rw [h.2]; have := hwf2.send_una_nxt; have := hwf2.send_nxt_max
                              have := hwf2.send_max_lim; omega)⟩
                        tx_cache := by
                          have h := hwf2.tx_cache
                          unfold TxChecksumAndMtuOk at h ⊢
                          simp only [conn.Conn.ends, conn.Conn.tx_base_sum, conn.Conn.tx_max_len] at h ⊢
                          rw [hends2, htxb2, htxm2]; exact h }
                    exact Or.inr ⟨hwf3, by rw [hdef3, hdef2, hc1eq], fun h => hack2.owed_mono (by rw [hc2eq]; exact hc1_da.owed_mono h)⟩
              · have hdl_false : seq.reached
                    (core.num.U64.saturating_add c1.incarnation.retrans.retry_since r) now = ok false := by
                  rw [TcpLayerTier1.reached_eq_le_lt]; exact congrArg ok (Bool.eq_false_iff.mpr hdue)
                obtain ⟨c2, hc2, hc2eq, hdef2, hsync2⟩ := refresh_cold_mask_sack_sync_spec bR bM eR eM
                  (TcpEffect.tickEcnReleased c1 deadline c1.incarnation.ecn.reduced_until)
                have hwf2 : OpenRowWf lwB lwE c2 :=
                  { hwf1 with
                    open_state := by rw [hc2eq]; exact hwf1.open_state
                    wf_tx := by rw [hc2eq]; exact hwf1.wf_tx
                    flight := by rw [hc2eq]; exact hwf1.flight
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
                exact ⟨c2, .ecn_hold_deferred_wait hret_true hhold hfh hr hdl_false hc2,
                  hwf2.wf_tx, hwf2.wf_rx, by rw [hc2eq, hc1eq], by rw [hc2eq, hc1eq],
                  by rw [hc2eq, hc1eq], by rw [hc2eq, hc1eq], hsync2, hwf2.rtt_cfg, hwf2.rtt_b,
                  by rw [hc2eq, hc1eq], by rw [hc2eq, hc1eq], fun h => by rw [hc2eq, hc1eq]; exact h,
                  Or.inr ⟨hwf2, by rw [hdef2]; dsimp only; rw [hc1eq],
                    fun h => by rw [hc2eq]; exact hc1_da.owed_mono h⟩,
                  by rw [hc2eq, hc1eq]; exact hnow'v⟩
        · have hret_false : seq.reached c1.incarnation.timers.retransmit now = ok false := by
            rw [TcpLayerTier1.reached_eq_le_lt]; exact congrArg ok (Bool.eq_false_iff.mpr hr)
          exact ⟨c1, .not_due hret_false, hwf1.wf_tx, hwf1.wf_rx, by rw [hc1eq], by rw [hc1eq], by rw [hc1eq],
            by rw [hc1eq], hwf1.sack_sync, hwf1.rtt_cfg, hwf1.rtt_b, by rw [hc1eq], by rw [hc1eq],
            fun h => by rw [hc1eq]; exact h,
            Or.inr ⟨hwf1, by rw [hc1eq], fun h => hc1_da.owed_mono h⟩,
            by rw [hc1eq]; exact hnow'v⟩
      obtain ⟨c2, hretrans_run, htx2, hrx2, htxc, hrxc, hec, hsc, hsync2, hrttc2, hrttb2,
        hgen2, hends2, hrep2, hdisj2, hnow2⟩ := hc2_ex
      set ack_due := (c2.incarnation.timers.ack <= now) && (c2.incarnation.timers.ack < seq.FAR)
      have hack_due_ok : seq.reached c2.incarnation.timers.ack now = ok ack_due :=
        TcpLayerTier1.reached_eq_le_lt _ _
      set b5 := TcpEffect.tickAckOwed c2 ack_due
      set i1 := TcpEffect.tickAckTimer c2 ack_due
      obtain ⟨uns2, huns2, -⟩ := conn_unsent_spec bR bM eR eM (TcpEffect.tickAcked c2 ack_due)
      set pers_due := (c2.incarnation.timers.persist <= now) && (c2.incarnation.timers.persist < seq.FAR)
      have hpers_due_ok : seq.reached c2.incarnation.timers.persist now = ok pers_due :=
        TcpLayerTier1.reached_eq_le_lt _ _
      set i3 := TcpEffect.tickPersistTimer c2 pers_due uns2
      obtain ⟨t', ht'⟩ : ∃ t', conn.Timers.settle { c2.incarnation.timers with persist := i3, ack := i1 } = ok t' :=
        ⟨_, TcpEffect.settle_eq _⟩
      obtain ⟨ht'eq, hwake'⟩ := TcpEffect.settle_wake _ _ ht'
      have htail_run : TcpEffect.TickTailRun bR bM eR eM c2 now
          { c2 with incarnation.ack_owed := b5, incarnation.timers := t' } :=
        .mk hack_due_ok hpers_due_ok huns2 ht'
      refine ⟨{ c2 with incarnation.ack_owed := b5, incarnation.timers := t' },
        (TcpEffect.tick_effect bR bM eR eM c now _).mpr
          (.timers htw_due hw notOrphan hidle hretrans_run htail_run),
        ⟨htx2, hrx2, htxc, hrxc, hec, hsc, hsync2, hrttc2, hrttb2, hgen2, hends2, hrep2, ?_⟩, hnow2⟩
      rcases hdisj2 with hcl2 | ⟨hwf2, hdef2, hack2⟩
      · exact Or.inl hcl2
      · refine Or.inr ⟨openRowWf_with_meta hwf2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,
          hdef2, fun h => by dsimp only [b5]; unfold TcpEffect.tickAckOwed; split <;> [rfl; exact hack2 h], Or.inl ?_⟩
        show t'.wake.val = min t'.retransmit.val (min t'.ack.val (min t'.time_wait.val (min t'.persist.val t'.idle.val)))
        rw [ht'eq]; exact hwake'
  · have hwake_false : TcpEffect.tickWakeDue c now = false := Bool.eq_false_iff.mpr hw
    exact ⟨{ c with now := now' },
      (TcpEffect.tick_effect bR bM eR eM c now (TcpEffect.tickClocked c now)).mpr
        (.quiet htw_due hwake_false),
      ⟨hwf.wf_tx, hwf.wf_rx, rfl, rfl, rfl, rfl, hwf.sack_sync, hwf.rtt_cfg, hwf.rtt_b,
       rfl, rfl, fun h => h,
       Or.inr ⟨openRowWf_with_meta hwf rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,
         rfl, fun h => h, Or.inr rfl⟩⟩, hnow'v⟩

variable {M Bf Rn Rw Ow : Type}

theorem tcp_tick_row_for_take_open_spec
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
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s2.rows =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows ∧
      (∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s2.rows j =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j) ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s2.rows at_ = ok (some row1) ∧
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
    openRowWf_with_meta hwf rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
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
  have hbool : (if ((row.incarnation.timers.wake <= now1) && (row.incarnation.timers.wake < seq.FAR)) ||
        ((now1 = seq.FAR) && row.incarnation.tw_at_far) then
      output.Conn.tick
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        { row with now := now' } now1
    else ok { row with now := now' }) = ok row1 := by
    by_cases hw : ((row.incarnation.timers.wake <= now1) && (row.incarnation.timers.wake < seq.FAR)) = true
    · simp only [hw, Bool.true_or, ↓reduceIte] at hrow1 ⊢; exact hrow1
    · simp only [hw, Bool.false_eq_true, Bool.false_or, ↓reduceIte] at hrow1 ⊢; exact hrow1
  have run : TcpLayerTickRowForTake.TickRun mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row now1 row1 :=
    (TcpLayerTickRowForTake.tickRun_iff_bool _ _ _ _ row now1 row1).mpr hbool
  have htr : Tcp.tick_row_for_take mem s at_ now1 = ok (closed, s2) := by
    rw [TcpLayerTickRowForTake.tick_row_for_take_spec mem s at_ now1 row row1 back hmut_r run]
    subst hs2def hs1def
    have hc : TcpLayerTickRowForTake.stateClosed row1.incarnation.state = closed := by
      rw [hclosed]; cases row1.incarnation.state <;> rfl
    rw [hc]
    unfold TcpLayerTickRowForTake.raiseFlags
    cases row1.reports.pending <;> cases row1.incarnation.retrans.negative_advice_owed <;> rfl
  have hcl_iff : closed = true ↔ row1.incarnation.state = .Closed := by
    cases hst : row1.incarnation.state <;> simp [closed, hst]
  obtain ⟨h2clk, h2key, h2turn, h2owed, h2olen, h2ost, h2dm, h2da, h2rows, h2rep_m, h2rep_p⟩ := hs2_f
  refine ⟨closed, s2, row1, htr, h2clk, h2key, h2turn, h2owed, h2olen, h2ost, h2dm, h2da,
    h2rep_m, h2rep_p,
    by rw [h2rows]; exact hcnt1,
    fun j hj => by rw [h2rows, hread1 j]; simp only [hj, ↓reduceIte],
    by rw [h2rows, hread1 at_]; simp,
    hpost1, hnow1, hcl_iff, fun hc => hcl_tick (hcl_iff.mp hc), fun _ => ⟨now', rfl, hbool⟩⟩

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
  obtain ⟨ack, step, c', run, -, outside, inside, -, hpers0, hackt, htw, hwin, -, -, -, hpers_est, -⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_detail_spec bR bM eR eM lwB lwE c seg
      sack sack_len hstate sound hwf.wf_tx hwf.flight.planning hwf.sack_inv hwf.send_cycle (by omega_c) h1 (by omega_c)
      (Nat.le_of_lt h4) (by omega_c) hwf.recv_nxt_lim hwf.send_shift hwf.cong_wf hwf.rtt_cfg hwf.rtt_b
      hflight
  refine ⟨step, c', run, ?_⟩
  have hack_t : c'.incarnation.timers.ack = c.incarnation.timers.ack := hackt hnot_closing hnot_lastack
  have hpers : c'.incarnation.timers.persist = c.incarnation.timers.persist ∨
      (c.incarnation.state ≠ .Established ∧ c'.incarnation.timers.persist = seq.FAR) := by
    by_cases hest : c.incarnation.state = .Established
    · exact Or.inl (hpers_est hest)
    · exact hpers0.imp_right (fun h => ⟨hest, h⟩)
  obtain ⟨closingTimer, hwake⟩ := htw hnot_closing hnot_lastack
  have htw_eq := fun quiet => (closingTimer quiet).1
  by_cases hout : ¬ TcpEffect.AckInside c ack
  · obtain ⟨rfl, rfl⟩ := outside hout
    have hfr := TcpEffect.dropBadAckRow_frame c seg
    exact ⟨Or.inr rfl,
      openRowWf_with_meta hwf (by rw [hfr]) (by rw [hfr]) (by rw [hfr]) (by rw [hfr]) (by rw [hfr])
        (by rw [hfr]) (by rw [hfr]) (by rw [hfr]) (by rw [hfr]) (by rw [hfr]) (by rw [hfr])
        (by rw [hfr]) (by rw [hfr]) (by rw [hfr]) (by rw [hfr]) (by rw [hfr]) (by rw [hfr]),
      (by rw [hfr]), (by rw [hfr]), (by rw [hfr]), (by rw [hfr]), (by rw [hfr]), (by rw [hfr]),
      (by rw [hfr]), (fun owed => by rw [hfr]; exact owed), (by rw [hfr]), (by rw [hfr]), (by rw [hfr]),
      (by rw [hfr]),
      (by rw [hfr]), (by rw [hfr]), Or.inl (by rw [hfr]),
      TcpEffect.dropBadAckRow_ack_mono c seg, (by rw [hfr]), (by rw [hfr]), (fun _ => by rw [hfr]), Or.inl (by rw [hfr]), Or.inr (by rw [hfr])⟩
  · have hin : TcpEffect.AckInside c ack := Classical.not_not.mp hout
    have inRangeFacts := inside hin
    have i1 := inRangeFacts.cold_mask_sound
    have i2 := inRangeFacts.deferred_mask
    have i3 := inRangeFacts.congestion_wf
    have i4 := inRangeFacts.rtt_bounded
    have i5 := inRangeFacts.rtt_config_kept
    have i6 := inRangeFacts.send_ring
    have i7 := inRangeFacts.send_storage_length
    have i8 := inRangeFacts.sacked_runs
    have i9 := inRangeFacts.sack_storage_length
    have i10 := inRangeFacts.iss_kept
    have i11 := inRangeFacts.una_after
    have i12 := inRangeFacts.max_kept
    have i13 := inRangeFacts.next_after
    have i14 := inRangeFacts.max_window_after
    have i15 := inRangeFacts.recv_kept
    have i16 := inRangeFacts.clock_kept
    have i17 := inRangeFacts.ends_kept
    have i18 := inRangeFacts.agreed_kept
    have i19 := inRangeFacts.tx_base_sum_kept
    have i20 := inRangeFacts.tx_max_len_kept
    have i23 := inRangeFacts.ts_recent_kept
    have i24 := inRangeFacts.last_ack_sent_kept
    have i31 := inRangeFacts.reset_kept
    have i37 := inRangeFacts.generation_kept
    have i58 := inRangeFacts.fin_transition
    have hfinal : step = .Go ∧
        (c'.incarnation.state = c.incarnation.state ∨
          (c.incarnation.state = .FinWait1 ∧ c'.incarnation.state = .FinWait2)) ∧
        c'.incarnation.ack_owed = c.incarnation.ack_owed ∧ c'.reports = c.reports := by
      dsimp only at i58
      rcases bool_cases_or i58.1 i58.2 with ⟨hgo, hst, hao, hrep, -⟩ | ⟨hfw1, -, -, hoth⟩
      · exact ⟨hgo, Or.inl hst, hao, hrep⟩
      · rcases hstate4 with h | h | h | h
        · obtain ⟨hgo, hst, hao, hrep, -⟩ := hoth (by simp [conn.Conn.state, h])
            hnot_closing hnot_lastack
          exact ⟨hgo, Or.inl hst, hao, hrep⟩
        · obtain ⟨hgo, hst, -, hao, hrep, -⟩ := hfw1 (by simp [conn.Conn.state, h])
          exact ⟨hgo, Or.inr ⟨h, hst⟩, hao, hrep⟩
        · obtain ⟨hgo, hst, hao, hrep, -⟩ := hoth (by simp [conn.Conn.state, h])
            hnot_closing hnot_lastack
          exact ⟨hgo, Or.inl hst, hao, hrep⟩
        · obtain ⟨hgo, hst, hao, hrep, -⟩ := hoth (by simp [conn.Conn.state, h])
            hnot_closing hnot_lastack
          exact ⟨hgo, Or.inl hst, hao, hrep⟩
    obtain ⟨hgo, hst', hao, hrep⟩ := hfinal
    obtain ⟨_, flightPost, _⟩ := inRangeFacts.flight_stage
    have afterFlight : PlanningFlightWf lwE c' := flightPost.afterFin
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
    exact ⟨Or.inl rfl, hwf', i7, by rw [hrb], by rw [hel], i9, hrecv, hag, i31,
      inRangeFacts.owes_kept hnotclosed, i37, i17, i16, hrep,
      i23, i24, hst', fun h => by rw [hao]; exact h, hdef, hack_t, htw_eq, hpers, hwake⟩

#print axioms output_tick_open_spec
#print axioms tcp_tick_row_for_take_open_spec
#print axioms arrive_ack_with_open_spec
end TcpLayerTopDataTake
