import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.ClockFrame
import TcpLayer.Lemmas.Data.Kept.OnTimeSnocHostRefused
import TcpLayer.Lemmas.Recoverable.ConnLogs
import TcpLayer.Lemmas.Recoverable.EndpointFinish.ValidTraceUntimedSnocClosed
import TcpLayer.Lemmas.Recoverable.OnTime.OnTimeOfRelSameHost
import TcpLayer.Lemmas.Recoverable.Recoverable
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Inv.TopInv.RowsInvKeep

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopDataKept
open TcpLayerTopRecoverable

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataArrivePrep

open TcpLayerArrive (ok_inj bind_ok_inv)
open TcpLayerAcceptable (ok_of_spec)

/-! ## Clock-step preservation (`TcpTopRel` across `sClk` + `[.clockTick t]`) -/

variable {M Bf Rn Rw Ow : Type}

theorem tcpTopRel_clock_step_core_with
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (hs : List LayerEv)
    (htb : tookBelow tcpReading h hs = [])
    (hta : tookAbove tcpReading h hs = [])
    (hup : ups hs = []) (hdown : downs hs = [])
    (hrel : TcpTopRel mem laws config key s l h)
    {cs : Nat → List (Inc Msg)}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hNB : NotBeforeInv mem laws s cs l) (hDue : DueInv mem laws s cs l) :
    let r := tcpHostForm config.receive_bytes key
    let t := r.clock l now
    let sClk := TcpLayerStepClock.stepped s now
    TcpTopRel mem laws config key sClk (l ++ [.clockTick t]) (h ++ hs) ∧
    r.At t [.clockTick t] ∧
    OnTime r l [.clockTick t] t t ∧
    HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (toHostLog (l ++ [.clockTick t])) cs ∧
    RowsInv mem laws config key sClk cs (l ++ [.clockTick t]) ∧
    NotBeforeInv mem laws sClk cs (l ++ [.clockTick t]) ∧
    DueInv mem laws sClk cs (l ++ [.clockTick t]) := by
  intro r t sClk
  rcases hrel with ⟨hkept, hclk, hq, _, noWireClose, noRttCleared, openFirst⟩
  have hsClk_val : sClk.clock.val = t := by
    have hcl : t = max (callTime now) s.clock.val := by
      dsimp only [t, r, Rfc.clock]; rw [hclk.clock_eq]
    rw [hcl]; dsimp only [sClk]
    rw [TcpLayerStepClock.stepped_clock, TcpLayerStepClock.effNow_val]
  have hsClk_rows : sClk.rows = s.rows := by simp only [sClk, TcpLayerStepClock.stepped_eq]
  have hsClk_key : sClk.key = s.key := by simp only [sClk, TcpLayerStepClock.stepped_eq]
  have hsClk_gen : sClk.generation = s.generation := by simp only [sClk, TcpLayerStepClock.stepped_eq]
  have hsClk_owed : sClk.owed = s.owed := by simp only [sClk, TcpLayerStepClock.stepped_eq]
  have hsClk_olen : sClk.owed_len = s.owed_len := by simp only [sClk, TcpLayerStepClock.stepped_eq]
  have hsClk_ost : sClk.owed_start = s.owed_start := by simp only [sClk, TcpLayerStepClock.stepped_eq]
  have hsClk_turn : sClk.turn = s.turn := by simp only [sClk, TcpLayerStepClock.stepped_eq]
  have hsClk_dm : sClk.deferred_mask = s.deferred_mask := by simp only [sClk, TcpLayerStepClock.stepped_eq]
  have hsClk_da : sClk.deferred_at = s.deferred_at := by simp only [sClk, TcpLayerStepClock.stepped_eq]
  have hsClk_rep : sClk.reports_owed = s.reports_owed := by simp only [sClk, TcpLayerStepClock.stepped_eq]
  have hsClk_adv : sClk.advice_owed = s.advice_owed := by simp only [sClk, TcpLayerStepClock.stepped_eq]
  have hslot_iff : ∀ i row, SlotSome mem sClk i row ↔ SlotSome mem s i row := by
    intro i row; unfold SlotSome; rw [hsClk_rows]
  have hto : toHostLog (l ++ [.clockTick t]) = toHostLog l := by
    rw [toHostLog_append]; simp [toHostLog]
  have hnd' : NonDecreasing (l ++ [.clockTick t]) :=
    nonDecreasing_snoc hclk.non_decreasing
      (fun e he te ht => time_le_clock_of_mem now he ht)
      (fun te ht => by simp only [CallsEv.time, Option.some.injEq] at ht; exact ht.symm)
  have hlat' : r.latest (l ++ [.clockTick t]) = t :=
    latest_snoc_at (latest_le_clock l now) rfl
  obtain ⟨ost, host, hlen_o, hrep_o, hnod_o, hab_l, hab_r⟩ := hq.owed_match
  obtain ⟨prs, hprs, hnod_p, hpend_p, hmem_p⟩ := hq.pending_reports_match
  have host' : owedState (l ++ [.clockTick t]) = some ost := by
    unfold owedState at host ⊢; rw [owedFrom_append, host]; rfl
  have hprs' : pendingReports (l ++ [.clockTick t]) = some prs := by
    unfold pendingReports at hprs ⊢; rw [pendingReportsFrom_append, hprs]; rfl
  have unmatched : UnmatchedIcmpOk (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (l ++ [.clockTick t]) := by
    apply unmatchedIcmpOk_append hkept.allowed.2.2.2.2.1
    intro e he time message
    simp only [List.mem_singleton] at he
    subst e
    intro impossible
    cases impossible
  have hallowed' : r.Allowed (l ++ [.clockTick t]) :=
    ⟨by rw [hto]; exact hkept.allowed.1, ⟨ost, host'⟩, ⟨prs, hprs'⟩, hnd', unmatched,
      TcpLayerTopRecoverable.hostChallengeThrottleOk_without_host_limit rfl⟩
  have hkept' : Kept r tcpReading (l ++ [.clockTick t]) (h ++ hs) := by
    refine kept_step hkept hallowed' ?_ ?_ ?_ ?_
    · rw [htb]; simp [r, tcpHostForm, HostCalls.form, CallsEv.below]
    · rw [hta]; simp [r, tcpHostForm, HostCalls.form, CallsEv.above]
    · rw [hup]; simp [r, tcpHostForm, HostCalls.form, CallsEv.up]
    · rw [hdown]; simp [r, tcpHostForm, HostCalls.form, CallsEv.down]
  have ht_ge : s.clock.val ≤ t := by
    have := latest_le_clock (receiveBytes := config.receive_bytes) (key := key) l now
    rw [← hclk.clock_eq] at this; exact this
  have hclk' : ClockInv mem laws config.receive_bytes key sClk (l ++ [.clockTick t]) := by
    refine hclk.frame [.log, .clock] ?_ ?_
    · clock_same
      case clockLe => rw [hsClk_val]; exact ht_ge
      case count => rw [hsClk_rows]
    · clock_rest
      case clock_lt_far => rw [hsClk_val]; exact hclk.call_lt_far now
      case non_decreasing => exact hnd'
      case clock_eq => exact hsClk_val.trans hlat'.symm
      case host_time_le =>
        intro e he ta hta
        rw [hto] at he; rw [hsClk_val]; exact Nat.le_trans (hclk.host_time_le e he ta hta) ht_ge
  have hq' : HostQueueInv mem laws sClk (l ++ [.clockTick t]) :=
    { owed_match := ⟨ost, host', by rw [hsClk_olen]; exact hlen_o,
        by rw [hsClk_owed, hsClk_olen, hsClk_ost]; exact hrep_o, hnod_o,
        fun nm en hmem => by
          obtain ⟨i, row, ends, sq, tos, hop, ts_p, ts_v, ts_e, hs, h1, h2, h3⟩ := hab_l nm en hmem
          exact ⟨i, row, ends, sq, tos, hop, ts_p, ts_v, ts_e, (hslot_iff i row).mpr hs, h1, h2, h3⟩,
        fun i row ends sq tos hop ts_p ts_v ts_e hs hr =>
          hab_r i row ends sq tos hop ts_p ts_v ts_e ((hslot_iff i row).mp hs) hr⟩
      deferred_rows_sync := fun ⟨i, row, hs, h1, h2⟩ => by
        rw [hsClk_dm]; exact hq.deferred_rows_sync ⟨i, row, (hslot_iff i row).mp hs, h1, h2⟩
      deferred_row_logged := fun i row hs h1 h2 => by
        rw [hsClk_da]
        exact List.mem_append_left _ (hq.deferred_row_logged i row ((hslot_iff i row).mp hs) h1 h2)
      deferred_tw_live := fun i row hs h1 h2 => by
        rw [hsClk_da]
        deferred_tw (hq.deferred_tw_live i row ((hslot_iff i row).mp hs) h1 h2)
      deferred_owed_imp := by rw [hsClk_dm, hsClk_olen]; exact hq.deferred_owed_imp
      deferred_mask_bits := by rw [hsClk_dm]; exact hq.deferred_mask_bits
      deferred_at_far := fun h0 => by rw [hsClk_da]; exact hq.deferred_at_far (hsClk_dm ▸ h0)
      reports_owed_sound := fun hf i row hs =>
        hq.reports_owed_sound (hsClk_rep ▸ hf) i row ((hslot_iff i row).mp hs)
      advice_owed_sound := fun hf i row hs =>
        hq.advice_owed_sound (hsClk_adv ▸ hf) i row ((hslot_iff i row).mp hs)
      pending_reports_match := ⟨prs, hprs', hnod_p,
        fun i row hs => hpend_p i row ((hslot_iff i row).mp hs),
        fun nm rep => by
          rw [hmem_p nm rep]
          exact ⟨fun ⟨i, row, hs, h1, h2⟩ => ⟨i, row, (hslot_iff i row).mpr hs, h1, h2⟩,
                 fun ⟨i, row, hs, h1, h2⟩ => ⟨i, row, (hslot_iff i row).mp hs, h1, h2⟩⟩⟩ }
  have hmatch_iff : ∀ nm row inc,
      RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ [.clockTick t]) nm row inc ↔
      RowMatchesInc (bufLaw laws) (runsLaw laws) l nm row inc := by
    intro nm row inc
    constructor <;> intro hm
    · exact { hm with
        in_names := by have h := hm.in_names; rwa [hto] at h
        listen_sync := fun hst => by
          have := hm.listen_sync hst; rwa [hto] at this
        syn_recv_listen_carried := fun h1 h2 h3 => by
          have := hm.syn_recv_listen_carried h1 h2 h3; rwa [hto] at this }
    · exact { hm with
        in_names := by rw [hto]; exact hm.in_names
        listen_sync := fun hst => by
          have := hm.listen_sync hst; rwa [hto]
        syn_recv_listen_carried := fun h1 h2 h3 => by
          have := hm.syn_recv_listen_carried h1 h2 h3; rwa [hto] }
  have hact_iff : ∀ i row inc,
      ActiveRowInc mem laws sClk cs (l ++ [.clockTick t]) i row inc ↔
      ActiveRowInc mem laws s cs l i row inc := by
    intro i row inc
    unfold ActiveRowInc
    rw [hslot_iff, hmatch_iff]
  have howns_iff : ∀ nm inc,
      ActiveRowOwns mem laws sClk (l ++ [.clockTick t]) nm inc ↔
      ActiveRowOwns mem laws s l nm inc := by
    intro nm inc
    unfold ActiveRowOwns
    constructor
    · rintro ⟨i, row, hs, h1, h2, h3⟩
      exact ⟨i, row, (hslot_iff i row).mp hs, h1, h2, (hmatch_iff _ _ _).mp h3⟩
    · rintro ⟨i, row, hs, h1, h2, h3⟩
      exact ⟨i, row, (hslot_iff i row).mpr hs, h1, h2, (hmatch_iff _ _ _).mpr h3⟩
  have hRows' : RowsInv mem laws config key sClk cs (l ++ [.clockTick t]) :=
    (hRows.keep (gen := hsClk_gen) (fun i g hnm => by
        rw [hto] at hnm
        exact hnm)
    { count_ok := by rw [hsClk_rows]; exact hRows.count_ok
      cold_mask_sound := fun i row hs => hRows.cold_mask_sound i row ((hslot_iff i row).mp hs)
      live_no_reset := fun i row hs => hRows.live_no_reset i row ((hslot_iff i row).mp hs)
      live_no_close_report := fun i row hs => hRows.live_no_close_report i row ((hslot_iff i row).mp hs)
      est_fin_none := fun i row hs => hRows.est_fin_none i row ((hslot_iff i row).mp hs)
      est_recv_fin := fun i row hs => hRows.est_recv_fin i row ((hslot_iff i row).mp hs)
      rx_shift_eq := fun i row hs => hRows.rx_shift_eq i row ((hslot_iff i row).mp hs)
      retrans_limits_wf := fun i row hs => hRows.retrans_limits_wf i row ((hslot_iff i row).mp hs)
      syn_una_iss_sync := fun i row hs => hRows.syn_una_iss_sync i row ((hslot_iff i row).mp hs)
      ts_offset_sync := fun i row hs => hRows.ts_offset_sync i row ((hslot_iff i row).mp hs)
      receive_shift_sync := fun i row hs => hRows.receive_shift_sync i row ((hslot_iff i row).mp hs)
      pre_sync_clean := fun i row hs => hRows.pre_sync_clean i row ((hslot_iff i row).mp hs)
      send_max_le_buf := fun i row hs => hRows.send_max_le_buf i row ((hslot_iff i row).mp hs)
      reopen_no_syn_data := by rw [hto]; exact hRows.reopen_no_syn_data
      listen_start_clean := by rw [hto]; exact hRows.listen_start_clean
      all_syns_ws := by rw [hto]; exact hRows.all_syns_ws
      slot_wf := fun i row hs => by
        have hw := hRows.slot_wf i row ((hslot_iff i row).mp hs)
        refine { hw with
            listener := ?_
            connected := ?_ }
        · intro hli
          obtain ⟨hw1, inc, hgl, hm, hg⟩ := hw.listener hli
          exact ⟨hw1, inc, hgl, (hmatch_iff _ _ _).mpr hm, hg⟩
        · intro hft
          rcases hw.connected hft with
            ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16,
             h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, inc, hgl, hm, hg⟩
          exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16,
            h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29,
            inc, hgl, (hmatch_iff _ _ _).mpr hm, hg⟩
      closed_inc_ended := fun nm hnm inc hinc hna => by
        rw [hto] at hnm
        have hna0 : ¬ ActiveRowOwns mem laws s l nm inc := fun h => hna ((howns_iff nm inc).mpr h)
        obtain ⟨h1, h2, h3⟩ := hRows.closed_inc_ended nm hnm inc hinc hna0
        refine ⟨h1, h2, fun hrec' => ?_⟩
        -- Recoverability at `t` implies recoverability at `latest l`:
        have hrec_l : r.Recoverable l (r.latest l) := by
          obtain ⟨ext, hown, hfrom, hfin⟩ := hrec'
          refine ⟨.clockTick t :: ext, ?_, ?_, ?_⟩
          · intro e he; rcases List.mem_cons.mp he with rfl | h0
            · exact ⟨rfl, rfl⟩
            · exact hown e h0
          · intro e he te hte
            rcases List.mem_cons.mp he with rfl | h0
            · simp only [r, tcpHostForm, HostCalls.form, CallsEv.time, Option.some.injEq] at hte
              subst hte; exact latest_le_clock l now
            · rw [hlat'] at hfrom
              exact Nat.le_trans (latest_le_clock l now) (hfrom e h0 te hte)
          · simpa [List.append_assoc] using hfin
        obtain ⟨ha, hf⟩ := h3 hrec_l
        exact ⟨ackDeadlinesOkCalls_append_right ha, finishedAckOkCalls_append_right hf⟩
      unique_tcb := fun i j r1 r2 hne h1 h2 =>
        hRows.unique_tcb i j r1 r2 hne ((hslot_iff i r1).mp h1) ((hslot_iff j r2).mp h2)
      unique_listen := fun i j r1 r2 hne h1 h2 =>
        hRows.unique_listen i j r1 r2 hne ((hslot_iff i r1).mp h1) ((hslot_iff j r2).mp h2)
      reopen_saved_sync := fun i row inc hact =>
        hRows.reopen_saved_sync i row inc ((hact_iff i row inc).mp hact) })
  have hNB' : NotBeforeInv mem laws sClk cs (l ++ [.clockTick t]) :=
    { rto_floor := fun i row inc hact => hNB.rto_floor i row inc ((hact_iff _ _ _).mp hact)
      persist_floor := fun i row inc hact => hNB.persist_floor i row inc ((hact_iff _ _ _).mp hact)
      persist_at_una := fun i row inc hact =>
        (hNB.persist_at_una i row inc ((hact_iff _ _ _).mp hact)).clock_mono (by
          rw [hsClk_val, hclk.clock_eq]; exact latest_le_clock l now)
      time_wait_exact := fun i row inc hact => hNB.time_wait_exact i row inc ((hact_iff _ _ _).mp hact)
      time_wait_only := fun i row hs => hNB.time_wait_only i row ((hslot_iff i row).mp hs)
      user_timeout_valid := fun i row hs => hNB.user_timeout_valid i row ((hslot_iff i row).mp hs)
      idle_positive_and_eligible := fun i row hs => hNB.idle_positive_and_eligible i row ((hslot_iff i row).mp hs)
      idle_deadlines_exact := fun i row hs => hNB.idle_deadlines_exact i row ((hslot_iff i row).mp hs)
      rtt_min_floor := fun i row hs => hNB.rtt_min_floor i row ((hslot_iff i row).mp hs)
      timers_wake_eq := fun i row hs => hNB.timers_wake_eq i row ((hslot_iff i row).mp hs) }
  have hDue' : DueInv mem laws sClk cs (l ++ [.clockTick t]) :=
    { owed_conn_replies := fun i row inc hact => hDue.owed_conn_replies i row inc ((hact_iff _ _ _).mp hact)
      active_open_syn_due := fun i row inc hact hss hnx =>
        (hDue.active_open_syn_due i row inc ((hact_iff _ _ _).mp hact) hss hnx).imp id (fun h2 => ⟨h2.1, h2.2.imp id (fun h3 => by rw [hsClk_val]; omega)⟩)
      ack_deadline_armed := fun i row inc idx rx hact hi hna hun => by
        obtain ⟨h1, h2, h3, h4⟩ := hDue.ack_deadline_armed i row inc idx rx ((hact_iff _ _ _).mp hact) hi hna hun
        refine ⟨h1, h2, h3, ?_⟩
        rcases h4 with ha | ⟨hb1, hb2, hdef⟩ | hc
        · exact Or.inl ha
        · exact Or.inr (Or.inl ⟨hb1, hb2, hdef.imp ackDeferredBelow_append_right (fun hle => by rw [hsClk_val]; omega)⟩)
        · exact Or.inr (Or.inr hc)
      unacked_rto_armed := fun i row inc t0 hact heo => by
        obtain ⟨h1, h2⟩ := hDue.unacked_rto_armed i row inc t0 ((hact_iff _ _ _).mp hact) heo
        refine ⟨h1, ?_⟩
        rcases h2 with h2 | h2 | h2
        · exact Or.inl h2
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr (h2.clock_mono (by rw [hsClk_val]; omega)))
      unacked_retransmit_armed := fun i row inc hact hlt =>
        (hDue.unacked_retransmit_armed i row inc ((hact_iff _ _ _).mp hact) hlt).imp id
          (fun h => h.imp (fun h2 => h2.clock_mono (by rw [hsClk_val]; omega)) id)
      zwp_armed := fun i row inc b hact hpw hpos => by
        obtain ⟨h1, h2⟩ := hDue.zwp_armed i row inc b ((hact_iff _ _ _).mp hact) hpw hpos
        refine ⟨fun heq => ?_, fun hlt => ?_⟩
        · rcases h1 heq with h | h | hrt_zwp | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inl hrt_zwp))
          · exact Or.inr (Or.inr (Or.inr (h.clock_mono (by rw [hsClk_val]; omega))))
        · rcases h2 hlt with h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (h.clock_mono (by rw [hsClk_val]; omega)))
      fin_queued_progress := fun i row inc hact hfq => by
        rcases hDue.fin_queued_progress i row inc ((hact_iff _ _ _).mp hact) hfq with h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr (by rw [hsClk_val]; omega)))
      fin_queued_ready := fun i row inc hact => hDue.fin_queued_ready i row inc ((hact_iff _ _ _).mp hact)
      unsent_progress := fun i row inc hact hft hne hpos heq => by
        rcases hDue.unsent_progress i row inc ((hact_iff _ _ _).mp hact) hft hne hpos heq with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (by rw [hsClk_val]; omega))
      pending_reset_tracked := fun i row hs => hDue.pending_reset_tracked i row ((hslot_iff i row).mp hs)
      pending_report_pullable := fun i row inc hact hnp => by
        rw [hsClk_rep]; exact hDue.pending_report_pullable i row inc ((hact_iff _ _ _).mp hact) hnp }
  have hR' : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (toHostLog (l ++ [.clockTick t])) cs := by
    rw [hto]
    exact hR
  refine ⟨⟨hkept', hclk', hq', ⟨cs, hR', hRows', hNB', hDue'⟩,
    hto.symm ▸ noWireClose, hto.symm ▸ noRttCleared, hto.symm ▸ openFirst⟩, ?_, ?_, hR', hRows', hNB', hDue'⟩
  · intro e he te hte
    simp only [List.mem_singleton] at he; subst he
    simp only [r, tcpHostForm, HostCalls.form, CallsEv.time, Option.some.injEq] at hte
    exact hte.symm
  · exact onTime_of_rel_same_host hclk hclk' hq' hR hRows hRows' hto ht_ge (by rw [hsClk_val]) unmatched

theorem tcpTopRel_clock_step_core
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (hs : List LayerEv)
    (htb : tookBelow tcpReading h hs = [])
    (hta : tookAbove tcpReading h hs = [])
    (hup : ups hs = []) (hdown : downs hs = [])
    (hrel : TcpTopRel mem laws config key s l h) :
    let r := tcpHostForm config.receive_bytes key
    let t := r.clock l now
    let sClk := TcpLayerStepClock.stepped s now
    TcpTopRel mem laws config key sClk (l ++ [.clockTick t]) (h ++ hs) ∧
    r.At t [.clockTick t] ∧
    OnTime r l [.clockTick t] t t := by
  obtain ⟨cs, reads, rows, timers, due⟩ := hrel.witness
  obtain ⟨rel, atTime, onTime, _⟩ :=
    tcpTopRel_clock_step_core_with now hs htb hta hup hdown hrel reads rows timers due
  exact ⟨rel, atTime, onTime⟩

#print axioms tcpTopRel_clock_step_core
#print axioms tcpTopRel_clock_step_core_with
end TcpLayerTopDataArrivePrep
