import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSerialEquivalence
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.ClockFrame
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Start.ResetClosedInPlaceSpec

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopStart

open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok)

variable {M Bf Rn Rw Ow : Type}

/-- For every configuration `config`, arenas `arenas`, and ISN key `key` accepted
by `Tcp.new`, under ONLY the four `StorageLaws` (`SliceLawful` × 3 + `RowsLawful`),
the constructed host `s₀` satisfies `TcpTopRel` on the empty log `[]` and empty
history `[]`. -/
theorem tcp_new_inv
    (mem : memory.Memory M Bf Rn Rw Ow)
    (hBuf : Machines.Storage.SliceLawful
      mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst)
    (hRuns : Machines.Storage.SliceLawful
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst)
    (hRows : Machines.Storage.RowsLawful
      mem.fictionet_corelayerRowsSelf_RowsConnInst)
    (hOwed : Machines.Storage.SliceLawful
      mem.coreconvertAsRefSelf_OwedSliceOwedInst
      mem.coreconvertAsMutSelf_OwedSliceOwedInst)
    (config : memory.Config) (arenas : memory.Arenas M Bf Rn Rw Ow)
    (key : Std.Array U8 32#usize) (s₀ : Tcp M Bf Rn Rw Ow)
    (start : Tcp.new mem config arenas key = ok (some s₀)) :
    TcpTopRel mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key s₀ [] [] := by
  let laws : TcpStorageLaws mem := ⟨hBuf, hRuns, hRows, hOwed⟩
  let lwB := bufLaw laws
  let lwE := runsLaw laws
  let lwO := owedLaw laws
  unfold Tcp.new at start
  obtain ⟨mh, hmh, start⟩ := bind_ok_inv start
  have hmhv := max_half_spec hmh
  split at start
  · cases ok_inj start
  · obtain ⟨need, hneed, start⟩ := bind_ok_inv start
    obtain ⟨hneed_rows, hneed_rx, hneed_tx, hneed_runs, hneed_owed⟩ := layout_spec hneed
    obtain ⟨cnt, hcnt, start⟩ := bind_ok_inv start
    split at start
    · cases ok_inj start
    · rename_i hcnt_ge
      have hcnt_gev : need.rows.val ≤ cnt.val := by
        have : ¬ (cnt.val < need.rows.val) := hcnt_ge; omega
      obtain ⟨os, hos, start⟩ := bind_ok_inv start
      have hos_eq : os = lwO.view arenas.owed := by
        rw [lwO.as_ref] at hos; exact (ok_inj hos).symm
      subst hos_eq
      dsimp only at start
      split at start
      · cases ok_inj start
      · rename_i howed_ok
        simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at howed_ok
        have howed_pos : 0 < (lwO.view arenas.owed).length := by
          have hne0 : Slice.len (lwO.view arenas.owed) ≠ 0#usize := howed_ok.1.2
          have : (Slice.len (lwO.view arenas.owed)).val ≠ 0 := fun h0 =>
            hne0 (UScalar.eq_of_val_eq (by simpa using h0))
          rw [Slice.len_val] at this; omega
        have howed_le : (lwO.view arenas.owed).length ≤ Usize.max / 2 := by
          have hngt : ¬ (mh.val < (Slice.len (lwO.view arenas.owed)).val) := howed_ok.2
          rw [Slice.len_val, hmhv] at hngt; omega
        obtain ⟨bfit, hbfit, start⟩ := bind_ok_inv start
        split at start
        · rename_i hbfit_true
          subst hbfit_true
          obtain ⟨rows', hreset, start⟩ := bind_ok_inv start
          obtain rfl := Option.some.inj (ok_inj start)
          have hfit_all := buffers_fit_spec lwB lwE hcnt hbfit
          obtain ⟨hcnt', hreset_all⟩ := reset_rows_spec hRows hcnt hreset
          -- Extract per-row facts for every present slot of `s₀`.
          have hrow_facts : ∀ i row',
              SlotSome mem
                { rows := rows', owed := arenas.owed, owed_start := 0#usize,
                  owed_len := 0#usize, key := key, turn := 0#usize,
                  prepared := Prepared.Nothing, built := output.Built.NONE,
                  reports_owed := false, advice_owed := false,
                  deferred_mask := 0#u8, deferred_at := seq.FAR,
                  clock := 0#u64, link_mtu := (0#u32, 0#u32) }
                i row' →
              InitialRowFacts laws config row' := by
            intro i row' ⟨n, hn, hi_lt, hrow'⟩
            rw [hcnt'] at hn; obtain rfl := ok_inj hn
            obtain ⟨row0, hrow0, hres⟩ := hreset_all i hi_lt row' hrow'
            obtain ⟨hrx_ge, hrx_le, htx_ge, htx_le, he_ge, hs_ge, hsh_eq⟩ := hfit_all i hi_lt row0 hrow0
            obtain ⟨hst, howes, hcm, hnow, had, htim, hrst, hrep, hchal,
              hrx_st, hrx_s0, hrx_l0, htx_st, htx_s0, htx_l0,
              he_st, he_l0, hs_st, hs_l0, -, -, hrnext, hredge, hka, hut, hkaa, huta, htwf, hidle, hkao, hrm, hret, hcms⟩ :=
              reset_closed_in_place_spec _ _ _ _ row0 row' hres
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
              hst, howes, hcm, hnow, had, htim, hrst, hrep, hchal, hka, hut, hidle, hcms,
              by rw [hrx_st, ← hneed_rx]; exact hsh_eq,
              by rw [hrnext, hredge]; omega, hkaa, huta, htwf, hkao, hrm, hret⟩
            · -- RingWf recv
              refine ⟨by rw [hrx_st]; exact hrx_le, by rw [hrx_l0]; exact Nat.zero_le _,
                fun hp => by rw [hrx_s0]; exact hp, fun _ => ⟨by simp [hrx_s0], by simp [hrx_l0]⟩⟩
            · -- RingWf send
              refine ⟨by rw [htx_st]; exact htx_le, by rw [htx_l0]; exact Nat.zero_le _,
                fun hp => by rw [htx_s0]; exact hp, fun _ => ⟨by simp [htx_s0], by simp [htx_l0]⟩⟩
            · rw [hrx_st, ← hneed_rx]; exact hrx_ge
            · rw [htx_st, ← hneed_tx]; exact htx_ge
            · rw [he_st, ← hneed_runs]; exact he_ge
            · rw [hs_st, ← hneed_runs]; exact hs_ge
            · exact ⟨by rw [hs_l0]; exact Nat.zero_le _,
                by rw [hs_l0]; trivial,
                fun _ hx => by rw [hs_l0] at hx; simp [TcpLayerSackInv.boardOf] at hx⟩
            · exact ⟨by rw [he_l0]; exact Nat.zero_le _,
                by rw [he_l0]; trivial,
                fun _ hx => by rw [he_l0] at hx; simp [TcpLayerSackInv.boardOf] at hx⟩
          -- Assemble `TcpTopInv`!
          refine
            { kept := ⟨HostCalls.form_allowed_nil, rfl, rfl, .nil, .nil⟩
              clock_inv := by
                refine ClockInv.ofFields fun f => ?_
                cases f
                case key_eq => rfl
                case non_decreasing => exact .nil
                case clock_eq => rfl
                case host_time_le => exact fun _ hm => by simp [toHostLog] at hm
                case owed_cap_pos => exact howed_pos
                case owed_cap_ok => exact howed_le
                case owed_len_le => dsimp only [ClockFld.holds]; simp
                case owed_start_lt => dsimp only [ClockFld.holds]; simpa using howed_pos
                case turn_bound => exact fun n _ hpos => by simpa using hpos
                case deferred_clock => exact fun hne => absurd rfl hne
                case row_now_le => exact fun i row hslot => by rw [(hrow_facts i row hslot).now]
                case row_ecn_hold_clock =>
                  intro i row hslot four _ _ _
                  have closed := (hrow_facts i row hslot).state
                  rw [closed] at four
                  exact False.elim four
                case row_fresh_isn =>
                  intro i row hslot
                  exact FreshIsnClock.of_closed (hrow_facts i row hslot).state
                case clock_lt_far => dsimp only [ClockFld.holds]; unfold seq.FAR; decide
              host_queue :=
                { owed_match := ⟨OwedState.empty, rfl, rfl, fun _ hk => by simp at hk,
                    .nil, fun _ _ hm => by simp [OwedState.empty] at hm,
                    fun i row _ _ _ _ _ _ _ hslot hrst => by
                      have hr := (hrow_facts i row hslot).reset
                      rw [hr] at hrst; cases hrst⟩
                  deferred_rows_sync := by
                    rintro ⟨i, row, hslot, hne, -⟩
                    exact absurd (hrow_facts i row hslot).state hne
                  deferred_row_logged := fun i row hslot hne _ =>
                    absurd (hrow_facts i row hslot).state hne
                  deferred_tw_live := fun i row hslot hne _ =>
                    absurd (hrow_facts i row hslot).state hne
                  deferred_owed_imp := fun h => by simp [DEFERRED_OWED] at h
                  deferred_mask_bits := by
                    change (0#u8 &&& ~~~(DEFERRED_ROWS ||| DEFERRED_OWED)) = 0#u8
                    unfold DEFERRED_ROWS DEFERRED_OWED; decide
                  deferred_at_far := fun _ => rfl
                  reports_owed_sound := fun _ i row hslot => by
                    rw [(hrow_facts i row hslot).reports]
                    simp [conn.Reports.EMPTY]
                  advice_owed_sound := fun _ i row hslot => by
                    rw [(hrow_facts i row hslot).retrans]
                    simp [conn.RetransLimits.DEFAULT]
                  pending_reports_match := ⟨[], rfl, List.nodup_nil,
                    fun i row hslot => by
                      have hrep := (hrow_facts i row hslot).reports
                      simp [rowPendingReports, hrep, conn.Reports.EMPTY, conn.IcmpReport.NONE],
                    fun _ _ => ⟨fun hm => by simp at hm, fun ⟨i, row, hslot, _, hr⟩ => by
                      have hrep := (hrow_facts i row hslot).reports
                      simp [rowPendingReports, hrep, conn.Reports.EMPTY, conn.IcmpReport.NONE] at hr⟩⟩ }
              witness := ⟨fun _ => [], ?_, ?_, ?_, ?_⟩
              no_wire_close := NoWireClose.nil
              no_rtt_cleared := NoRttClearLog.nil
              open_first := OpenFirstLog.nil }
          · -- HostReads [] (fun _ => [])
            refine ⟨fun _ hm => by simp [toHostLog, names] at hm, ?_⟩
            refine ⟨fun _ _ hi => by simp [toHostLog] at hi,
              ⟨fun _ _ _ hi => by simp [toHostLog] at hi,
               fun _ _ _ _ hi => by simp [toHostLog] at hi⟩,
              fun _ _ _ _ _ hm => by simp [recordAt, stateOf, current] at hm,
              fun _ _ _ _ _ _ _ _ hi => by simp [toHostLog] at hi,
              fun _ _ _ _ _ _ hm => by simp [recordAt, stateOf, current] at hm,
              fun _ hm => by simp [toHostLog, names] at hm,
              .nil⟩
          · -- RowsInv
            refine
              { count_ok := ⟨cnt, hcnt', by rw [← hneed_rows]; exact hcnt_gev⟩
                gen_mono := fun _ _ _ _ hm => by simp [toHostLog, names] at hm
                cold_mask_sound := fun i row hslot =>
                  (hrow_facts i row hslot).cold_mask_sound
                live_no_reset := fun i row hslot _ =>
                  (hrow_facts i row hslot).reset
                live_no_close_report := fun i row hslot hne =>
                  absurd (hrow_facts i row hslot).state hne
                est_fin_none := fun i row hslot established => by
                  rw [(hrow_facts i row hslot).state] at established
                  cases established
                est_recv_fin := fun i row hslot established => by
                  rw [(hrow_facts i row hslot).state] at established
                  cases established
                rx_shift_eq := fun i row hslot =>
                  (hrow_facts i row hslot).receive_shift
                retrans_limits_wf := fun i row hslot => by
                  rw [(hrow_facts i row hslot).retrans]
                  unfold conn.RetransLimits.DEFAULT conn.MIN_R2_SYN_MS
                  rfl
                syn_una_iss_sync := fun i row hslot hft => by
                  have hst := (hrow_facts i row hslot).state
                  rw [hst] at hft; exact False.elim hft
                ts_offset_sync := fun i row hslot hft => by
                  have hst := (hrow_facts i row hslot).state
                  rw [hst] at hft; exact False.elim hft
                receive_shift_sync := fun i row hslot hft => by
                  have hst := (hrow_facts i row hslot).state
                  rw [hst] at hft; exact False.elim hft
                pre_sync_clean := fun i row hslot => by
                  have hst := (hrow_facts i row hslot).state
                  have hedge := (hrow_facts i row hslot).receive_span
                  simp [hst, hedge]
                send_max_le_buf := fun i row hslot hft => by
                  have hst := (hrow_facts i row hslot).state
                  rw [hst] at hft; exact False.elim hft
                reopen_no_syn_data := fun _ hm => by simp [toHostLog, names] at hm
                listen_start_clean := fun _ hm => by simp [toHostLog, names] at hm
                all_syns_ws := fun _ hm => by simp [toHostLog, names] at hm
                slot_wf := fun i row hslot => by
                  have facts := hrow_facts i row hslot
                  refine ⟨facts.recv_ring, facts.send_ring, facts.recv_capacity, facts.send_capacity,
                    facts.early_capacity, facts.sack_capacity, facts.sack_board, facts.early_runs,
                    ?_, ?_, Or.inl facts.keep_alive_ms, Or.inl facts.user_timeout_ms,
                    by simp [facts.idle, facts.keep_alive_ms, facts.user_timeout_ms], ?_, ?_, ?_⟩
                  · rw [facts.ack_delay]; decide
                  · rw [facts.default_settings.1, facts.default_settings.2]
                    unfold conn.ChallengeLimit.DEFAULT conn.Settings.DEFAULT conn.DEFAULT_CHALLENGE_LIMIT
                    decide
                  · intro _
                    refine ⟨by rw [facts.owes, facts.reset],
                      by rw [facts.timers]; simp [conn.Timers.NONE],
                      by rw [facts.cold_mask]; simp [conn.COLD_DEFERRED]⟩
                  · intro hlis; rw [facts.state] at hlis; cases hlis
                  · intro hft; rw [facts.state] at hft; exact False.elim hft
                closed_inc_ended := fun _ hm => by simp [toHostLog, names] at hm
                unique_tcb := fun _ _ r1 _ _ hs1 _ hft1 => by
                  have hst := (hrow_facts _ r1 hs1).state
                  rw [hst] at hft1; exact False.elim hft1
                unique_listen := fun _ _ r1 _ _ hs1 _ hlis1 => by
                  have hst := (hrow_facts _ r1 hs1).state
                  rw [hst] at hlis1; cases hlis1
                reopen_saved_sync := fun i row _ hact =>
                  absurd (hrow_facts i row hact.1).state hact.2.1 }
          · -- NotBeforeInv
            refine
              { rto_floor := fun i row _ hact =>
                  absurd (hrow_facts i row hact.1).state hact.2.1
                persist_floor := fun i row _ hact =>
                  absurd (hrow_facts i row hact.1).state hact.2.1
                persist_at_una := fun i row _ hact =>
                  absurd (hrow_facts i row hact.1).state hact.2.1
                time_wait_exact := fun i row _ hact =>
                  absurd (hrow_facts i row hact.1).state hact.2.1
                time_wait_only := fun i row hslot _ => by
                  have htim := (hrow_facts i row hslot).timers
                  have htwf := (hrow_facts i row hslot).tw_at_far
                  exact ⟨by rw [htim]; simp [conn.Timers.NONE], htwf⟩
                user_timeout_valid := fun i row hslot hne => by
                  have huta := (hrow_facts i row hslot).user_timeout_at
                  exact absurd huta hne
                idle_positive_and_eligible := fun i row hslot hne => by
                  have htim := (hrow_facts i row hslot).timers
                  rw [htim] at hne; simp [conn.Timers.NONE] at hne
                idle_deadlines_exact := fun i row hslot => by
                  have htim := (hrow_facts i row hslot).timers
                  have hidle := (hrow_facts i row hslot).idle
                  have hkaa := (hrow_facts i row hslot).keep_alive_at
                  have huta := (hrow_facts i row hslot).user_timeout_at
                  have hkao := (hrow_facts i row hslot).keep_alive_owed
                  refine ⟨by rw [htim, hkaa, huta]; simp [conn.Timers.NONE],
                    fun _ => hkao, fun _ => ⟨hkaa, huta, hkao⟩, (fun hon => by rw [hidle] at hon; cases hon),
                    KaOwedDue.of_no hkao⟩
                rtt_min_floor := fun i row hslot => by
                  have hrc := (hrow_facts i row hslot).rtt_config
                  exact ⟨by rw [hrc]; decide, hrc⟩
                timers_wake_eq := fun i row hslot => by
                  have htim := (hrow_facts i row hslot).timers
                  rw [htim]; simp [conn.Timers.NONE] }
          · -- DueInv
            refine
              { owed_conn_replies := fun i row _ hact =>
                  absurd (hrow_facts i row hact.1).state hact.2.1
                active_open_syn_due := fun i row _ hact =>
                  absurd (hrow_facts i row hact.1).state hact.2.1
                ack_deadline_armed := fun i row _ _ _ hact =>
                  absurd (hrow_facts i row hact.1).state hact.2.1
                unacked_rto_armed := fun i row _ _ hact =>
                  absurd (hrow_facts i row hact.1).state hact.2.1
                unacked_retransmit_armed := fun i row _ hact =>
                  absurd (hrow_facts i row hact.1).state hact.2.1
                zwp_armed := fun i row _ _ hact =>
                  absurd (hrow_facts i row hact.1).state hact.2.1
                fin_queued_progress := fun i row _ hact =>
                  absurd (hrow_facts i row hact.1).state hact.2.1
                fin_queued_ready := fun i row _ hact =>
                  absurd (hrow_facts i row hact.1).state hact.2.1
                unsent_progress := fun i row _ hact =>
                  absurd (hrow_facts i row hact.1).state hact.2.1
                pending_reset_tracked := fun i row hslot hne => by
                  have hrst := (hrow_facts i row hslot).reset
                  exact absurd hrst hne
                pending_report_pullable := fun i row _ hact =>
                  absurd (hrow_facts i row hact.1).state hact.2.1 }
        · cases ok_inj start

#print axioms tcp_new_inv
end TcpLayerTopStart
