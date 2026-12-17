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
import TcpLayer.Lemmas.Frame.Rows.Parts
import TcpLayer.Effect.Conn.Constants
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Tcp.Constants
import TcpLayer.Effect.Tcp.New
import TcpLayer.Effect.Conn.ChallengeLimitDefault
import TcpLayer.Effect.Conn.IcmpReportNone
import TcpLayer.Effect.Conn.ReportsEmpty
import TcpLayer.Effect.Conn.RetransLimitsDefault
import TcpLayer.Effect.Conn.SettingsDefault
import TcpLayer.Effect.Conn.TimersNone
import TcpLayer.Lemmas.Cookie.Tag
import TcpLayer.Effect.Cookie.SentAt

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopStart

open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok)

variable {M Bf Rn Rw Ow : Type}

/-- A new TCP host, with the cookie codec of `cookieKey` installed, satisfies
the empty-trace relation at that key and has a cleared flight store in each
seated row. -/
theorem tcp_new_inv_keyed_with_planning_flight
    (mem : memory.Memory M Bf Rn Rw Ow)
    (hBuf : Machines.Storage.SliceLawful
      mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst)
    (hRuns : Machines.Storage.SliceLawful
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst)
    (hRows : Machines.Storage.RowsLawful
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (hOwed : Machines.Storage.SliceLawful
      mem.coreconvertAsRefSelf_OwedSliceOwedInst
      mem.coreconvertAsMutSelf_OwedSliceOwedInst)
    (config : memory.Config) (arenas : memory.Arenas M Bf Rn Rw Ow)
    (key : Std.Array U8 32#usize) (s₀ : Tcp M Bf Rn Rw Ow)
    (start : Tcp.new mem config arenas key = ok (some s₀)) (cookieKey : Option TcpCookieKey) (deviceMtu : Aeneas.Std.U32)
    (range : deviceMtu = 0#u32 ∨ (68 ≤ deviceMtu.val ∧ deviceMtu.val ≤ 65535)) :
    TcpTopRel mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key cookieKey deviceMtu
        { s₀ with cookies := tcpCodecs cookieKey, device_mtu := deviceMtu } [] [] ∧
      RowsPlanningFlightWf ⟨hBuf, hRuns, hRows, hOwed⟩ s₀ ∧ s₀.cookies = none ∧
      s₀.cookieSentAt = none ∧ s₀.device_mtu = 0#u32 ∧
      (∀ i row, SlotSome mem s₀ i row →
        InitialRowFacts ⟨hBuf, hRuns, hRows, hOwed⟩ config row) := by
  let laws : TcpStorageLaws mem := ⟨hBuf, hRuns, hRows, hOwed⟩
  let lwB := bufLaw laws
  let lwE := runsLaw laws
  let lwO := owedLaw laws
  simp only [TcpEffect.Tcp.new_eq] at start
  obtain ⟨mh, hmh, start⟩ := bind_ok_inv start
  have hmhv := max_half_spec hmh
  split at start
  · cases ok_inj start
  · obtain ⟨need, hneed, start⟩ := bind_ok_inv start
    obtain ⟨hneed_rows, hneed_rx, hneed_tx, hneed_runs, -, hneed_owed⟩ := layout_spec hneed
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
          have hrow_facts : ∀ i row' (t : Tcp M Bf Rn Rw Ow),
              SlotSome mem t i row' → t.rows = rows' → InitialRowFacts laws config row' := by
            intro i row' t ⟨n, hn, hi_lt, hrow'⟩ ht
            rw [ht, hcnt'] at hn; obtain rfl := ok_inj hn
            rw [ht] at hrow'
            obtain ⟨row0, hrow0, hres⟩ := hreset_all i hi_lt row' hrow'
            exact initialRowFacts_of_reset laws hneed (hfit_all i hi_lt row0 hrow0) hres
          refine ⟨?_, fun i row slot => (hrow_facts i row _ slot rfl).flight_wf, rfl, rfl, rfl,
            fun i row slot => hrow_facts i row _ slot rfl⟩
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
                case row_now_le => exact fun i row hslot => by rw [(hrow_facts i row _ hslot rfl).now]
                case row_ecn_hold_clock =>
                  intro i row hslot four _ _ _
                  have closed := (hrow_facts i row _ hslot rfl).state
                  rw [closed] at four
                  exact False.elim four
                case row_fresh_isn =>
                  intro i row hslot
                  exact FreshIsnClock.of_closed (hrow_facts i row _ hslot rfl).state
                case clock_lt_far => dsimp only [ClockFld.holds]; rewrite [seq.FAR_eq]; decide
                case cookie_key_sync => rfl
                case cookie_ack_mtu_zero => rfl
                case device_mtu_eq => rfl
                case device_mtu_range => exact range
              host_queue :=
                { owed_match := ⟨OwedState.empty, rfl, rfl, fun _ hk => by simp at hk,
                    .nil, fun _ _ hm => by simp [OwedState.empty] at hm,
                    fun i row _ _ _ _ _ _ _ hslot hrst => by
                      have hr := (hrow_facts i row _ hslot rfl).reset
                      rw [hr] at hrst; cases hrst⟩
                  deferred_rows_sync := by
                    rintro ⟨i, row, hslot, hne, -⟩
                    exact absurd (hrow_facts i row _ hslot rfl).state hne
                  deferred_row_logged := fun i row hslot hne _ =>
                    absurd (hrow_facts i row _ hslot rfl).state hne
                  deferred_tw_live := fun i row hslot hne _ =>
                    absurd (hrow_facts i row _ hslot rfl).state hne
                  deferred_owed_imp := fun h => by simp [DEFERRED_OWED_eq] at h
                  deferred_mask_bits := by
                    change (0#u8 &&& ~~~(DEFERRED_ROWS ||| DEFERRED_OWED)) = 0#u8
                    rewrite [DEFERRED_ROWS_eq, DEFERRED_OWED_eq]; decide
                  deferred_at_far := fun _ => rfl
                  reports_owed_sound := fun _ i row hslot => by
                    rw [(hrow_facts i row _ hslot rfl).reports]
                    simp [conn.Reports.EMPTY_eq]
                  advice_owed_sound := fun _ i row hslot => by
                    rw [(hrow_facts i row _ hslot rfl).retrans]
                    simp [conn.RetransLimits.DEFAULT_eq]
                  pending_reports_match := ⟨[], rfl, List.nodup_nil,
                    fun i row hslot => by
                      have hrep := (hrow_facts i row _ hslot rfl).reports
                      simp [rowPendingReports, hrep, conn.Reports.EMPTY_eq, conn.IcmpReport.NONE_eq],
                    fun _ _ => ⟨fun hm => by simp at hm, fun ⟨i, row, hslot, _, hr⟩ => by
                      have hrep := (hrow_facts i row _ hslot rfl).reports
                      simp [rowPendingReports, hrep, conn.Reports.EMPTY_eq, conn.IcmpReport.NONE_eq] at hr⟩⟩ }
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
              fun _ hm => by simp [toHostLog, names] at hm,
              .nil, fun _ _ _ _ hi => by simp [toHostLog] at hi,
              ⟨fun _ _ _ _ _ hi => by simp [toHostLog] at hi,
                fun _ _ _ _ hi => by simp [toHostLog] at hi⟩⟩
          · -- RowsInv
            refine
              { count_ok := ⟨cnt, hcnt', by rw [← hneed_rows]; exact hcnt_gev⟩
                gen_mono := fun _ _ hm => by simp [toHostLog, names] at hm
                rows := fun i row hslot => (hrow_facts i row _ hslot rfl).rowClauses
                reopen_no_syn_data := fun _ hm => by simp [toHostLog, names] at hm
                listen_start_clean := fun _ hm => by simp [toHostLog, names] at hm
                all_syns_ws := fun _ hm => by simp [toHostLog, names] at hm
                slot_wf := fun i row hslot => by
                  have facts := hrow_facts i row _ hslot rfl
                  refine ⟨facts.recv_ring, facts.send_ring, facts.recv_capacity, facts.send_capacity,
                    facts.early_capacity, facts.sack_capacity, facts.sack_board, facts.early_runs,
                    ?_, ?_, Or.inl facts.keep_alive_ms, Or.inl facts.user_timeout_ms,
                    (by rw [facts.default_settings.2]; exact conn.Settings.DEFAULT_keep_alive_bounds.1),
                    (by rw [facts.default_settings.2]; exact conn.Settings.DEFAULT_keep_alive_bounds.2),
                    by simp [facts.idle, facts.keep_alive_ms, facts.user_timeout_ms], ?_, ?_, ?_, facts.flight_wf.slot⟩
                  · rw [facts.ack_delay]; decide
                  · rw [facts.default_settings.1, facts.default_settings.2]
                    (rewrite [conn.ChallengeLimit.DEFAULT_eq]; rewrite [conn.Settings.DEFAULT_eq]; rewrite [conn.DEFAULT_CHALLENGE_LIMIT_eq])
                    decide
                  · intro _
                    refine ⟨by rw [facts.owes, facts.reset],
                      by rw [facts.timers]; simp [conn.Timers.NONE_eq],
                      by rw [facts.cold_mask]; simp [conn.COLD_DEFERRED_eq]⟩
                  · intro hlis; rw [facts.state] at hlis; cases hlis
                  · intro hft; rw [facts.state] at hft; exact False.elim hft
                closed_inc_ended := fun _ hm => by simp [toHostLog, names] at hm
                unique_tcb := fun _ _ r1 _ _ hs1 _ hft1 => by
                  have hst := (hrow_facts _ r1 _ hs1 rfl).state
                  rw [hst] at hft1; exact False.elim hft1
                reopen_saved_sync := fun i row _ hact =>
                  absurd (hrow_facts i row _ hact.1 rfl).state hact.2.1
                handOffs_complete := TcpLayerTopFrameToListen.handOffsComplete_nil
                handoff_recipient := fun i row _ active _ =>
                  absurd (hrow_facts i row _ active.1 rfl).state active.2.1
                handoff_isn_floor := fun _ _ _ _ _ _ _ _ _ close => by simp [toHostLog] at close }
          · -- NotBeforeInv
            refine
              { rto_floor := fun i row _ hact =>
                  absurd (hrow_facts i row _ hact.1 rfl).state hact.2.1
                persist_floor := fun i row _ hact =>
                  absurd (hrow_facts i row _ hact.1 rfl).state hact.2.1
                persist_at_una := fun i row _ hact =>
                  absurd (hrow_facts i row _ hact.1 rfl).state hact.2.1
                time_wait_exact := fun i row _ hact =>
                  absurd (hrow_facts i row _ hact.1 rfl).state hact.2.1
                time_wait_only := fun i row hslot _ => by
                  have htim := (hrow_facts i row _ hslot rfl).timers
                  have htwf := (hrow_facts i row _ hslot rfl).tw_at_far
                  exact ⟨by rw [htim]; simp [conn.Timers.NONE_eq], htwf⟩
                user_timeout_valid := fun i row hslot hne => by
                  have huta := (hrow_facts i row _ hslot rfl).user_timeout_at
                  exact absurd huta hne
                idle_positive_and_eligible := fun i row hslot hne => by
                  have htim := (hrow_facts i row _ hslot rfl).timers
                  rw [htim] at hne; simp [conn.Timers.NONE_eq] at hne
                idle_deadlines_exact := fun i row hslot => by
                  have htim := (hrow_facts i row _ hslot rfl).timers
                  have hidle := (hrow_facts i row _ hslot rfl).idle
                  have hkaa := (hrow_facts i row _ hslot rfl).keep_alive_at
                  have huta := (hrow_facts i row _ hslot rfl).user_timeout_at
                  have hkao := (hrow_facts i row _ hslot rfl).keep_alive_owed
                  refine ⟨by rw [htim, hkaa, huta]; simp [conn.Timers.NONE_eq],
                    fun _ => hkao, fun _ => ⟨hkaa, huta, hkao⟩, (fun hon => by rw [hidle] at hon; cases hon),
                    KaOwedDue.of_no hkao⟩
                rtt_min_floor := fun i row hslot => by
                  have hrc := (hrow_facts i row _ hslot rfl).rtt_config
                  exact ⟨by rw [hrc]; decide, hrc⟩
                timers_wake_eq := fun i row hslot => by
                  have htim := (hrow_facts i row _ hslot rfl).timers
                  rw [htim]; simp [conn.Timers.NONE_eq] }
          · -- DueInv
            refine
              { owed_conn_replies := fun i row _ hact =>
                  absurd (hrow_facts i row _ hact.1 rfl).state hact.2.1
                active_open_syn_due := fun i row _ hact =>
                  absurd (hrow_facts i row _ hact.1 rfl).state hact.2.1
                ack_deadline_armed := fun i row _ _ _ hact =>
                  absurd (hrow_facts i row _ hact.1 rfl).state hact.2.1
                unacked_rto_armed := fun i row _ _ hact =>
                  absurd (hrow_facts i row _ hact.1 rfl).state hact.2.1
                unacked_retransmit_armed := fun i row _ hact =>
                  absurd (hrow_facts i row _ hact.1 rfl).state hact.2.1
                zwp_armed := fun i row _ _ hact =>
                  absurd (hrow_facts i row _ hact.1 rfl).state hact.2.1
                fin_queued_progress := fun i row _ hact =>
                  absurd (hrow_facts i row _ hact.1 rfl).state hact.2.1
                fin_queued_ready := fun i row _ hact =>
                  absurd (hrow_facts i row _ hact.1 rfl).state hact.2.1
                unsent_progress := fun i row _ hact =>
                  absurd (hrow_facts i row _ hact.1 rfl).state hact.2.1
                pending_reset_tracked := fun i row hslot hne => by
                  have hrst := (hrow_facts i row _ hslot rfl).reset
                  exact absurd hrst hne
                pending_report_pullable := fun i row _ hact =>
                  absurd (hrow_facts i row _ hact.1 rfl).state hact.2.1 }
        · cases ok_inj start

/-- A new TCP host satisfies the empty-trace relation with no cookie key and has
a cleared flight store in each seated row. -/
theorem tcp_new_inv_with_planning_flight
    (mem : memory.Memory M Bf Rn Rw Ow)
    (hBuf : Machines.Storage.SliceLawful
      mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst)
    (hRuns : Machines.Storage.SliceLawful
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst)
    (hRows : Machines.Storage.RowsLawful
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (hOwed : Machines.Storage.SliceLawful
      mem.coreconvertAsRefSelf_OwedSliceOwedInst
      mem.coreconvertAsMutSelf_OwedSliceOwedInst)
    (config : memory.Config) (arenas : memory.Arenas M Bf Rn Rw Ow)
    (key : Std.Array U8 32#usize) (s₀ : Tcp M Bf Rn Rw Ow)
    (start : Tcp.new mem config arenas key = ok (some s₀)) :
    TcpTopRel mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key none 0#u32 s₀ [] [] ∧
      RowsPlanningFlightWf ⟨hBuf, hRuns, hRows, hOwed⟩ s₀ := by
  obtain ⟨host, flight, noCodec, -, zeroMtu, -⟩ :=
    tcp_new_inv_keyed_with_planning_flight mem hBuf hRuns hRows hOwed config arenas key s₀ start none 0#u32 (Or.inl rfl)
  have same : { s₀ with cookies := tcpCodecs none, device_mtu := 0#u32 } = s₀ := by
    rw [tcpCodecs_none, ← noCodec, ← zeroMtu]
  rw [same] at host
  exact ⟨host, flight⟩

theorem tcp_new_inv_with_flight
    (mem : memory.Memory M Bf Rn Rw Ow)
    (hBuf : Machines.Storage.SliceLawful
      mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst)
    (hRuns : Machines.Storage.SliceLawful
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst)
    (hRows : Machines.Storage.RowsLawful
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (hOwed : Machines.Storage.SliceLawful
      mem.coreconvertAsRefSelf_OwedSliceOwedInst
      mem.coreconvertAsMutSelf_OwedSliceOwedInst)
    (config : memory.Config) (arenas : memory.Arenas M Bf Rn Rw Ow)
    (key : Std.Array U8 32#usize) (s₀ : Tcp M Bf Rn Rw Ow)
    (start : Tcp.new mem config arenas key = ok (some s₀)) :
    TcpTopRel mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key none 0#u32 s₀ [] [] ∧
      RowsFlightWf ⟨hBuf, hRuns, hRows, hOwed⟩ s₀ := by
  obtain ⟨host, flight⟩ :=
    tcp_new_inv_with_planning_flight mem hBuf hRuns hRows hOwed config arenas key s₀ start
  exact ⟨host, flight.bounds⟩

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
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (hOwed : Machines.Storage.SliceLawful
      mem.coreconvertAsRefSelf_OwedSliceOwedInst
      mem.coreconvertAsMutSelf_OwedSliceOwedInst)
    (config : memory.Config) (arenas : memory.Arenas M Bf Rn Rw Ow)
    (key : Std.Array U8 32#usize) (s₀ : Tcp M Bf Rn Rw Ow)
    (start : Tcp.new mem config arenas key = ok (some s₀)) :
    TcpTopRel mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key none 0#u32 s₀ [] [] := by
  obtain ⟨host, _⟩ := tcp_new_inv_with_flight mem hBuf hRuns hRows hOwed config arenas key s₀ start
  exact host

#print axioms tcp_new_inv
end TcpLayerTopStart
