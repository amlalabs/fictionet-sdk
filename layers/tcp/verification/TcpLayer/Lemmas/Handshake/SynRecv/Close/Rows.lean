import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import Pool
import TcpProtoSpec.SackRecovery
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Data.Arrive.Text.ArriveResetSyncRttSpec
import TcpLayer.Lemmas.Data.Kept.OnTimeSnocHostRefused
import TcpLayer.Lemmas.Data.RelOnTime
import TcpLayer.Lemmas.Handshake.SynRecv.Close.Defs
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Defs
import TcpLayer.Lemmas.Handshake.SynRecv.ToListen
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard

/-! # A passive SYN-RECEIVED row closes at a `toListen` arrival: `RowsInv`, `NotBeforeInv`, `DueInv`

For the step `CloseStep` (`TcpLayerTopHandshakeSynRecvCloseDefs`): the slot
`at_` keeps its record, now CLOSED, and the record's last log (the
SYN-RECEIVED log with the arrival) has ended with no next log.

* `close_reopClean`, `close_listenClean`: `RowsInv.reopen_no_syn_data` and
  `RowsInv.listen_start_clean` after the step. The ended log's LISTEN prefix
  is the SYN-RECEIVED log's, which carries no protocol event
  (`RowMatchesInc.syn_recv_listen_carried`).
* `close_rowsInv`: `RowsInv` after the step. The ended log meets
  `closed_inc_ended`: it has ended (`RxAction.toListen`), owes no reply and has
  no ABORT reset pending; its trace facts come with the step; its timed part
  comes from `closed_inc_ended_timed_of_rowsInv`. The CLOSED slot meets the
  CLOSED clauses of `slot_wf`.
* `close_notBefore`, `close_due`: `NotBeforeInv` and `DueInv` after it; no
  slot is active at `at_`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopHandshakeSynRecvEndNextDefs TcpLayerTopHandshakeSynRecvCloseDefs

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynRecvCloseRows

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
  {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
  {now : U64} {at_ : Usize} {row row2 : conn.Conn Bf Rn}
  {init : List (Inc Msg)} {inc : Inc Msg} {x : Rx} {m : RecvMore}

/-! ## The record's logs after the step -/

theorem close_reopClean (H : CloseStep mem laws config key s s' cs l now at_ row row2 init inc x m)
    (hRows : RowsInv mem laws config key s cs l) :
    ∀ nm0 ∈ names (toHostLog (l ++ [endEv (slotRecordId at_ row) inc.pair x m])),
      ∀ inc0 ∈ closeCs cs (slotRecordId at_ row) init inc x m nm0,
      ∀ y m0, (inc0.start = .reopened ∧
        inc0.carried.getLast? = some (.entry (.received y m0))) →
        y.d.queued = [] ∧ y.seg.header.flags.fin = false := by
  intro nm0 hnm0 inc0 hinc0 y m0 hcar
  have hnm_l := (close_names H nm0).mp hnm0
  rcases close_mem_cases H.cs_nm hinc0 with ⟨rfl, rfl⟩ | ⟨hold, _⟩
  · exact hRows.reopen_no_syn_data _ hnm_l inc (by rw [H.cs_nm]; simp) y m0 hcar
  · exact hRows.reopen_no_syn_data _ hnm_l inc0 hold y m0 hcar

/-- The ended log's LISTEN prefix carries no protocol event. -/
theorem close_inc1_listenClean (H : CloseStep mem laws config key s s' cs l now at_ row row2 init inc x m) :
    proj (entries (startPrefix (endInc inc x m).agreed (endInc inc x m).log)) = [] := by
  have hlog : (endInc inc x m).log = inc.log ++ [.entry (.received x m)] := by
    show inc.carried ++ (inc.own ++ [.entry (.received x m)]) =
      (inc.carried ++ inc.own) ++ [.entry (.received x m)]
    rw [List.append_assoc]
  have hph : phase inc.agreed (proj (entries (inc.log ++ [.entry (.received x m)]))) ≠ .start := by
    rw [← hlog]
    change phase inc.agreed (endInc inc x m).proto ≠ .start
    rw [closeInc_proto]
    refine TcpLayerTopHandshakeSynRecvToListen.phase_ne_start_of_synReceived _ _ _ ?_
    rw [H.match0.phase_eq]; simp [rowPhase, H.syn_recv]
  have hag : (endInc inc x m).agreed = inc.agreed := rfl
  rw [hag, hlog, TcpLayerTopHandshakeSynRecvToListen.startPrefix_snoc _ _ _ hph]
  have hf := H.match0.syn_recv_listen_carried H.syn_recv H.passive H.not_tw
  dsimp only at hf
  obtain ⟨_, _, _, hproj, _⟩ := hf
  simp only [listenCarried, Uniq.entries_append, Uniq.proj_append, List.append_eq_nil_iff] at hproj
  exact hproj.1

theorem close_listenClean (H : CloseStep mem laws config key s s' cs l now at_ row row2 init inc x m)
    (hRows : RowsInv mem laws config key s cs l) :
    ∀ nm0 ∈ names (toHostLog (l ++ [endEv (slotRecordId at_ row) inc.pair x m])),
      Uniq.AllListenStartClean (closeCs cs (slotRecordId at_ row) init inc x m nm0) := by
  intro nm0 hnm0 c hc hns
  have hnm_l := (close_names H nm0).mp hnm0
  rcases close_mem_cases H.cs_nm hc with ⟨rfl, rfl⟩ | ⟨hold, _⟩
  · exact close_inc1_listenClean H
  · exact hRows.listen_start_clean _ hnm_l c hold hns

/-! ## `RowsInv` -/

private theorem runsInv_len_zero {E : Type}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lw : PoolProofs.Lawful eR eM) (r : assemble.Runs E) (hlen : r.len = 0#usize) (lo hi : Nat) :
    TcpLayerSackInv.RunsInv lw r lo hi := by
  have hr : r = { r with len := 0#usize } := by
    cases r; simp only at hlen; subst hlen; rfl
  rw [hr]
  exact TcpLayerTopDataArriveText.runsInv_clear lw r lo hi

theorem close_rowsInv (H : CloseStep mem laws config key s s' cs l now at_ row row2 init inc x m)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hclk' : ClockInv mem laws config.receive_bytes key s'
      (l ++ [endEv (slotRecordId at_ row) inc.pair x m]))
    (hR' : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (toHostLog (l ++ [endEv (slotRecordId at_ row) inc.pair x m]))
      (closeCs cs (slotRecordId at_ row) init inc x m)) :
    RowsInv mem laws config key s' (closeCs cs (slotRecordId at_ row) init inc x m)
      (l ++ [endEv (slotRecordId at_ row) inc.pair x m]) := by
  set nm := slotRecordId at_ row with hnm_def
  have hne_cl : row.state ≠ .Closed := by rw [H.syn_recv]; intro h; cases h
  have hlive_rst : row.reset = .None := hRows.live_no_reset at_ row H.slot hne_cl
  have hrec' : slotRecordId at_ row2 = nm := close_recId H
  have hend1 := close_ended H
  have hother := close_other_id_ne H
  have hslot_cs : ∀ i r0, i ≠ at_ →
      closeCs cs nm init inc x m (slotRecordId i r0) = cs (slotRecordId i r0) :=
    fun i r0 hi => closeCs_ne cs (hother i r0 hi)
  have hreop' := close_reopClean H hRows
  have hlis' := close_listenClean H hRows
  have htimed := fun nm0 (hnm0 : nm0 ∈ names (toHostLog (l ++ [endEv nm inc.pair x m])))
      inc0 (hinc0 : inc0 ∈ closeCs cs nm init inc x m nm0) (hend : ended inc0.proto = true) =>
    TcpLayerTopDataRelOnTime.closed_inc_ended_timed_of_rowsInv hclk' hR' hreop' hlis' hnm0 hinc0 hend
  refine
    { count_ok := ?_, gen_mono := ?_, cold_mask_sound := ?_, live_no_reset := ?_,
      live_no_close_report := ?_, est_fin_none := ?_, est_recv_fin := ?_, rx_shift_eq := ?_, retrans_limits_wf := ?_,
      syn_una_iss_sync := ?_, ts_offset_sync := ?_, receive_shift_sync := ?_,
      pre_sync_clean := ?_, send_max_le_buf := ?_, reopen_no_syn_data := hreop',
      listen_start_clean := hlis', all_syns_ws := ?_, slot_wf := ?_,
      closed_inc_ended := ?_, unique_tcb := ?_, unique_listen := ?_, reopen_saved_sync := ?_ }
  · obtain ⟨n, hc, hle⟩ := hRows.count_ok; exact ⟨n, by rw [H.count]; exact hc, hle⟩
  · intro i r0 g hs' hnm
    have hnm_l := (close_names H _).mp hnm
    rcases close_slot_rel H i r0 hs' with ⟨rfl, rfl⟩ | ⟨_, hs⟩
    · rw [H.generation]; exact hRows.gen_mono i row g H.slot hnm_l
    · exact hRows.gen_mono i r0 g hs hnm_l
  · intro i r0 hs'
    rcases close_slot_rel H i r0 hs' with ⟨rfl, rfl⟩ | ⟨_, hs⟩
    · exact H.cold
    · exact hRows.cold_mask_sound i r0 hs
  · intro i r0 hs' hne0
    rcases close_slot_rel H i r0 hs' with ⟨rfl, rfl⟩ | ⟨_, hs⟩
    · exact absurd H.closed hne0
    · exact hRows.live_no_reset i r0 hs hne0
  · intro i r0 hs' hne0
    rcases close_slot_rel H i r0 hs' with ⟨rfl, rfl⟩ | ⟨_, hs⟩
    · exact absurd H.closed hne0
    · exact hRows.live_no_close_report i r0 hs hne0
  · intro i r0 hs' established
    rcases close_slot_rel H i r0 hs' with ⟨rfl, rfl⟩ | ⟨_, hs⟩
    · rw [H.closed] at established; cases established
    · exact hRows.est_fin_none i r0 hs established
  · intro i r0 hs' established
    rcases close_slot_rel H i r0 hs' with ⟨rfl, rfl⟩ | ⟨_, hs⟩
    · rw [H.closed] at established; cases established
    · exact hRows.est_recv_fin i r0 hs established
  · intro i r0 hs'
    rcases close_slot_rel H i r0 hs' with ⟨rfl, rfl⟩ | ⟨_, hs⟩
    · rw [H.rx_storage]; exact hRows.rx_shift_eq i row H.slot
    · exact hRows.rx_shift_eq i r0 hs
  · intro i r0 hs'
    rcases close_slot_rel H i r0 hs' with ⟨rfl, rfl⟩ | ⟨_, hs⟩
    · rw [H.retrans]; exact hRows.retrans_limits_wf i row H.slot
    · exact hRows.retrans_limits_wf i r0 hs
  · intro i r0 hs' hft0
    rcases close_slot_rel H i r0 hs' with ⟨rfl, rfl⟩ | ⟨_, hs⟩
    · rw [H.closed] at hft0; exact False.elim hft0
    · exact hRows.syn_una_iss_sync i r0 hs hft0
  · intro i r0 hs' hft0
    rcases close_slot_rel H i r0 hs' with ⟨rfl, rfl⟩ | ⟨_, hs⟩
    · rw [H.closed] at hft0; exact False.elim hft0
    · exact hRows.ts_offset_sync i r0 hs hft0
  · intro i r0 hs' hft0
    rcases close_slot_rel H i r0 hs' with ⟨rfl, rfl⟩ | ⟨_, hs⟩
    · rw [H.closed] at hft0; exact False.elim hft0
    · exact hRows.receive_shift_sync i r0 hs hft0
  · intro i r0 hs'
    rcases close_slot_rel H i r0 hs' with ⟨rfl, rfl⟩ | ⟨_, hs⟩
    · have hft : HasFourTuple row.state := by rw [H.syn_recv]; trivial
      have hfw := (hRows.slot_wf i row H.slot).connected hft
      exact ⟨fun _ => by rw [H.recv_edge, H.recv_next]; exact hfw.window_limit,
        (fun h => by rw [H.closed] at h; cases h), (fun h => by rw [H.closed] at h; cases h)⟩
    · exact hRows.pre_sync_clean i r0 hs
  · intro i r0 hs' hft0
    rcases close_slot_rel H i r0 hs' with ⟨rfl, rfl⟩ | ⟨_, hs⟩
    · rw [H.closed] at hft0; exact False.elim hft0
    · exact hRows.send_max_le_buf i r0 hs hft0
  · -- all_syns_ws
    intro nm0 hnm0 inc0 hinc0 hcr
    have hnm_l := (close_names H nm0).mp hnm0
    rcases close_mem_cases H.cs_nm hinc0 with ⟨rfl, rfl⟩ | ⟨hold, _⟩
    · exact H.inc1_syns_ws hcr
    · exact hRows.all_syns_ws _ hnm_l inc0 hold hcr
  · -- slot_wf
    intro i r0 hs'
    rcases close_slot_rel H i r0 hs' with ⟨rfl, rfl⟩ | ⟨hne_i, hs⟩
    · have hwf0 := hRows.slot_wf i row H.slot
      refine ⟨H.rx_wf, H.tx_wf,
        by rw [H.rx_storage]; exact hwf0.recv_storage,
        by rw [H.tx_storage]; exact hwf0.send_storage,
        by rw [H.early_rows]; exact hwf0.early_rows,
        by rw [H.sacked_rows]; exact hwf0.sacked_rows,
        H.sack,
        runsInv_len_zero (runsLaw laws) _ H.early_len _ _,
        by rw [H.ack_delay_ms]; exact hwf0.ack_delay_le,
        by rw [H.challenge_count]; exact Nat.zero_le _,
        by rw [H.keep_alive_ms]; exact hwf0.keep_alive_ms_ok,
        by rw [H.user_timeout_ms]; exact hwf0.user_timeout_ms_ok,
        by rw [H.idle, H.keep_alive_ms, H.user_timeout_ms]; exact hwf0.idle_off_iff,
        (fun _ => ⟨H.owes, by rw [H.timers]; unfold conn.Timers.NONE; rfl, H.deferred_zero⟩),
        (fun h => by rw [H.closed] at h; cases h),
        (fun h => by rw [H.closed] at h; exact False.elim h)⟩
    · have hwf := hRows.slot_wf i r0 hs
      have hcs_eq := hslot_cs i r0 hne_i
      refine { hwf with
          listener := fun hst => ?_
          connected := fun hft0 => ?_ }
      · obtain ⟨hwk, inc0, hgl, hm0, hg⟩ := hwf.listener hst
        exact ⟨hwk, inc0, by rw [hcs_eq]; exact hgl, close_matchOther H i r0 inc0 hne_i hm0, hg⟩
      · obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19,
          b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, inc0, hgl, hm0, hg⟩ :=
          hwf.connected hft0
        exact { (hwf.connected hft0) with
            matched := ⟨inc0, by rw [hcs_eq]; exact hgl, close_matchOther H i r0 inc0 hne_i hm0, hg⟩ }
  · -- closed_inc_ended
    intro nm0 hnm0 inc0 hinc0 hno
    have hnm_l := (close_names H nm0).mp hnm0
    rcases close_mem_cases H.cs_nm hinc0 with ⟨rfl, rfl⟩ | ⟨hold, hinit⟩
    · obtain ⟨net, hnet, htr, hnp⟩ := H.inc1_closed
      refine ⟨hend1, ⟨net, hnet, htr, ?_, ?_, fun _ => hend1, hnp, fun _ => Or.inr hend1,
        fun _ => hend1, fun _ _ _ _ _ => Or.inr (Or.inr hend1), fun _ _ _ _ _ _ _ => Or.inr hend1⟩,
        htimed _ hnm0 _ hinc0 hend1⟩
      · rw [closeInc_proto]
        exact TcpLayerTopHandshakeSynRecvToListen.owedReplies_snoc_toListen inc.agreed inc.proto x H.act
      · rw [closeInc_proto]
        exact TcpLayerTopHandshakeSynRecvToListen.pendingAbort_snoc_received inc.agreed inc.proto x
    · have hno_l : ¬ ActiveRowOwns mem laws s l nm0 inc0 := by
        rintro ⟨i, r0, hs, hne0, hnm_i, hm0⟩
        by_cases hi : i = at_
        · subst hi
          have hr_eq := close_slot_old_eq H hs; subst hr_eq
          have hp := hinit hnm_i.symm
          have hlk := (hR.1 _ hnm_l).2.1
          rw [← hnm_i, H.cs_nm] at hlk
          have hend_t := TcpLayerTopDataRelOnTime.linked_init_ended hlk inc0 hp
          rw [hm0.not_ended] at hend_t; cases hend_t
        · exact hno ⟨i, r0, ((close_slot_fwd H i r0 hs).resolve_left (fun h0 => hi h0.1)).2,
            hne0, hnm_i, by rw [← hnm_i]; exact close_matchOther H i r0 inc0 hi (hnm_i ▸ hm0)⟩
      obtain ⟨hend, hunt, _⟩ := hRows.closed_inc_ended nm0 hnm_l inc0 hold hno_l
      exact ⟨hend, hunt, htimed _ hnm0 _ hinc0 hend⟩
  · -- unique_tcb
    intro i j r1 r2 hne_ij hs1 hs2 hf1 hf2
    rcases close_slot_rel H i r1 hs1 with ⟨rfl, rfl⟩ | ⟨_, h1⟩
    · rw [H.closed] at hf1; exact False.elim hf1
    · rcases close_slot_rel H j r2 hs2 with ⟨rfl, rfl⟩ | ⟨_, h2⟩
      · rw [H.closed] at hf2; exact False.elim hf2
      · exact hRows.unique_tcb i j r1 r2 hne_ij h1 h2 hf1 hf2
  · -- unique_listen
    intro i j r1 r2 hne_ij hs1 hs2 hl1 hl2
    rcases close_slot_rel H i r1 hs1 with ⟨rfl, rfl⟩ | ⟨_, h1⟩
    · rw [H.closed] at hl1; cases hl1
    · rcases close_slot_rel H j r2 hs2 with ⟨rfl, rfl⟩ | ⟨_, h2⟩
      · rw [H.closed] at hl2; cases hl2
      · exact hRows.unique_listen i j r1 r2 hne_ij h1 h2 hl1 hl2
  · -- reopen_saved_sync
    intro i r0 inc0 hact_i hftw
    obtain ⟨hne_i, hact0⟩ := close_active H hRows i r0 inc0 hact_i
    obtain ⟨h1, h2, saved, pre, prev, savedEq, hcs_pre, hrest, hrestSeat⟩ :=
      hRows.reopen_saved_sync i r0 inc0 hact0 hftw
    exact ⟨h1, h2, saved, pre, prev, savedEq, by rw [hslot_cs i r0 hne_i]; exact hcs_pre, hrest, hrestSeat⟩

/-! ## `NotBeforeInv` -/

theorem close_notBefore (H : CloseStep mem laws config key s s' cs l now at_ row row2 init inc x m)
    (hRows : RowsInv mem laws config key s cs l)
    (hNB : NotBeforeInv mem laws s cs l) :
    NotBeforeInv mem laws s' (closeCs cs (slotRecordId at_ row) init inc x m)
      (l ++ [endEv (slotRecordId at_ row) inc.pair x m]) := by
  refine
    { rto_floor := ?_, persist_floor := ?_, persist_at_una := ?_, time_wait_exact := ?_,
      time_wait_only := ?_, user_timeout_valid := ?_, idle_positive_and_eligible := ?_,
      idle_deadlines_exact := ?_, rtt_min_floor := ?_, timers_wake_eq := ?_ }
  · intro i r0 inc0 hact_i hrt
    exact hNB.rto_floor i r0 inc0 (close_active H hRows i r0 inc0 hact_i).2 hrt
  · intro i r0 inc0 hact_i hpe
    exact hNB.persist_floor i r0 inc0 (close_active H hRows i r0 inc0 hact_i).2 hpe
  · intro i r0 inc0 hact_i
    have clock : s.clock.val ≤ s'.clock.val := by rw [H.clk]; omega
    exact (hNB.persist_at_una i r0 inc0 (close_active H hRows i r0 inc0 hact_i).2).clock_mono clock
  · intro i r0 inc0 hact_i htw
    exact hNB.time_wait_exact i r0 inc0 (close_active H hRows i r0 inc0 hact_i).2 htw
  · intro i r0 hs' hne_tw
    rcases close_slot_rel H i r0 hs' with ⟨rfl, rfl⟩ | ⟨_, hs⟩
    · exact ⟨by rw [H.timers]; unfold conn.Timers.NONE; rfl, H.tw_at_far⟩
    · exact hNB.time_wait_only i r0 hs hne_tw
  · intro i r0 hs' hut
    rcases close_slot_rel H i r0 hs' with ⟨rfl, rfl⟩ | ⟨_, hs⟩
    · exact absurd H.user_timeout_at hut
    · exact hNB.user_timeout_valid i r0 hs hut
  · intro i r0 hs' hid
    rcases close_slot_rel H i r0 hs' with ⟨rfl, rfl⟩ | ⟨_, hs⟩
    · rw [H.timers] at hid; unfold conn.Timers.NONE at hid; exact absurd rfl hid
    · exact hNB.idle_positive_and_eligible i r0 hs hid
  · intro i r0 hs'
    rcases close_slot_rel H i r0 hs' with ⟨rfl, rfl⟩ | ⟨_, hs⟩
    · refine ⟨by rw [H.timers, H.keep_alive_at, H.user_timeout_at]; unfold conn.Timers.NONE; simp,
        fun _ => H.keep_alive_owed, fun _ => ⟨H.keep_alive_at, H.user_timeout_at, H.keep_alive_owed⟩,
        fun _ => ⟨?_, ?_⟩, KaOwedDue.of_no H.keep_alive_owed⟩
      · unfold keepAliveDeadline; rw [H.keep_alive_at, H.closed]; simp
      · unfold userTimeoutDeadline; rw [H.user_timeout_at, H.closed]; simp
    · exact hNB.idle_deadlines_exact i r0 hs
  · intro i r0 hs'
    rcases close_slot_rel H i r0 hs' with ⟨rfl, rfl⟩ | ⟨_, hs⟩
    · rw [H.rtt_config]; exact hNB.rtt_min_floor i row H.slot
    · exact hNB.rtt_min_floor i r0 hs
  · intro i r0 hs'
    rcases close_slot_rel H i r0 hs' with ⟨rfl, rfl⟩ | ⟨_, hs⟩
    · rw [H.timers]; unfold conn.Timers.NONE; simp
    · exact hNB.timers_wake_eq i r0 hs

/-! ## `DueInv` -/

theorem close_due (H : CloseStep mem laws config key s s' cs l now at_ row row2 init inc x m)
    (hRows : RowsInv mem laws config key s cs l)
    (hDue : DueInv mem laws s cs l) :
    DueInv mem laws s' (closeCs cs (slotRecordId at_ row) init inc x m)
      (l ++ [endEv (slotRecordId at_ row) inc.pair x m]) := by
  have hne_cl : row.state ≠ .Closed := by rw [H.syn_recv]; intro h; cases h
  have hlive_rst : row.reset = .None := hRows.live_no_reset at_ row H.slot hne_cl
  have hclk_le : s.clock.val ≤ s'.clock.val := by rw [H.clk]; omega
  have hsub : ∀ e ∈ l, e ∈ l ++ [endEv (slotRecordId at_ row) inc.pair x m] :=
    fun _ h => List.mem_append_left _ h
  refine
    { owed_conn_replies := ?_, active_open_syn_due := ?_, ack_deadline_armed := ?_,
      unacked_rto_armed := ?_, unacked_retransmit_armed := ?_, zwp_armed := ?_,
      fin_queued_progress := ?_, fin_queued_ready := ?_, unsent_progress := ?_, pending_reset_tracked := ?_,
      pending_report_pullable := ?_ }
  · intro i r0 inc0 hact_i how
    exact hDue.owed_conn_replies i r0 inc0 (close_active H hRows i r0 inc0 hact_i).2 how
  · intro i r0 inc0 hact_i hss hnx
    exact (hDue.active_open_syn_due i r0 inc0 (close_active H hRows i r0 inc0 hact_i).2 hss hnx).imp id
      (fun h2 => ⟨h2.1, h2.2.imp id (fun h3 => Nat.le_trans h3 (Nat.add_le_add_right hclk_le _))⟩)
  · intro i r0 inc0 idx rx hact_i hidx hneeds hno_ack
    obtain ⟨h1, h2, h3, hdisj⟩ := hDue.ack_deadline_armed i r0 inc0 idx rx
      (close_active H hRows i r0 inc0 hact_i).2 hidx hneeds hno_ack
    refine ⟨h1, h2, h3, ?_⟩
    rcases hdisj with h1' | ⟨ha, hdef, hdb | hle_c⟩ | h3'
    · exact Or.inl h1'
    · exact Or.inr (Or.inl ⟨ha, hdef, Or.inl (TcpLayerTopDataKept.ackDeferredBelow_mono hsub hdb)⟩)
    · exact Or.inr (Or.inl ⟨ha, hdef, Or.inr (Nat.le_trans hle_c hclk_le)⟩)
    · exact Or.inr (Or.inr h3')
  · intro i r0 inc0 t0 hact_i heo
    obtain ⟨hlt, progress⟩ := hDue.unacked_rto_armed i r0 inc0 t0
      (close_active H hRows i r0 inc0 hact_i).2 heo
    exact ⟨hlt, progress.imp id (Or.imp id (fun bound => bound.clock_mono hclk_le))⟩
  · intro i r0 inc0 hact_i hlt
    rcases hDue.unacked_retransmit_armed i r0 inc0 (close_active H hRows i r0 inc0 hact_i).2 hlt with
      h1 | h2 | h3
    · exact Or.inl h1
    · exact Or.inr (Or.inl (h2.clock_mono hclk_le))
    · exact Or.inr (Or.inr h3)
  · intro i r0 inc0 b0 hact_i hpw hbuf
    obtain ⟨equal, ahead⟩ := hDue.zwp_armed i r0 inc0 b0
      (close_active H hRows i r0 inc0 hact_i).2 hpw hbuf
    have carry (bound : RtoProgressClock r0 s.clock) : RtoProgressClock r0 s'.clock :=
      bound.clock_mono hclk_le
    exact ⟨fun h => (equal h).imp id (Or.imp id (Or.imp id carry)),
      fun h => (ahead h).imp id (Or.imp id carry)⟩
  · intro i r0 inc0 hact_i hfin
    rcases hDue.fin_queued_progress i r0 inc0 (close_active H hRows i r0 inc0 hact_i).2 hfin with
      a | b | c | e
    · exact Or.inl a
    · exact Or.inr (Or.inl b)
    · exact Or.inr (Or.inr (Or.inl c))
    · exact Or.inr (Or.inr (Or.inr (by omega)))
  · intro i r0 inc0 hact_i hfin heq hlen
    exact hDue.fin_queued_ready i r0 inc0 (close_active H hRows i r0 inc0 hact_i).2 hfin heq hlen
  · intro i r0 inc0 hact_i hft_i hne_ss hpos heq
    rcases hDue.unsent_progress i r0 inc0 (close_active H hRows i r0 inc0 hact_i).2 hft_i hne_ss hpos
      heq with a | b | c
    · exact Or.inl a
    · exact Or.inr (Or.inl b)
    · exact Or.inr (Or.inr (by omega))
  · intro i r0 hs' hrst
    rcases close_slot_rel H i r0 hs' with ⟨rfl, rfl⟩ | ⟨_, hs⟩
    · exact absurd (H.reset.trans hlive_rst) hrst
    · exact hDue.pending_reset_tracked i r0 hs hrst
  · intro i r0 inc0 hact_i hnp
    obtain ⟨h1, h2⟩ := hDue.pending_report_pullable i r0 inc0
      (close_active H hRows i r0 inc0 hact_i).2 hnp
    exact ⟨h1, by rw [H.reports_owed]; exact h2⟩

end TcpLayerTopHandshakeSynRecvCloseRows
