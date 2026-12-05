import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import Endpoints
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Close.Frame
import TcpLayer.Lemmas.Close.Log
import TcpLayer.Lemmas.Handshake.StatusSet.Setting
import TcpLayer.Lemmas.Handshake.StatusSet.StepLocal.StepLocalSetting
import TcpLayer.Lemmas.RowsInvPlus.Host.Common
import TcpLayer.Lemmas.RowsInvPlus.Kit
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Tick.Slot
import TcpLayer.Inv.TopInv.RowsInvKeep

/-! # TcpLayerTopRowsInvPlusHost: the implementation-local setting step -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopRowsInvPlus
open TcpLayerTopRowsInvPlusSteps
open TcpLayerScoreboard (ok_inj bind_ok_inv ok_of_spec)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopRowsInvPlusHost

section StatusSet
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- `TcpTopInvPlus` lift for `TcpLayerTopHandshakeStatusSet.step_local_setting`
when `row' = { row with now := row'.now }` (covers both `R1Ms` and `HopLimit (Set 0)`). -/
theorem step_local_setting_bump_plus
    {s s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now eff : U64) (nm : fictionet_interface_streams.tcp.TcpName)
    (setting : fictionet_interface_streams.tcp.TcpSetting) (data : Slice U8)
    (row : conn.Conn Bf Rn) (i_now : U64)
    (H : TcpTopInvPlus mem laws config key s l h)
    (heff : eff.val = max s.clock.val (callTime now))
    (hslot : SlotSome mem s nm.row row)
    (hgen : row.generation = nm.generation)
    (hne_cl : row.state ≠ .Closed)
    (hfields :
      s'.owed = s.owed ∧ s'.owed_start = s.owed_start ∧ s'.owed_len = s.owed_len ∧
      s'.key = s.key ∧ s'.turn = s.turn ∧ s'.prepared = s.prepared ∧ s'.built = s.built ∧
      s'.reports_owed = s.reports_owed ∧ s'.advice_owed = s.advice_owed ∧
      s'.deferred_mask = s.deferred_mask ∧ s'.deferred_at = s.deferred_at ∧ s'.clock = eff)
    (hcnt_eq : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows)
    (hrow_eq : ∀ j, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows j =
      if j = nm.row then ok (some { row with now := i_now })
      else mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j)
    (hwf : TcpLayerTopHandshakeStatusSet.SettingWf { row with now := i_now } { row with now := i_now } setting)
    (hnow_ge : row.now.val ≤ i_now.val) (hnow_le : i_now.val ≤ eff.val)
    (hask : tcpSettingAsk setting = .setLocal)
    (hhost_gen : s'.generation = s.generation := by first | rfl | assumption) :
    let r := tcpHostForm config.receive_bytes key
    let t := r.clock l now
    let ev : CallsEv Msg := .localSetting t (tcpNameId nm)
    let xs : List LayerEv := [.above (.call (.Set nm setting, data)), .up (.answer (.Taken, []))]
    TcpTopInvPlus mem laws config key s' (l ++ [ev]) (h ++ xs) ∧
    r.At t [ev] ∧ OnTime r l [ev] t t := by
  let r := tcpHostForm config.receive_bytes key
  let t := r.clock l now
  let ev : CallsEv Msg := .localSetting t (tcpNameId nm)
  let xs : List LayerEv := [.above (.call (.Set nm setting, data)), .up (.answer (.Taken, []))]
  obtain ⟨hRel', hAt, hOT⟩ := TcpLayerTopHandshakeStatusSet.step_local_setting
    now eff nm setting data row { row with now := i_now } H.toRel heff hslot hgen hne_cl
    hfields hcnt_eq hrow_eq hwf hnow_ge hnow_le hask
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl ⟨rfl, rfl, rfl⟩ hhost_gen
  refine ⟨?_, hAt, hOT⟩
  obtain ⟨cs, hR, ⟨hRows, hRec⟩, hNB, hDue⟩ := H.witness
  obtain ⟨hf_o, hf_os, hf_ol, hf_k, hf_t, hf_p, hf_b, hf_rep, hf_adv, hf_dm, hf_da, hf_clk⟩ := hfields
  have hclk_le : s.clock.val ≤ s'.clock.val := by rw [hf_clk, heff]; exact Nat.le_max_left _ _
  have hstep : TcpLayerTopCloseFrame.Step mem s s' :=
    { key := hf_k, owed := hf_o, owed_len := hf_ol, owed_start := hf_os, turn := hf_t,
      deferred_mask := hf_dm, deferred_at := hf_da, reports_owed := hf_rep, advice_owed := hf_adv,
      generation := hhost_gen, clock_le := hclk_le, count := hcnt_eq,
      back := fun j r' hr' => by
        rw [hrow_eq j] at hr'
        by_cases hj : j = nm.row
        · subst hj; simp only [↓reduceIte] at hr'
          obtain rfl := Option.some.inj (ok_inj hr')
          exact ⟨row, slotSome_row hslot, rfl, hnow_ge, by rw [hf_clk]; exact hnow_le⟩
        · simp only [hj, ↓reduceIte] at hr'
          refine ⟨r', hr', rfl, Nat.le_refl _, ?_⟩
          have hsj : SlotSome mem s j r' := by
            obtain ⟨n, hn, _⟩ := hRows.count_ok
            refine ⟨n, hn, ?_, hr'⟩
            by_contra hge
            have h0 := laws.rows.2.2.1 s.rows n j hn (Nat.le_of_not_lt hge)
            rw [hr'] at h0; cases ok_inj h0
          exact Nat.le_trans (H.clock_inv.row_now_le j r' hsj) hclk_le,
      fwd := fun j r0 hr0 => by
        by_cases hj : j = nm.row
        · subst hj
          have hr_eq : r0 = row := Option.some.inj (ok_inj (hr0.symm.trans (slotSome_row hslot)))
          subst r0
          exact ⟨{ row with now := i_now }, by rw [hrow_eq nm.row]; simp, rfl, hnow_ge, by rw [hf_clk]; exact hnow_le⟩
        · refine ⟨r0, by rw [hrow_eq j]; simp [hj, hr0], rfl, Nat.le_refl _, ?_⟩
          have hsj : SlotSome mem s j r0 := by
            obtain ⟨n, hn, _⟩ := hRows.count_ok
            refine ⟨n, hn, ?_, hr0⟩
            by_contra hge
            have h0 := laws.rows.2.2.1 s.rows n j hn (Nat.le_of_not_lt hge)
            rw [hr0] at h0; cases ok_inj h0
          exact Nat.le_trans (H.clock_inv.row_now_le j r0 hsj) hclk_le }
  have hneu : TcpLayerTopCloseLog.Neutral ev := ⟨rfl, fun _ => rfl, fun _ => rfl, fun _ _ h0 => nomatch h0⟩
  have hsame : toHostLog (l ++ [ev]) = toHostLog l := by rw [toHostLog_append]; simp [toHostLog, ev]
  have hlatle : r.latest l ≤ r.latest (l ++ [ev]) := by
    rw [TcpLayerTopCloseLog.latest_append]; exact Nat.le_max_left _ _
  have hrecBack : r.Recoverable (l ++ [ev]) (r.latest (l ++ [ev])) → r.Recoverable l (r.latest l) :=
    TcpLayerTopCloseLog.recoverable_drop_neutral config.receive_bytes key hneu
      (fun _ _ h0 => nomatch h0) hlatle
  have hRec' : RecordsInv laws s' cs := recordsInv_of_closeStep hRec hstep
  have hslot_back : ∀ j r', SlotSome mem s' j r' →
      ∃ r0, SlotSome mem s j r0 ∧ ∃ x, r' = { r0 with now := x } ∧ r0.now.val ≤ x.val := by
    intro j r' hs'
    obtain ⟨r0, hs0, hb⟩ := TcpLayerTopCloseFrame.slot_back hstep hs'
    obtain ⟨x, rfl, hx, -⟩ := TcpLayerTopCloseFrame.bumped_cases hb
    exact ⟨r0, hs0, x, rfl, hx⟩
  -- Use `TcpLayerTopCloseFrame.frame`? Wait: `frame` hides `cs`, whereas `recordsInv_of_closeStep`
  -- needs `RowsInv`, `NotBeforeInv`, `DueInv` for the SAME `cs`! Build them cleanly from `hstep`:
  have hslot_fwd : ∀ j r0, SlotSome mem s j r0 →
      ∃ x, SlotSome mem s' j { r0 with now := x } ∧ r0.now.val ≤ x.val := by
    intro j r0 ⟨n, hn, hj, hr0⟩
    obtain ⟨r', hr', hb⟩ := hstep.fwd j r0 hr0
    obtain ⟨x, rfl, hx, -⟩ := TcpLayerTopCloseFrame.bumped_cases hb
    exact ⟨x, ⟨n, hcnt_eq.trans hn, hj, hr'⟩, hx⟩
  have hact_back : ∀ j r' inc, ActiveRowInc mem laws s' cs (l ++ [ev]) j r' inc →
      ∃ r0 x, r' = { r0 with now := x } ∧ r0.now.val ≤ x.val ∧ ActiveRowInc mem laws s cs l j r0 inc := by
    intro j r' inc ⟨hsl, hst, hlast, _⟩
    obtain ⟨r0, hs0, x, rfl, hx⟩ := hslot_back j r' hsl
    have hrm0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId j r0) r0 inc := by
      have hwf := hRows.slot_wf j r0 hs0
      change (cs (slotRecordId j r0)).getLast? = some inc at hlast
      cases hst0 : r0.state with
      | Closed => exact absurd hst0 hst
      | Listen =>
        obtain ⟨_, inc0, hlast0, hm0, _⟩ := hwf.listener hst0
        rw [hlast] at hlast0; obtain rfl := Option.some.inj hlast0; exact hm0
      | _ =>
        have hft : HasFourTuple r0.state := by simp [HasFourTuple, hst0]
        obtain ⟨inc0, hlast0, hm0, _⟩ := (hRows.connected hs0 hft).matched
        rw [hlast] at hlast0; obtain rfl := Option.some.inj hlast0; exact hm0
    exact ⟨r0, x, rfl, hx, hs0, hst, hlast, hrm0⟩
  have hsub : ∀ t0 n0, CallsEv.deferred t0 n0 ∈ l → CallsEv.deferred t0 n0 ∈ (l ++ [ev]) :=
    fun _ _ hx => List.mem_append_left _ hx
  refine ⟨hRel'.kept, hRel'.clock_inv, hRel'.host_queue, ⟨cs, ?_, ⟨?_, hRec'⟩, ?_, ?_⟩,
    hRel'.no_wire_close, hRel'.no_rtt_cleared, hRel'.open_first⟩
  · rw [hsame]; exact hR
  · refine
      (hRows.keep (fun j g hnm => by
          rw [hsame] at hnm
          exact hnm)
      { count_ok := by obtain ⟨n, hn, hle⟩ := hRows.count_ok; exact ⟨n, hcnt_eq.trans hn, hle⟩
        cold_mask_sound := fun j r' hs => by
          obtain ⟨r0, hs0, x, rfl, _⟩ := hslot_back j r' hs; exact hRows.cold_mask_sound j r0 hs0
        live_no_reset := fun j r' hs => by
          obtain ⟨r0, hs0, x, rfl, _⟩ := hslot_back j r' hs; exact hRows.live_no_reset j r0 hs0
        live_no_close_report := fun j r' hs => by
          obtain ⟨r0, hs0, x, rfl, _⟩ := hslot_back j r' hs; exact hRows.live_no_close_report j r0 hs0
        est_fin_none := fun j r' hs => by
          obtain ⟨r0, hs0, x, rfl, _⟩ := hslot_back j r' hs; exact hRows.est_fin_none j r0 hs0
        est_recv_fin := fun j r' hs => by
          obtain ⟨r0, hs0, x, rfl, _⟩ := hslot_back j r' hs; exact hRows.est_recv_fin j r0 hs0
        rx_shift_eq := fun j r' hs => by
          obtain ⟨r0, hs0, x, rfl, _⟩ := hslot_back j r' hs; exact hRows.rx_shift_eq j r0 hs0
        retrans_limits_wf := fun j r' hs => by
          obtain ⟨r0, hs0, x, rfl, _⟩ := hslot_back j r' hs; exact hRows.retrans_limits_wf j r0 hs0
        syn_una_iss_sync := fun j r' hs => by
          obtain ⟨r0, hs0, x, rfl, _⟩ := hslot_back j r' hs; exact hRows.syn_una_iss_sync j r0 hs0
        ts_offset_sync := fun j r' hs => by
          obtain ⟨r0, hs0, x, rfl, _⟩ := hslot_back j r' hs; exact hRows.ts_offset_sync j r0 hs0
        receive_shift_sync := fun j r' hs => by
          obtain ⟨r0, hs0, x, rfl, _⟩ := hslot_back j r' hs; exact hRows.receive_shift_sync j r0 hs0
        pre_sync_clean := fun j r' hs => by
          obtain ⟨r0, hs0, x, rfl, _⟩ := hslot_back j r' hs; exact hRows.pre_sync_clean j r0 hs0
        send_max_le_buf := fun j r' hs => by
          obtain ⟨r0, hs0, x, rfl, _⟩ := hslot_back j r' hs; exact hRows.send_max_le_buf j r0 hs0
        reopen_no_syn_data := by rw [hsame]; exact hRows.reopen_no_syn_data
        listen_start_clean := by rw [hsame]; exact hRows.listen_start_clean
        all_syns_ws := by rw [hsame]; exact hRows.all_syns_ws
        slot_wf := fun j r' hs => by
          obtain ⟨r0, hs0, x, rfl, hx⟩ := hslot_back j r' hs
          exact TcpLayerTopCloseFrame.slotWf_now laws config (hRows.slot_wf j r0 hs0) hsame hx
        closed_inc_ended := fun nm0 hnm0 inc0 hinc0 hno => by
          rw [hsame] at hnm0
          obtain ⟨he1, he2, he3⟩ := hRows.closed_inc_ended nm0 hnm0 inc0 hinc0 (fun ⟨j, r0, hs0, hst, hid, hm⟩ => by
            obtain ⟨x, hs', hx⟩ := hslot_fwd j r0 hs0
            exact hno ⟨j, { r0 with now := x }, hs', hst, hid, TcpLayerTopCloseFrame.rmi_now hm hsame x hx⟩)
          exact ⟨he1, he2, fun hrec' =>
            let ⟨ha, hf⟩ := he3 (hrecBack hrec')
            ⟨ackDeadlinesOkCalls_mono_local hsub ha, finishedAckOkCalls_mono_local hsub hf⟩⟩
        unique_tcb := fun j1 j2 r1 r2 hij hs1 hs2 => by
          obtain ⟨o1, h1, _, rfl, _⟩ := hslot_back j1 r1 hs1
          obtain ⟨o2, h2, _, rfl, _⟩ := hslot_back j2 r2 hs2
          exact hRows.unique_tcb j1 j2 o1 o2 hij h1 h2
        unique_listen := fun j1 j2 r1 r2 hij hs1 hs2 => by
          obtain ⟨o1, h1, _, rfl, _⟩ := hslot_back j1 r1 hs1
          obtain ⟨o2, h2, _, rfl, _⟩ := hslot_back j2 r2 hs2
          exact hRows.unique_listen j1 j2 o1 o2 hij h1 h2
        reopen_saved_sync := fun j r' inc ha hftw => by
          obtain ⟨r0, x, rfl, hx, ha0⟩ := hact_back j r' inc ha
          obtain ⟨r1, r2, sv, pre, prev, hsv, hcs_eq, hbody, hbodySeat⟩ := hRows.reopen_saved_sync j r0 inc ha0 hftw
          exact ⟨r1, r2, sv, pre, prev, hsv, hcs_eq, TcpLayerTopTimersTickSlot.reopenBody_now_mono hbody hx, by reopen_seat hbodySeat⟩ })
  · exact
      { rto_floor := fun j r' inc ha hne => by
          obtain ⟨r0, x, rfl, hx, ha0⟩ := hact_back j r' inc ha
          obtain ⟨ta, hta, hle⟩ := hNB.rto_floor j r0 inc ha0 hne
          exact ⟨ta, Nat.le_trans hta hx, hle⟩
        persist_floor := fun j r' inc ha hne => by
          obtain ⟨r0, x, rfl, hx, ha0⟩ := hact_back j r' inc ha
          obtain ⟨ta, hta, hle⟩ := hNB.persist_floor j r0 inc ha0 hne
          exact ⟨ta, Nat.le_trans hta hx, hle⟩
        persist_at_una := fun j r' inc ha => by
          obtain ⟨r0, x, rfl, _, ha0⟩ := hact_back j r' inc ha
          exact (hNB.persist_at_una j r0 inc ha0).clock_mono hclk_le
        time_wait_exact := fun j r' inc ha => by
          obtain ⟨r0, x, rfl, _, ha0⟩ := hact_back j r' inc ha
          exact hNB.time_wait_exact j r0 inc ha0
        time_wait_only := fun j r' hs => by
          obtain ⟨r0, hs0, _, rfl, _⟩ := hslot_back j r' hs; exact hNB.time_wait_only j r0 hs0
        user_timeout_valid := fun j r' hs => by
          obtain ⟨r0, hs0, _, rfl, _⟩ := hslot_back j r' hs; exact hNB.user_timeout_valid j r0 hs0
        idle_positive_and_eligible := fun j r' hs hne => by
          obtain ⟨r0, hs0, x, rfl, hx⟩ := hslot_back j r' hs
          obtain ⟨he, ta, hta, hlt⟩ := hNB.idle_positive_and_eligible j r0 hs0 hne
          exact ⟨he, ta, Nat.le_trans hta hx, hlt⟩
        idle_deadlines_exact := fun j r' hs => by
          obtain ⟨r0, hs0, x, rfl, hx⟩ := hslot_back j r' hs
          obtain ⟨d1, d2, d3, d4, d5⟩ := hNB.idle_deadlines_exact j r0 hs0
          exact ⟨d1, d2, d3, d4, KaOwedDue.frame d5 rfl rfl rfl rfl rfl rfl rfl hx⟩
        rtt_min_floor := fun j r' hs => by
          obtain ⟨r0, hs0, _, rfl, _⟩ := hslot_back j r' hs; exact hNB.rtt_min_floor j r0 hs0
        timers_wake_eq := fun j r' hs => by
          obtain ⟨r0, hs0, _, rfl, _⟩ := hslot_back j r' hs; exact hNB.timers_wake_eq j r0 hs0 }
  · exact
      { owed_conn_replies := fun j r' inc ha => by
          obtain ⟨r0, _, rfl, _, ha0⟩ := hact_back j r' inc ha; exact hDue.owed_conn_replies j r0 inc ha0
        active_open_syn_due := fun j r' inc ha hss hnx => by
          obtain ⟨r0, _, rfl, _, ha0⟩ := hact_back j r' inc ha
          exact (hDue.active_open_syn_due j r0 inc ha0 hss hnx).imp id
            (fun h2 => ⟨h2.1, h2.2.imp id (fun h3 => Nat.le_trans h3 (Nat.add_le_add_right hclk_le _))⟩)
        ack_deadline_armed := fun j r' inc idx rx ha hrx hna hno => by
          obtain ⟨r0, _, rfl, _, ha0⟩ := hact_back j r' inc ha
          obtain ⟨c1, c2, c3, c4⟩ := hDue.ack_deadline_armed j r0 inc idx rx ha0 hrx hna hno
          refine ⟨c1, c2, c3, ?_⟩
          rcases c4 with d1 | ⟨d2a, d2b, d2c⟩ | d3
          · exact Or.inl d1
          · exact Or.inr (Or.inl ⟨d2a, d2b, d2c.imp (ackDeferredBelow_mono_local hsub) (fun hle => Nat.le_trans hle hclk_le)⟩)
          · exact Or.inr (Or.inr d3)
        unacked_rto_armed := fun j r' inc t0 ha ht0 => by
          obtain ⟨r0, _, rfl, _, ha0⟩ := hact_back j r' inc ha
          obtain ⟨h1, h2⟩ := hDue.unacked_rto_armed j r0 inc t0 ha0 ht0
          refine ⟨h1, ?_⟩
          rcases h2 with d1 | d2 | d3
          · exact Or.inl d1
          · exact Or.inr (Or.inl d2)
          · exact Or.inr (Or.inr (d3.clock_mono hclk_le))
        unacked_retransmit_armed := fun j r' inc ha hlt => by
          obtain ⟨r0, _, rfl, _, ha0⟩ := hact_back j r' inc ha
          rcases hDue.unacked_retransmit_armed j r0 inc ha0 hlt with d1 | d2 | d3
          · exact Or.inl d1
          · exact Or.inr (Or.inl (d2.clock_mono hclk_le))
          · exact Or.inr (Or.inr d3)
        zwp_armed := fun j r' inc b ha hpw hbuf => by
          obtain ⟨r0, _, rfl, _, ha0⟩ := hact_back j r' inc ha
          obtain ⟨h1, h2⟩ := hDue.zwp_armed j r0 inc b ha0 hpw hbuf
          refine ⟨fun he => ?_, fun he => ?_⟩
          · rcases h1 he with d1 | d2 | d3 | d4
            · exact Or.inl d1
            · exact Or.inr (Or.inl d2)
            · exact Or.inr (Or.inr (Or.inl d3))
            · exact Or.inr (Or.inr (Or.inr (d4.clock_mono hclk_le)))
          · rcases h2 he with d1 | d2 | d3
            · exact Or.inl d1
            · exact Or.inr (Or.inl d2)
            · exact Or.inr (Or.inr (d3.clock_mono hclk_le))
        fin_queued_ready := fun j r' inc ha => by
          obtain ⟨r0, _, rfl, _, ha0⟩ := hact_back j r' inc ha; exact hDue.fin_queued_ready j r0 inc ha0
        fin_queued_progress := fun j r' inc ha hf => by
          obtain ⟨r0, _, rfl, _, ha0⟩ := hact_back j r' inc ha
          rcases hDue.fin_queued_progress j r0 inc ha0 hf with d1 | d2 | d3 | d4
          · exact Or.inl d1
          · exact Or.inr (Or.inl d2)
          · exact Or.inr (Or.inr (Or.inl d3))
          · exact Or.inr (Or.inr (Or.inr (Nat.le_trans d4 (Nat.add_le_add_right hclk_le _))))
        unsent_progress := fun j r' inc ha hft hne hbuf huna => by
          obtain ⟨r0, _, rfl, _, ha0⟩ := hact_back j r' inc ha
          rcases hDue.unsent_progress j r0 inc ha0 hft hne hbuf huna with d1 | d2 | d3
          · exact Or.inl d1
          · exact Or.inr (Or.inl d2)
          · exact Or.inr (Or.inr (Nat.le_trans d3 (Nat.add_le_add_right hclk_le _)))
        pending_reset_tracked := fun j r' hs => by
          obtain ⟨r0, hs0, _, rfl, _⟩ := hslot_back j r' hs; exact hDue.pending_reset_tracked j r0 hs0
        pending_report_pullable := fun _ _ _ ha hno => absurd ha.2.2.2.no_pending_obl hno }

end StatusSet

end TcpLayerTopRowsInvPlusHost
