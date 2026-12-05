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
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Close.Frame
import TcpLayer.Lemmas.Handshake.Open.FlushReset
import TcpLayer.Lemmas.RowsInvPlus.Host.Common
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Tick.LogParts
import TcpLayer.Inv.TopInv.RowsInvKeep
import TcpLayer.Lemmas.Generation.Keep

/-! # TcpLayerTopRowsInvPlusHost: flushing a row's owed reset -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopRowsInvPlus
open TcpLayerScoreboard (ok_inj bind_ok_inv ok_of_spec)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopRowsInvPlusHost

/-! ## Section 6: `call_open_passive` & `call_open_active` (EXACT `RecordsPreserved` signatures) -/

section OpenCalls

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- `TcpTopInvPlus` lift for `TcpLayerTopHandshakeOpen.step_flush_row_reset_owed`
(slot `at_` stays `.Closed`, `toHostLog` unchanged, `cs` unchanged). -/
theorem step_flush_row_reset_owed_plus
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now eff : U64) (at_ : Usize) (row : conn.Conn Bf Rn)
    (ends : conn.Ends) (sq : U32) (tos : U8) (hop : Option U8)
    (ts_p : Bool) (ts_v ts_e : U32)
    (H : TcpTopInvPlus mem laws config key s l h)
    (heff : eff.val = max s.clock.val (callTime now))
    (hslot : SlotSome mem s at_ row)
    (hcl : row.state = .Closed)
    (hrst : row.reset = conn.Reset.Owed ends sq tos hop ts_p ts_v ts_e)
    (hcap : s.owed_len.val < ((owedLaw laws).view s.owed).length) :
    let row_fl : conn.Conn Bf Rn := { row with incarnation.state := .Closed, owes := false, reset := .None }
    let ev_fl : CallsEv Msg := .flushAbort ((tcpHostForm config.receive_bytes key).clock l now) (slotRecordId at_ row)
    ∃ s_fl,
      Tcp.flush_row_reset mem { s with clock := eff } at_ = ok s_fl ∧
      s_fl.clock = eff ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s_fl.rows =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows ∧
      (∀ j, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s_fl.rows j =
        if j = at_ then ok (some row_fl) else mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j) ∧
      SlotSome mem s_fl at_ row_fl ∧
      TcpTopInvPlus mem laws config key s_fl (l ++ [ev_fl]) h ∧
      OnTime (tcpHostForm config.receive_bytes key) l [ev_fl]
        ((tcpHostForm config.receive_bytes key).clock l now)
        ((tcpHostForm config.receive_bytes key).clock l now) := by
  let row_fl : conn.Conn Bf Rn := { row with incarnation.state := .Closed, owes := false, reset := .None }
  let ev_fl : CallsEv Msg := .flushAbort ((tcpHostForm config.receive_bytes key).clock l now) (slotRecordId at_ row)
  obtain ⟨s_fl, hfl, hfl_clk, hcnt_fl, hrow_fl, hslot_fl, hRel_fl, hOT_fl⟩ :=
    TcpLayerTopHandshakeOpen.step_flush_row_reset_owed now eff at_ row ends sq tos hop ts_p ts_v ts_e
      H.toRel heff hslot hcl hrst hcap
  refine ⟨s_fl, hfl, hfl_clk, hcnt_fl, hrow_fl, hslot_fl, ?_, hOT_fl⟩
  obtain ⟨cs, hR, ⟨hRows, hRec⟩, hNB, hDue⟩ := H.witness
  have hfl_gen : s_fl.generation = s.generation := (TcpLayerGeneration.flush_row_reset_generation hfl :)
  have hsame : toHostLog (l ++ [ev_fl]) = toHostLog l := by rw [toHostLog_append]; simp [toHostLog, ev_fl]
  have hclk_le : s.clock.val ≤ s_fl.clock.val := by rw [hfl_clk, heff]; exact Nat.le_max_left _ _
  have hslot_cases : ∀ j rj, SlotSome mem s_fl j rj ↔ (at_ = j ∧ row_fl = rj) ∨ (j ≠ at_ ∧ SlotSome mem s j rj) := by
    intro j rj
    obtain ⟨n_cnt, hcnt_s, hat_lt, _⟩ := hslot
    constructor
    · rintro ⟨n', hn', hjlt, hr'⟩
      rw [hcnt_fl, hcnt_s] at hn'; obtain rfl := ok_inj hn'
      rw [hrow_fl j] at hr'
      by_cases hj : j = at_
      · subst hj; simp only [↓reduceIte] at hr'; exact Or.inl ⟨rfl, Option.some.inj (ok_inj hr')⟩
      · simp only [hj, ↓reduceIte] at hr'; exact Or.inr ⟨hj, n_cnt, hcnt_s, hjlt, hr'⟩
    · rintro (⟨rfl, rfl⟩ | ⟨hj, n', hn', hjlt, hr'⟩)
      · exact hslot_fl
      · exact ⟨n', hcnt_fl.trans hn', hjlt, by rw [hrow_fl j]; simp [hj, hr']⟩
  have hact_back : ∀ j rj c0, ActiveRowInc mem laws s_fl cs (l ++ [ev_fl]) j rj c0 →
      j ≠ at_ ∧ ActiveRowInc mem laws s cs l j rj c0 := by
    intro j rj c0 ⟨hsj, hne, hlast, hrm⟩
    rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨hji, hsj0⟩
    · exact absurd rfl hne
    · exact ⟨hji, hsj0, hne, hlast, rmi_same_host_eq hsame.symm hrm⟩
  have hRec' : RecordsInv laws s_fl cs :=
    recordsInv_gone (row' := row_fl) hRec hcnt_fl (fun j hj => by rw [hrow_fl j]; simp [hj]) hslot
      (by simpa [row_fl] using hrow_fl at_) (by simp [row_fl, HasFourTuple]) (fun _ _ => rfl)
  have hsub : ∀ t0 n0, CallsEv.deferred t0 n0 ∈ l → CallsEv.deferred t0 n0 ∈ (l ++ [ev_fl]) :=
    fun _ _ hx => List.mem_append_left _ hx
  have hrecBack : (tcpHostForm config.receive_bytes key).Recoverable (l ++ [ev_fl])
        ((tcpHostForm config.receive_bytes key).latest (l ++ [ev_fl])) →
      (tcpHostForm config.receive_bytes key).Recoverable l
        ((tcpHostForm config.receive_bytes key).latest l) := by
    have hlat : (tcpHostForm config.receive_bytes key).latest l ≤
        (tcpHostForm config.receive_bytes key).clock l now := Nat.le_max_right _ _
    exact TcpLayerTopTimersTickLogParts.recoverable_back_list [ev_fl] l
      (fun e he => by rw [List.mem_singleton] at he; subst he; exact ⟨rfl, rfl⟩)
      (fun e he => by rw [List.mem_singleton] at he; subst he; rfl) hlat
  refine ⟨hRel_fl.kept, hRel_fl.clock_inv, hRel_fl.host_queue, ⟨cs, ?_, ⟨?_, hRec'⟩, ?_, ?_⟩,
    hRel_fl.no_wire_close, hRel_fl.no_rtt_cleared, hRel_fl.open_first⟩
  · rw [hsame]; exact hR
  · refine
      (hRows.keep (fun j g hnm => by
          rw [hsame] at hnm
          exact hnm)
      { count_ok := by obtain ⟨n, hn, hle⟩ := hRows.count_ok; exact ⟨n, hcnt_fl.trans hn, hle⟩
        cold_mask_sound := fun j rj hsj => by
          rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨_, hsj0⟩
          · have hctx : coldTx row_fl = coldTx row := by
              unfold coldTx; simp [row_fl, show row.incarnation.state = .Closed from hcl]
            have hcrx : coldRx row_fl = coldRx row := by
              unfold coldRx; simp [row_fl, show row.incarnation.state = .Closed from hcl]
            exact ⟨fun h => (hRows.cold_mask_sound at_ row hslot).1 (hctx ▸ h),
              fun h => (hRows.cold_mask_sound at_ row hslot).2 (hcrx ▸ h)⟩
          · exact hRows.cold_mask_sound j rj hsj0
        live_no_reset := fun j rj hsj hne => by
          rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨_, hsj0⟩
          · exact absurd rfl hne
          · exact hRows.live_no_reset j rj hsj0 hne
        live_no_close_report := fun j rj hsj hne => by
          rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨_, hsj0⟩
          · exact absurd rfl hne
          · exact hRows.live_no_close_report j rj hsj0 hne
        est_fin_none := fun j rj hsj hst => by
          rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨_, hsj0⟩
          · cases hst
          · exact hRows.est_fin_none j rj hsj0 hst
        est_recv_fin := fun j rj hsj hst => by
          rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨_, hsj0⟩
          · cases hst
          · exact hRows.est_recv_fin j rj hsj0 hst
        rx_shift_eq := fun j rj hsj => by
          rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨_, hsj0⟩
          · exact hRows.rx_shift_eq at_ row hslot
          · exact hRows.rx_shift_eq j rj hsj0
        retrans_limits_wf := fun j rj hsj => by
          rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨_, hsj0⟩
          · exact hRows.retrans_limits_wf at_ row hslot
          · exact hRows.retrans_limits_wf j rj hsj0
        syn_una_iss_sync := fun j rj hsj hft => by
          rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨_, hsj0⟩
          · exact False.elim hft
          · exact hRows.syn_una_iss_sync j rj hsj0 hft
        ts_offset_sync := fun j rj hsj hft => by
          rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨_, hsj0⟩
          · exact False.elim hft
          · exact hRows.ts_offset_sync j rj hsj0 hft
        receive_shift_sync := fun j rj hsj hft => by
          rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨_, hsj0⟩
          · exact False.elim hft
          · exact hRows.receive_shift_sync j rj hsj0 hft
        pre_sync_clean := fun j rj hsj => by
          rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨_, hsj0⟩
          · exact ⟨fun _ => (hRows.pre_sync_clean at_ row hslot).1 hcl,
              fun h0 => by simp [row_fl] at h0, fun h0 => by simp [row_fl] at h0⟩
          · exact hRows.pre_sync_clean j rj hsj0
        send_max_le_buf := fun j rj hsj hft => by
          rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨_, hsj0⟩
          · exact False.elim hft
          · exact hRows.send_max_le_buf j rj hsj0 hft
        reopen_no_syn_data := by rw [hsame]; exact hRows.reopen_no_syn_data
        listen_start_clean := by rw [hsame]; exact hRows.listen_start_clean
        all_syns_ws := by rw [hsame]; exact hRows.all_syns_ws
        slot_wf := fun j rj hsj => by
          rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨_, hsj0⟩
          · have hwf := hRows.slot_wf at_ row hslot
            obtain ⟨_, hw, hcd⟩ := hwf.closed hcl
            exact { hwf with
                closed := fun _ => ⟨rfl, hw, hcd⟩
                listener := fun h0 => by simp [row_fl] at h0
                connected := fun h0 => False.elim h0 }
          · exact TcpLayerTopCloseFrame.slotWf_now laws config (hRows.slot_wf j rj hsj0) hsame (Nat.le_refl _)
        closed_inc_ended := fun nm0 hnm0 c0 hc0 hno => by
          rw [hsame] at hnm0
          obtain ⟨he1, he2, he3⟩ := hRows.closed_inc_ended nm0 hnm0 c0 hc0 (fun ⟨j, r0, hs0, hst, hid, hm⟩ => by
            by_cases hji : j = at_
            · subst hji
              have hr_eq : r0 = row := Option.some.inj (ok_inj ((slotSome_row hs0).symm.trans (slotSome_row hslot)))
              subst hr_eq; exact absurd hcl hst
            · exact hno ⟨j, r0, (hslot_cases j r0).mpr (Or.inr ⟨hji, hs0⟩), hst, hid, rmi_same_host_eq hsame hm⟩)
          exact ⟨he1, he2, fun hrec' =>
            let ⟨ha, hf⟩ := he3 (hrecBack hrec')
            ⟨ackDeadlinesOkCalls_mono_local hsub ha, finishedAckOkCalls_mono_local hsub hf⟩⟩
        unique_tcb := fun j1 j2 r1 r2 hij hs1 hs2 hf1 hf2 => by
          rcases (hslot_cases j1 r1).mp hs1 with ⟨rfl, rfl⟩ | ⟨_, h1⟩
          · exact False.elim hf1
          · rcases (hslot_cases j2 r2).mp hs2 with ⟨rfl, rfl⟩ | ⟨_, h2⟩
            · exact False.elim hf2
            · exact hRows.unique_tcb j1 j2 r1 r2 hij h1 h2 hf1 hf2
        unique_listen := fun j1 j2 r1 r2 hij hs1 hs2 hl1 hl2 hp' => by
          rcases (hslot_cases j1 r1).mp hs1 with ⟨rfl, rfl⟩ | ⟨_, h1⟩
          · cases hl1
          · rcases (hslot_cases j2 r2).mp hs2 with ⟨rfl, rfl⟩ | ⟨_, h2⟩
            · cases hl2
            · exact hRows.unique_listen j1 j2 r1 r2 hij h1 h2 hl1 hl2 hp'
        reopen_saved_sync := fun j rj c0 ha =>
          hRows.reopen_saved_sync j rj c0 (hact_back j rj c0 ha).2 })
  · exact
      { rto_floor := fun j rj c0 ha => hNB.rto_floor j rj c0 (hact_back j rj c0 ha).2
        persist_floor := fun j rj c0 ha => hNB.persist_floor j rj c0 (hact_back j rj c0 ha).2
        persist_at_una := fun j rj c0 ha => (hNB.persist_at_una j rj c0 (hact_back j rj c0 ha).2).clock_mono hclk_le
        time_wait_exact := fun j rj c0 ha => hNB.time_wait_exact j rj c0 (hact_back j rj c0 ha).2
        time_wait_only := fun j rj hsj hne => by
          rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨_, hsj0⟩
          · exact hNB.time_wait_only at_ row hslot (by rw [hcl]; simp)
          · exact hNB.time_wait_only j rj hsj0 hne
        user_timeout_valid := fun j rj hsj hne => by
          rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨_, hsj0⟩
          · have h0 := hNB.user_timeout_valid at_ row hslot hne
            rw [hcl] at h0; exact False.elim h0.2.1
          · exact hNB.user_timeout_valid j rj hsj0 hne
        idle_positive_and_eligible := fun j rj hsj hid => by
          rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨_, hsj0⟩
          · have h0 := hNB.idle_positive_and_eligible at_ row hslot hid
            rcases h0.1.2 with hka | hut
            · rcases hka.2.2.2.1 with h1 | h1 | h1 <;> (rw [hcl] at h1; cases h1)
            · rw [hcl] at hut; exact False.elim hut.2.2.1
          · exact hNB.idle_positive_and_eligible j rj hsj0 hid
        idle_deadlines_exact := fun j rj hsj => by
          rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨_, hsj0⟩
          · simpa [KaOwedDue, row_fl, keepAliveDeadline, userTimeoutDeadline, hcl] using hNB.idle_deadlines_exact at_ row hslot
          · exact hNB.idle_deadlines_exact j rj hsj0
        rtt_min_floor := fun j rj hsj => by
          rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨_, hsj0⟩
          · exact hNB.rtt_min_floor at_ row hslot
          · exact hNB.rtt_min_floor j rj hsj0
        timers_wake_eq := fun j rj hsj => by
          rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨_, hsj0⟩
          · exact hNB.timers_wake_eq at_ row hslot
          · exact hNB.timers_wake_eq j rj hsj0 }
  · exact
      { owed_conn_replies := fun j rj c0 ha => hDue.owed_conn_replies j rj c0 (hact_back j rj c0 ha).2
        active_open_syn_due := fun j rj c0 ha hss hnx =>
          (hDue.active_open_syn_due j rj c0 (hact_back j rj c0 ha).2 hss hnx).imp id
            (fun h2 => ⟨h2.1, h2.2.imp id (fun h3 => Nat.le_trans h3 (Nat.add_le_add_right hclk_le _))⟩)
        fin_queued_ready := fun j rj c0 ha => hDue.fin_queued_ready j rj c0 (hact_back j rj c0 ha).2
        ack_deadline_armed := fun j rj c0 idx rx ha hrx hna hno => by
          obtain ⟨a1, a2, a3, hdisj⟩ := hDue.ack_deadline_armed j rj c0 idx rx (hact_back j rj c0 ha).2 hrx hna hno
          refine ⟨a1, a2, a3, ?_⟩
          rcases hdisj with d1 | ⟨d2a, d2b, hdef⟩ | d3
          · exact Or.inl d1
          · exact Or.inr (Or.inl ⟨d2a, d2b, hdef.imp (ackDeferredBelow_mono_local hsub) (fun hle => Nat.le_trans hle hclk_le)⟩)
          · exact Or.inr (Or.inr d3)
        unacked_rto_armed := fun j rj c0 t0 ha ht0 => by
          obtain ⟨hlt, hdisj⟩ := hDue.unacked_rto_armed j rj c0 t0 (hact_back j rj c0 ha).2 ht0
          refine ⟨hlt, ?_⟩
          rcases hdisj with d1 | d2 | d3
          · exact Or.inl d1
          · exact Or.inr (Or.inl d2)
          · exact Or.inr (Or.inr (d3.clock_mono hclk_le))
        unacked_retransmit_armed := fun j rj c0 ha hlt => by
          rcases hDue.unacked_retransmit_armed j rj c0 (hact_back j rj c0 ha).2 hlt with d1 | d2 | d3
          · exact Or.inl d1
          · exact Or.inr (Or.inl (d2.clock_mono hclk_le))
          · exact Or.inr (Or.inr d3)
        zwp_armed := fun j rj c0 b ha hpw hlen => by
          obtain ⟨h1, h2⟩ := hDue.zwp_armed j rj c0 b (hact_back j rj c0 ha).2 hpw hlen
          refine ⟨fun heq => ?_, fun hlt => ?_⟩
          · rcases h1 heq with d1 | d2 | d3 | d4
            · exact Or.inl d1
            · exact Or.inr (Or.inl d2)
            · exact Or.inr (Or.inr (Or.inl d3))
            · exact Or.inr (Or.inr (Or.inr (d4.clock_mono hclk_le)))
          · rcases h2 hlt with d1 | d2 | d3
            · exact Or.inl d1
            · exact Or.inr (Or.inl d2)
            · exact Or.inr (Or.inr (d3.clock_mono hclk_le))
        fin_queued_progress := fun j rj c0 ha hq => by
          rcases hDue.fin_queued_progress j rj c0 (hact_back j rj c0 ha).2 hq with d1 | d2 | d3 | d4
          · exact Or.inl d1
          · exact Or.inr (Or.inl d2)
          · exact Or.inr (Or.inr (Or.inl d3))
          · exact Or.inr (Or.inr (Or.inr (Nat.le_trans d4 (Nat.add_le_add_right hclk_le _))))
        unsent_progress := fun j rj c0 ha hft hns hpos hum => by
          rcases hDue.unsent_progress j rj c0 (hact_back j rj c0 ha).2 hft hns hpos hum with d1 | d2 | d3
          · exact Or.inl d1
          · exact Or.inr (Or.inl d2)
          · exact Or.inr (Or.inr (Nat.le_trans d3 (Nat.add_le_add_right hclk_le _)))
        pending_reset_tracked := fun j rj hsj hnr => by
          rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨_, hsj0⟩
          · exact absurd rfl hnr
          · exact hDue.pending_reset_tracked j rj hsj0 hnr
        pending_report_pullable := fun _ _ _ ha hno => absurd ha.2.2.2.no_pending_obl hno }

end OpenCalls

#print axioms step_flush_row_reset_owed_plus

end TcpLayerTopRowsInvPlusHost
