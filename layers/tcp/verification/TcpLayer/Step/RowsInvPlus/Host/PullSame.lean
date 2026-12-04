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
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Close.Frame
import TcpLayer.Lemmas.Close.Pull
import TcpLayer.Lemmas.Close.Pull.Step.RelPullNothing
import TcpLayer.Lemmas.Close.Reports
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Close.Stale
import TcpLayer.Lemmas.RowsInvPlus.Host.Common
import TcpLayer.Lemmas.RowsInvPlus.Host.PullUp
import TcpLayer.Lemmas.RowsInvPlus.Host.Unblocked
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Scoreboard

/-! # TcpLayerTopRowsInvPlusHost: pull with the same host log -/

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

section Pull
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- Same-host-log lift for `Takes.pull` given any host-log-neutral suffix `es`. -/
theorem pull_of_same_hostLog
    {s s' : Tcp M Bf Rn Rw Ow} {l es : List (CallsEv Msg)} {h h' : List LayerEv}
    {now : U64} {p}
    (H : TcpTopInvPlus mem laws config key s l h)
    (hpull : (tcpTakes mem).pull s now = ok (p, s'))
    (hRel' : TcpTopRel mem laws config key s' (l ++ es) h')
    (hsame : toHostLog (l ++ es) = toHostLog l)
    (hrecBack : (tcpHostForm config.receive_bytes key).Recoverable (l ++ es)
        ((tcpHostForm config.receive_bytes key).latest (l ++ es)) →
      (tcpHostForm config.receive_bytes key).Recoverable l
        ((tcpHostForm config.receive_bytes key).latest l)) :
    TcpTopInvPlus mem laws config key s' (l ++ es) h' := by
  have hspec : (tcpTakes mem).pull s now = _ := TcpLayerTopClosePull.takes_pull_spec mem s now
  rw [hpull] at hspec
  cases hro : s.reports_owed
  · rw [hro] at hspec
    simp only [Bool.false_eq_true, ↓reduceIte] at hspec
    obtain ⟨rfl, hs_eq⟩ := Prod.mk.inj (ok_inj hspec)
    subst hs_eq
    exact tcpTopInvPlus_of_same_rows_same_hostLog H hRel' rfl (fun _ _ => Iff.rfl)
      hsame (Nat.le_refl _) (fun _ _ hx => List.mem_append_left _ hx) hrecBack
  · obtain ⟨cs, hR, ⟨hRows, hRec⟩, hNB, hDue⟩ := H.witness
    obtain ⟨count, hcount, -⟩ := hRows.count_ok
    let now1 : U64 := if s.clock.val < (TcpLayerStepClock.clockAt now).val then TcpLayerStepClock.clockAt now else s.clock
    have hnowLe : s.clock.val ≤ now1.val := by dsimp only [now1]; split <;> omega
    have hs1 : (if s.clock.val < (TcpLayerStepClock.clockAt now).val then { s with reports_owed := true, clock := TcpLayerStepClock.clockAt now } else s) =
        { s with clock := now1 } := by
      dsimp only [now1]; split
      · cases s; simp at hro; subst hro; rfl
      · rfl
    rw [hro] at hspec
    simp only [↓reduceIte] at hspec
    have hspec' : ok (p, s') = Tcp.pull_report mem { s with clock := now1 } := by
      simpa [hs1] using hspec
    obtain ⟨p0, t', b', hpr, hout⟩ :=
      TcpLayerTopClosePull.pull_report_spec mem laws.rows { s with clock := now1 } count hcount
    rw [hpr] at hspec'
    obtain ⟨rfl, hs_eq⟩ := Prod.mk.inj (ok_inj hspec')
    subst hs_eq
    rcases hout with ⟨rfl, rfl, hsk⟩ |
      ⟨i, r0, rep, rs, tr, -, -, hsk, hrow, hpend, -, htake, hct, hrows', rfl, tr', htr, rfl⟩
    · have hrowEq : ∀ j, mem.fictionet_corelayerRowsSelf_RowsConnInst.row t' j =
          mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j :=
        TcpLayerTopClosePullStep.skimmed_rows_eq H.toRel hsk
      exact tcpTopInvPlus_of_same_rows_same_hostLog H hRel' hsk.1
        (slotSome_iff_of_rows hsk.1 hrowEq) hsame hnowLe
        (fun _ _ hx => List.mem_append_left _ hx) hrecBack
    · have hslotI : SlotSome mem s i r0 := TcpLayerTopCloseStale.slot_of_row H.toRel hrow
      obtain ⟨hen, hlist, -, -⟩ := TcpLayerTopCloseReports.take_report_pending
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        r0 rep rs tr' hpend htake htr
      have hcl_keep : r0.state ≠ .Closed → rs.close = conn.CloseReport.None :=
        fun live => pull_keeps_close_report_none r0 rs (hRows.live_no_close_report i r0 hslotI live) hlist
      have hsk_rows := TcpLayerTopClosePullStep.skimmed_rows_eq H.toRel hsk
      have hcountEq : mem.fictionet_corelayerRowsSelf_RowsConnInst.count t' =
          mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows := hct.trans hsk.1
      have hrowEq : ∀ j, mem.fictionet_corelayerRowsSelf_RowsConnInst.row t' j =
          if j = i then ok (some { r0 with reports := rs })
          else mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j := by
        intro j; rw [hrows' j]; split
        · rfl
        · exact hsk_rows j
      let s1' : Tcp M Bf Rn Rw Ow :=
        { s with rows := t', clock := now1 }
      have hslotBack : ∀ j r', SlotSome mem s1' j r' →
          (j = i ∧ r' = { r0 with reports := rs }) ∨ (j ≠ i ∧ SlotSome mem s j r') := by
        intro j r' ⟨n, hn, hj, hr'⟩
        change mem.fictionet_corelayerRowsSelf_RowsConnInst.count t' = ok n at hn
        rw [hcountEq] at hn
        change mem.fictionet_corelayerRowsSelf_RowsConnInst.row t' j = ok (some r') at hr'
        rw [hrowEq j] at hr'
        by_cases hji : j = i
        · subst hji; simp only [↓reduceIte] at hr'
          exact Or.inl ⟨rfl, (Option.some.inj (ok_inj hr')).symm⟩
        · simp only [hji, ↓reduceIte] at hr'
          exact Or.inr ⟨hji, n, hn, hj, hr'⟩
      have hslotFwd : ∀ j r1, SlotSome mem s j r1 →
          SlotSome mem s1' j (if j = i then { r0 with reports := rs } else r1) := by
        intro j r1 ⟨n, hn, hj, hr1⟩
        refine ⟨n, hcountEq.trans hn, hj, ?_⟩
        change mem.fictionet_corelayerRowsSelf_RowsConnInst.row t' j = _
        rw [hrowEq j]
        by_cases hji : j = i
        · subst hji; simp
        · simp [hji, hr1]
      have hrmi_rep : ∀ (nm : Nat) (inc : Inc Msg),
          RowMatchesInc (bufLaw laws) (runsLaw laws) l nm r0 inc →
          RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ es) nm { r0 with reports := rs } inc :=
        fun _ _ hm => TcpLayerTopClosePullStep.rmi_reports hen hm hsame
      have hrmi_rep_back : ∀ (nm : Nat) (inc : Inc Msg),
          RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ es) nm { r0 with reports := rs } inc →
          RowMatchesInc (bufLaw laws) (runsLaw laws) l nm r0 inc := fun _ _ hm => by
        exact TcpLayerTopClosePullStep.rmi_reports (rs := r0.reports) (r := { r0 with reports := rs }) hen.symm hm hsame.symm
      have hactBack : ∀ j r' inc, ActiveRowInc mem laws s1' cs (l ++ es) j r' inc →
          (j = i ∧ r' = { r0 with reports := rs } ∧ ActiveRowInc mem laws s cs l i r0 inc) ∨
          (j ≠ i ∧ ActiveRowInc mem laws s cs l j r' inc) := by
        intro j r' inc ⟨hsl, hst, hlast, hm⟩
        rcases hslotBack j r' hsl with ⟨hji, hr'⟩ | ⟨hji, hsl0⟩
        · subst hji; subst hr'
          exact Or.inl ⟨rfl, rfl, hslotI, hst, hlast, hrmi_rep_back _ _ hm⟩
        · exact Or.inr ⟨hji, hsl0, hst, hlast, rmi_same_host_eq hsame.symm hm⟩
      have hsub : ∀ t0 n0, CallsEv.deferred t0 n0 ∈ l → CallsEv.deferred t0 n0 ∈ (l ++ es) :=
        fun _ _ hx => List.mem_append_left _ hx
      have hRec' : RecordsInv laws s1' cs := by
        intro j r' hsl
        rcases hslotBack j r' hsl with ⟨hji, hr'⟩ | ⟨_, hsl0⟩
        · subst hji; subst hr'
          exact lastRecords_with_owes_cold_reports r0.owes r0.cold_mask rs (hRec j r0 hslotI) id rfl
        · exact hRec j r' hsl0
      have hRel'' : TcpTopRel mem laws config key s1' (l ++ es) h' := hRel'
      refine ⟨hRel''.kept, hRel''.clock_inv, hRel''.host_queue, ⟨cs, ?_, ⟨?_, hRec'⟩, ?_, ?_⟩,
        hRel''.no_wire_close, hRel''.no_rtt_cleared, hRel''.open_first⟩
      · rw [hsame]; exact hR
      · refine
          { count_ok := by obtain ⟨n, hn, hle⟩ := hRows.count_ok; exact ⟨n, hcountEq.trans hn, hle⟩
            gen_mono := fun j r' g hs hnm => by
              rw [hsame] at hnm
              rcases hslotBack j r' hs with ⟨hji, hr'⟩ | ⟨_, hs0⟩
              · subst hji; subst hr'; exact hRows.gen_mono j r0 g hslotI hnm
              · exact hRows.gen_mono j r' g hs0 hnm
            cold_mask_sound := fun j r' hs => by
              rcases hslotBack j r' hs with ⟨hji, hr'⟩ | ⟨_, hs0⟩
              · subst hji; subst hr'; exact hRows.cold_mask_sound j r0 hslotI
              · exact hRows.cold_mask_sound j r' hs0
            live_no_reset := fun j r' hs => by
              rcases hslotBack j r' hs with ⟨hji, hr'⟩ | ⟨_, hs0⟩
              · subst hji; subst hr'; exact hRows.live_no_reset j r0 hslotI
              · exact hRows.live_no_reset j r' hs0
            live_no_close_report := fun j r' hs hst => by
              rcases hslotBack j r' hs with ⟨hji, hr'⟩ | ⟨_, hs0⟩
              · subst hji; subst hr'; exact hcl_keep hst
              · exact hRows.live_no_close_report j r' hs0 hst
            est_fin_none := fun j r' hs => by
              rcases hslotBack j r' hs with ⟨hji, hr'⟩ | ⟨_, hs0⟩
              · subst hji; subst hr'; exact hRows.est_fin_none j r0 hslotI
              · exact hRows.est_fin_none j r' hs0
            est_recv_fin := fun j r' hs => by
              rcases hslotBack j r' hs with ⟨hji, hr'⟩ | ⟨_, hs0⟩
              · subst hji; subst hr'; exact hRows.est_recv_fin j r0 hslotI
              · exact hRows.est_recv_fin j r' hs0
            rx_shift_eq := fun j r' hs => by
              rcases hslotBack j r' hs with ⟨hji, hr'⟩ | ⟨_, hs0⟩
              · subst hji; subst hr'; exact hRows.rx_shift_eq j r0 hslotI
              · exact hRows.rx_shift_eq j r' hs0
            retrans_limits_wf := fun j r' hs => by
              rcases hslotBack j r' hs with ⟨hji, hr'⟩ | ⟨_, hs0⟩
              · subst hji; subst hr'; exact hRows.retrans_limits_wf j r0 hslotI
              · exact hRows.retrans_limits_wf j r' hs0
            syn_una_iss_sync := fun j r' hs => by
              rcases hslotBack j r' hs with ⟨hji, hr'⟩ | ⟨_, hs0⟩
              · subst hji; subst hr'; exact hRows.syn_una_iss_sync j r0 hslotI
              · exact hRows.syn_una_iss_sync j r' hs0
            ts_offset_sync := fun j r' hs => by
              rcases hslotBack j r' hs with ⟨hji, hr'⟩ | ⟨_, hs0⟩
              · subst hji; subst hr'; exact hRows.ts_offset_sync j r0 hslotI
              · exact hRows.ts_offset_sync j r' hs0
            receive_shift_sync := fun j r' hs => by
              rcases hslotBack j r' hs with ⟨hji, hr'⟩ | ⟨_, hs0⟩
              · subst hji; subst hr'; exact hRows.receive_shift_sync j r0 hslotI
              · exact hRows.receive_shift_sync j r' hs0
            pre_sync_clean := fun j r' hs => by
              rcases hslotBack j r' hs with ⟨hji, hr'⟩ | ⟨_, hs0⟩
              · subst hji; subst hr'; exact hRows.pre_sync_clean j r0 hslotI
              · exact hRows.pre_sync_clean j r' hs0
            send_max_le_buf := fun j r' hs => by
              rcases hslotBack j r' hs with ⟨hji, hr'⟩ | ⟨_, hs0⟩
              · subst hji; subst hr'; exact hRows.send_max_le_buf j r0 hslotI
              · exact hRows.send_max_le_buf j r' hs0
            reopen_no_syn_data := by rw [hsame]; exact hRows.reopen_no_syn_data
            listen_start_clean := by rw [hsame]; exact hRows.listen_start_clean
            all_syns_ws := by rw [hsame]; exact hRows.all_syns_ws
            slot_wf := fun j r' hs => by
              rcases hslotBack j r' hs with ⟨hji, hr'⟩ | ⟨_, hs0⟩
              · subst hji; subst hr'
                exact TcpLayerTopClosePullStep.slotWf_reports hen (hRows.slot_wf j r0 hslotI) hsame
              · exact TcpLayerTopCloseFrame.slotWf_now laws config (hRows.slot_wf j r' hs0) hsame (Nat.le_refl _)
            closed_inc_ended := fun nm hnm inc hinc hno => by
              rw [hsame] at hnm
              obtain ⟨he1, he2, he3⟩ := hRows.closed_inc_ended nm hnm inc hinc (fun ⟨j, r1, hs0, hst, hid, hm⟩ => by
                by_cases hji : j = i
                · subst hji
                  have hr1 := slotSome_row hs0
                  rw [hrow] at hr1; obtain rfl := Option.some.inj (ok_inj hr1)
                  have hsl' := hslotFwd j r0 hs0; simp only [↓reduceIte] at hsl'
                  exact hno ⟨j, { r0 with reports := rs }, hsl', hst, hid, hrmi_rep _ _ hm⟩
                · have hsl' := hslotFwd j r1 hs0; simp only [hji, ↓reduceIte] at hsl'
                  exact hno ⟨j, r1, hsl', hst, hid, rmi_same_host_eq hsame hm⟩)
              exact ⟨he1, he2, fun hrec' =>
                let ⟨ha, hf⟩ := he3 (hrecBack hrec')
                ⟨ackDeadlinesOkCalls_mono_local hsub ha, finishedAckOkCalls_mono_local hsub hf⟩⟩
            unique_tcb := fun j1 j2 r1 r2 hne hs1 hs2 => by
              rcases hslotBack j1 r1 hs1 with ⟨rfl, rfl⟩ | ⟨_, h1⟩ <;>
                rcases hslotBack j2 r2 hs2 with ⟨rfl, rfl⟩ | ⟨_, h2⟩
              · exact absurd rfl hne
              · exact hRows.unique_tcb j1 j2 r0 r2 hne hslotI h2
              · exact hRows.unique_tcb j1 j2 r1 r0 hne h1 hslotI
              · exact hRows.unique_tcb j1 j2 r1 r2 hne h1 h2
            unique_listen := fun j1 j2 r1 r2 hne hs1 hs2 => by
              rcases hslotBack j1 r1 hs1 with ⟨rfl, rfl⟩ | ⟨_, h1⟩ <;>
                rcases hslotBack j2 r2 hs2 with ⟨rfl, rfl⟩ | ⟨_, h2⟩
              · exact absurd rfl hne
              · exact hRows.unique_listen j1 j2 r0 r2 hne hslotI h2
              · exact hRows.unique_listen j1 j2 r1 r0 hne h1 hslotI
              · exact hRows.unique_listen j1 j2 r1 r2 hne h1 h2
            reopen_saved_sync := fun j r' inc ha => by
              rcases hactBack j r' inc ha with ⟨rfl, rfl, ha0⟩ | ⟨_, ha0⟩
              · exact hRows.reopen_saved_sync j r0 inc ha0
              · exact hRows.reopen_saved_sync j r' inc ha0 }
      · exact
          { rto_floor := fun j r' inc ha => by
              rcases hactBack j r' inc ha with ⟨rfl, rfl, ha0⟩ | ⟨_, ha0⟩
              · exact hNB.rto_floor j r0 inc ha0
              · exact hNB.rto_floor j r' inc ha0
            persist_floor := fun j r' inc ha => by
              rcases hactBack j r' inc ha with ⟨rfl, rfl, ha0⟩ | ⟨_, ha0⟩
              · exact hNB.persist_floor j r0 inc ha0
              · exact hNB.persist_floor j r' inc ha0
            persist_at_una := fun j r' inc ha => by
              rcases hactBack j r' inc ha with ⟨rfl, rfl, ha0⟩ | ⟨_, ha0⟩
              · exact (hNB.persist_at_una j r0 inc ha0).clock_mono hnowLe
              · exact (hNB.persist_at_una j r' inc ha0).clock_mono hnowLe
            time_wait_exact := fun j r' inc ha => by
              rcases hactBack j r' inc ha with ⟨rfl, rfl, ha0⟩ | ⟨_, ha0⟩
              · exact hNB.time_wait_exact j r0 inc ha0
              · exact hNB.time_wait_exact j r' inc ha0
            time_wait_only := fun j r' hs => by
              rcases hslotBack j r' hs with ⟨rfl, rfl⟩ | ⟨_, hs0⟩
              · exact hNB.time_wait_only j r0 hslotI
              · exact hNB.time_wait_only j r' hs0
            user_timeout_valid := fun j r' hs => by
              rcases hslotBack j r' hs with ⟨rfl, rfl⟩ | ⟨_, hs0⟩
              · exact hNB.user_timeout_valid j r0 hslotI
              · exact hNB.user_timeout_valid j r' hs0
            idle_positive_and_eligible := fun j r' hs => by
              rcases hslotBack j r' hs with ⟨rfl, rfl⟩ | ⟨_, hs0⟩
              · exact hNB.idle_positive_and_eligible j r0 hslotI
              · exact hNB.idle_positive_and_eligible j r' hs0
            idle_deadlines_exact := fun j r' hs => by
              rcases hslotBack j r' hs with ⟨rfl, rfl⟩ | ⟨_, hs0⟩
              · exact hNB.idle_deadlines_exact j r0 hslotI
              · exact hNB.idle_deadlines_exact j r' hs0
            rtt_min_floor := fun j r' hs => by
              rcases hslotBack j r' hs with ⟨rfl, rfl⟩ | ⟨_, hs0⟩
              · exact hNB.rtt_min_floor j r0 hslotI
              · exact hNB.rtt_min_floor j r' hs0
            timers_wake_eq := fun j r' hs => by
              rcases hslotBack j r' hs with ⟨rfl, rfl⟩ | ⟨_, hs0⟩
              · exact hNB.timers_wake_eq j r0 hslotI
              · exact hNB.timers_wake_eq j r' hs0 }
      · exact
          { owed_conn_replies := fun j r' inc ha hne => by
              rcases hactBack j r' inc ha with ⟨rfl, rfl, ha0⟩ | ⟨_, ha0⟩
              · exact hDue.owed_conn_replies j r0 inc ha0 hne
              · exact hDue.owed_conn_replies j r' inc ha0 hne
            active_open_syn_due := fun j r' inc ha hst hnx => by
              rcases hactBack j r' inc ha with ⟨rfl, rfl, ha0⟩ | ⟨_, ha0⟩
              · exact (hDue.active_open_syn_due j r0 inc ha0 hst hnx).imp id
                  (fun h2 => ⟨h2.1, h2.2.imp id (fun h3 => Nat.le_trans h3 (Nat.add_le_add_right hnowLe _))⟩)
              · exact (hDue.active_open_syn_due j r' inc ha0 hst hnx).imp id
                  (fun h2 => ⟨h2.1, h2.2.imp id (fun h3 => Nat.le_trans h3 (Nat.add_le_add_right hnowLe _))⟩)
            ack_deadline_armed := fun j r' inc idx rx ha hrx hna hno => by
              rcases hactBack j r' inc ha with ⟨rfl, rfl, ha0⟩ | ⟨_, ha0⟩
              · obtain ⟨h1, h2, h3, h4⟩ := hDue.ack_deadline_armed j r0 inc idx rx ha0 hrx hna hno
                refine ⟨h1, h2, h3, ?_⟩
                rcases h4 with d1 | ⟨d2a, d2b, d2c⟩ | d3
                · exact Or.inl d1
                · exact Or.inr (Or.inl ⟨d2a, d2b, d2c.imp (ackDeferredBelow_mono_local hsub) (fun hle => Nat.le_trans hle hnowLe)⟩)
                · exact Or.inr (Or.inr d3)
              · obtain ⟨h1, h2, h3, h4⟩ := hDue.ack_deadline_armed j r' inc idx rx ha0 hrx hna hno
                refine ⟨h1, h2, h3, ?_⟩
                rcases h4 with d1 | ⟨d2a, d2b, d2c⟩ | d3
                · exact Or.inl d1
                · exact Or.inr (Or.inl ⟨d2a, d2b, d2c.imp (ackDeferredBelow_mono_local hsub) (fun hle => Nat.le_trans hle hnowLe)⟩)
                · exact Or.inr (Or.inr d3)
            unacked_rto_armed := fun j r' inc t0 ha ht0 => by
              rcases hactBack j r' inc ha with ⟨rfl, rfl, ha0⟩ | ⟨_, ha0⟩
              · obtain ⟨h1, h2⟩ := hDue.unacked_rto_armed j r0 inc t0 ha0 ht0
                refine ⟨h1, ?_⟩
                rcases h2 with d1 | d2 | d3
                · exact Or.inl d1
                · exact Or.inr (Or.inl d2)
                · exact Or.inr (Or.inr (d3.clock_mono hnowLe))
              · obtain ⟨h1, h2⟩ := hDue.unacked_rto_armed j r' inc t0 ha0 ht0
                refine ⟨h1, ?_⟩
                rcases h2 with d1 | d2 | d3
                · exact Or.inl d1
                · exact Or.inr (Or.inl d2)
                · exact Or.inr (Or.inr (d3.clock_mono hnowLe))
            unacked_retransmit_armed := fun j r' inc ha hlt => by
              rcases hactBack j r' inc ha with ⟨rfl, rfl, ha0⟩ | ⟨_, ha0⟩
              · exact (hDue.unacked_retransmit_armed j r0 inc ha0 hlt).imp id
                  (Or.imp (fun d => d.clock_mono hnowLe) id)
              · exact (hDue.unacked_retransmit_armed j r' inc ha0 hlt).imp id
                  (Or.imp (fun d => d.clock_mono hnowLe) id)
            zwp_armed := fun j r' inc b ha hpw hbuf => by
              rcases hactBack j r' inc ha with ⟨rfl, rfl, ha0⟩ | ⟨_, ha0⟩
              · obtain ⟨h1, h2⟩ := hDue.zwp_armed j r0 inc b ha0 hpw hbuf
                refine ⟨fun he => ?_, fun he => ?_⟩
                · rcases h1 he with d1 | d2 | d3 | d4
                  · exact Or.inl d1
                  · exact Or.inr (Or.inl d2)
                  · exact Or.inr (Or.inr (Or.inl d3))
                  · exact Or.inr (Or.inr (Or.inr (d4.clock_mono hnowLe)))
                · rcases h2 he with d1 | d2 | d3
                  · exact Or.inl d1
                  · exact Or.inr (Or.inl d2)
                  · exact Or.inr (Or.inr (d3.clock_mono hnowLe))
              · obtain ⟨h1, h2⟩ := hDue.zwp_armed j r' inc b ha0 hpw hbuf
                refine ⟨fun he => ?_, fun he => ?_⟩
                · rcases h1 he with d1 | d2 | d3 | d4
                  · exact Or.inl d1
                  · exact Or.inr (Or.inl d2)
                  · exact Or.inr (Or.inr (Or.inl d3))
                  · exact Or.inr (Or.inr (Or.inr (d4.clock_mono hnowLe)))
                · rcases h2 he with d1 | d2 | d3
                  · exact Or.inl d1
                  · exact Or.inr (Or.inl d2)
                  · exact Or.inr (Or.inr (d3.clock_mono hnowLe))
            fin_queued_ready := fun j r' inc ha h1 h2 h3 hfree => by
              rcases hactBack j r' inc ha with ⟨rfl, rfl, ha0⟩ | ⟨_, ha0⟩
              · exact hDue.fin_queued_ready j r0 inc ha0 h1 h2 h3 hfree
              · exact hDue.fin_queued_ready j r' inc ha0 h1 h2 h3 hfree
            fin_queued_progress := fun j r' inc ha hf => by
              rcases hactBack j r' inc ha with ⟨rfl, rfl, ha0⟩ | ⟨_, ha0⟩
              · rcases hDue.fin_queued_progress j r0 inc ha0 hf with d1 | d2 | d3 | d4
                · exact Or.inl d1
                · exact Or.inr (Or.inl d2)
                · exact Or.inr (Or.inr (Or.inl d3))
                · exact Or.inr (Or.inr (Or.inr (Nat.le_trans d4 (Nat.add_le_add_right hnowLe _))))
              · rcases hDue.fin_queued_progress j r' inc ha0 hf with d1 | d2 | d3 | d4
                · exact Or.inl d1
                · exact Or.inr (Or.inl d2)
                · exact Or.inr (Or.inr (Or.inl d3))
                · exact Or.inr (Or.inr (Or.inr (Nat.le_trans d4 (Nat.add_le_add_right hnowLe _))))
            unsent_progress := fun j r' inc ha hft hne hbuf huna => by
              rcases hactBack j r' inc ha with ⟨rfl, rfl, ha0⟩ | ⟨_, ha0⟩
              · rcases hDue.unsent_progress j r0 inc ha0 hft hne hbuf huna with d1 | d2 | d3
                · exact Or.inl d1
                · exact Or.inr (Or.inl d2)
                · exact Or.inr (Or.inr (Nat.le_trans d3 (Nat.add_le_add_right hnowLe _)))
              · rcases hDue.unsent_progress j r' inc ha0 hft hne hbuf huna with d1 | d2 | d3
                · exact Or.inl d1
                · exact Or.inr (Or.inl d2)
                · exact Or.inr (Or.inr (Nat.le_trans d3 (Nat.add_le_add_right hnowLe _)))
            pending_reset_tracked := fun j r' hs hne => by
              rcases hslotBack j r' hs with ⟨rfl, rfl⟩ | ⟨_, hs0⟩
              · exact hDue.pending_reset_tracked j r0 hslotI hne
              · exact hDue.pending_reset_tracked j r' hs0 hne
            pending_report_pullable := fun _ _ _ ha hno => absurd ha.2.2.2.no_pending_obl hno }

end Pull

#print axioms pull_of_same_hostLog

end TcpLayerTopRowsInvPlusHost
