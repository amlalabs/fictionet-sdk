import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSerialEquivalence
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.ResetProgress
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Effect.Tcp.HostWalks
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Recoverable.ConnLogs
import TcpLayer.Lemmas.Recoverable.OnTime.OnTimeOfRelSameHost
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Plan.PlanOfTotal
import TcpLayer.Lemmas.Timers.Wake
import TcpLayer.Lemmas.Timers.Wake.Step.RecoverableOfRelDueAtSync
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Tcp.Earliest
import TcpLayer.Effect.Tcp.EarliestNearMax
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopRecoverable
open TcpLayerHostWalks (walk dwalk)
open TcpLayerTopTimersWake (Hot planOf lessWake HotIn MinIn walkEnd earliest_loop_spec near_max_loop_spec)
open TcpLayerTopTimersPlan (planOf_total ack_owed_plan_not_nothing)
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok ok_of_spec)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersWakeStep

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

/-! ## `wake_step` theorem -/

variable {M Bf Rn Rw Ow : Type}

/-- Complete unconditional proof of `Phase4Timers.wake_step`. -/
theorem wake_step {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (hRel : TcpTopRel mem laws config key cookieKey deviceMtu s l h) :
    let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
    ∃ w : U64, (tcpTakes mem).LayerInst.wake s = ok w ∧
      (r.Recoverable l (r.latest l) → ∀ t, ¬ r.Recoverable l t → w.val ≠ U64.max ∧ w.val < t) := by
  intro r
  obtain ⟨cs, hR, hRows, hNB, hDue⟩ := hRel.witness
  obtain ⟨count, hcnt, _⟩ := hRows.count_ok
  have hplan_all : ∀ (j : Usize) (row : conn.Conn Bf Rn), j.val < count.val →
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j = ok (some row) →
      ∃ p, planOf mem row = ok p :=
    fun j row hj hrow =>
      planOf_total mem laws config key hRows ⟨count, hcnt, hj, hrow⟩
  have hzero_ok : ∀ (t : Nat), r.Recoverable l (r.latest l) → ¬ r.Recoverable l t →
      (0#u64).val ≠ U64.max ∧ (0#u64).val < t := by
    intro t hrec hnot
    have hlt : s.clock.val < t := by
      by_contra hle
      have hle' : t ≤ r.latest l := by rw [← hRel.clock_inv.clock_eq]; omega
      exact hnot (recoverable_mono_le hle' hrec)
    exact ⟨by simp [U64.max, UScalar.max, U64.numBits], by change 0 < t; omega⟩
  change ∃ w : U64, Tcp.earliest mem s = ok w ∧ _
  simp only [TcpEffect.Tcp.earliest_eq]
  simp only [lift, bind_ok]
  by_cases h1 : ((s.owed_len > 0#usize) && ((s.deferred_mask &&& DEFERRED_OWED) = 0#u8)) = true
  · exact ⟨0#u64, by simp only [h1, ↓reduceIte], fun hrec t hnot => hzero_ok t hrec hnot⟩
  · simp only [h1, ↓reduceIte]
    by_cases hdef : (s.deferred_mask != 0#u8) = true
    · -- Deferred path: `Tcp.earliest_deferred`
      simp only [hdef, ↓reduceIte]
      obtain ⟨w, hw, hw_spec⟩ := earliest_deferred_spec mem laws.rows s count hcnt hplan_all
        _ ((owedLaw laws).as_ref s.owed)
      refine ⟨w, hw, fun hrec t hnot => ?_⟩
      have hlt_clk : s.clock.val < t := by
        by_contra hle
        have hle' : t ≤ r.latest l := by rw [← hRel.clock_inv.clock_eq]; omega
        exact hnot (recoverable_mono_le hle' hrec)
      rcases hw_spec with rfl | ⟨hclk_eq, hnohot, m, hnd, hwm, _⟩
      · exact hzero_ok t hrec hnot
      · -- Show `m ≠ FAR` and `m.val < t`; then `w = m` gives `w.val ≠ U64.max ∧ w.val < t`!
        have clock_for (i : Usize) (row : conn.Conn Bf Rn) (slot : SlotSome mem s i row)
            (bit : (row.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0) :
            s.clock = s.deferred_at := by
          have live : row.incarnation.state ≠ .Closed := fun closed =>
            bit ((hRows.slot_wf i row slot).closed closed).2.2
          have mask := hRel.host_queue.deferred_rows_sync ⟨i, row, slot, live, bit⟩
          obtain ⟨n, hn, hi, hr⟩ := slot
          rw [hcnt] at hn
          obtain rfl := ok_inj hn
          exact hclk_eq i row hi hr ⟨bne_iff_ne.mpr mask, bit⟩
        have hm_ne_far : m ≠ seq.FAR := by
          intro hmfar
          apply hnot
          apply recoverable_of_rel_due_at_sync hRel.clock_inv hRel.host_queue hR hRows hDue
            (Nat.le_of_lt hlt_clk) hrec
          intro i row inc hact
          by_cases hbit : (row.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0
          · left
            rw [clock_for i row hact.1 hbit]
            exact hRel.host_queue.deferred_row_logged i row hact.1 hact.2.1 hbit
          · right
            have hnd_row : ¬ isDefRow ((s.deferred_mask &&& DEFERRED_ROWS) != 0#u8) row :=
              fun hd => hbit hd.2
            obtain ⟨n, hn, hilt, hrow⟩ := hact.1
            rw [hcnt] at hn; obtain rfl := ok_inj hn
            refine ⟨?_, ?_⟩
            · intro hs1 hs2 hs3 ⟨hao, how⟩
              obtain ⟨p, hp⟩ := hplan_all i row hilt hrow
              have hpn := ack_owed_plan_not_nothing mem row p hp hao hs1 hs2 hs3
              exact hnohot ⟨i, row, p, Nat.zero_le _, hilt, hrow, hnd_row, hp, ⟨how, Or.inr hpn⟩⟩
            · intro hack_ne
              have hmle := hnd.2 i row (Nat.zero_le _) hilt hrow hnd_row
              have hweq := hNB.timers_wake_eq i row ⟨count, hcnt, hilt, hrow⟩
              simp only [conn.Conn.timers] at hweq
              rw [hmfar, seq.FAR_val] at hmle
              have hwfar : row.incarnation.timers.ack.val = seq.FAR.val := by
                have hle : row.incarnation.timers.ack.val ≤ seq.FAR.val := by rw [seq.FAR_val]; scalar_tac
                have hfv := seq.FAR_val
                omega
              exact absurd (UScalar.eq_of_val_eq hwfar) hack_ne
        have hw_eq_m : w = m := hwm hm_ne_far
        have hw_ne_max : w.val ≠ U64.max := by
          intro hmax; apply hm_ne_far
          apply UScalar.eq_of_val_eq
          rw [← hw_eq_m, hmax, seq.FAR_val]; scalar_tac
        have hw_lt_t : w.val < t := by
          by_contra hge
          apply hnot
          apply recoverable_of_rel_due_at_sync hRel.clock_inv hRel.host_queue hR hRows hDue
            (Nat.le_of_lt hlt_clk) hrec
          intro i row inc hact
          by_cases hbit : (row.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0
          · left
            rw [clock_for i row hact.1 hbit]
            exact hRel.host_queue.deferred_row_logged i row hact.1 hact.2.1 hbit
          · right
            have hnd_row : ¬ isDefRow ((s.deferred_mask &&& DEFERRED_ROWS) != 0#u8) row :=
              fun hd => hbit hd.2
            obtain ⟨n, hn, hilt, hrow⟩ := hact.1
            rw [hcnt] at hn; obtain rfl := ok_inj hn
            refine ⟨?_, ?_⟩
            · intro hs1 hs2 hs3 ⟨hao, how⟩
              obtain ⟨p, hp⟩ := hplan_all i row hilt hrow
              have hpn := ack_owed_plan_not_nothing mem row p hp hao hs1 hs2 hs3
              exact hnohot ⟨i, row, p, Nat.zero_le _, hilt, hrow, hnd_row, hp, ⟨how, Or.inr hpn⟩⟩
            · intro _
              have hmle := hnd.2 i row (Nat.zero_le _) hilt hrow hnd_row
              have hweq := hNB.timers_wake_eq i row ⟨count, hcnt, hilt, hrow⟩
              simp only [conn.Conn.timers] at hweq
              rw [← hw_eq_m] at hmle
              omega
        exact ⟨hw_ne_max, hw_lt_t⟩
    · -- Non-deferred path: `Tcp.earliest_loop`
      have hdef_f : (s.deferred_mask != 0#u8) = false := Bool.eq_false_iff.mpr hdef
      simp only [hdef_f, Bool.false_eq_true, ↓reduceIte, hcnt, bind_ok]
      change ∃ w : U64, walk mem s count seq.FAR 0#usize = ok w ∧ _
      rcases earliest_loop_spec mem laws.rows s count.val count 0#usize seq.FAR (by simp)
          (fun j row _ hj hr _ => hplan_all j row hj hr) with ⟨_, h0⟩ | ⟨hnohot, m, hmin, hend⟩
      · exact ⟨0#u64, h0, fun hrec t hnot => hzero_ok t hrec hnot⟩
      · have hwe : ∃ w, walkEnd mem s m = ok w ∧ (m ≠ seq.FAR → w = m) := by
          unfold walkEnd
          by_cases hc : m = seq.FAR ∧ seq.FAR.val / 2 ≤ s.clock.val
          · simp only [hc.1, hc.2, and_self, ↓reduceIte]
            simp only [TcpEffect.Tcp.earliest_near_max_eq]
            rw [hcnt, bind_ok]
            obtain ⟨w, hw, _, _⟩ := near_max_loop_spec mem laws.rows s.rows count.val count 0#usize (by simp)
            exact ⟨w, hw, fun h => absurd rfl h⟩
          · exact ⟨m, by simp [hc], fun _ => rfl⟩
        obtain ⟨w, hw, hwm⟩ := hwe
        refine ⟨w, hend.trans hw, fun hrec t hnot => ?_⟩
        have hlt_clk : s.clock.val < t := by
          by_contra hle
          have hle' : t ≤ r.latest l := by rw [← hRel.clock_inv.clock_eq]; omega
          exact hnot (recoverable_mono_le hle' hrec)
        have hm_ne_far : m ≠ seq.FAR := by
          intro hmfar
          apply hnot
          apply recoverable_of_rel_due_at_sync hRel.clock_inv hRel.host_queue hR hRows hDue
            (Nat.le_of_lt hlt_clk) hrec
          intro i row inc hact
          right
          obtain ⟨n, hn, hilt, hrow⟩ := hact.1
          rw [hcnt] at hn; obtain rfl := ok_inj hn
          refine ⟨?_, ?_⟩
          · intro hs1 hs2 hs3 ⟨hao, how⟩
            obtain ⟨p, hp⟩ := hplan_all i row hilt hrow
            have hpn := ack_owed_plan_not_nothing mem row p hp hao hs1 hs2 hs3
            exact hnohot ⟨i, row, p, Nat.zero_le _, hilt, hrow, hp, ⟨how, Or.inr hpn⟩⟩
          · intro hack_ne
            have hmle := hmin.2.1 i row (Nat.zero_le _) hilt hrow
            have hweq := hNB.timers_wake_eq i row ⟨count, hcnt, hilt, hrow⟩
            simp only [conn.Conn.timers] at hweq
            rw [hmfar, seq.FAR_val] at hmle
            have hwfar : row.incarnation.timers.ack.val = seq.FAR.val := by
              have hle : row.incarnation.timers.ack.val ≤ seq.FAR.val := by rw [seq.FAR_val]; scalar_tac
              have hfv := seq.FAR_val
              omega
            exact absurd (UScalar.eq_of_val_eq hwfar) hack_ne
        have hw_eq_m : w = m := hwm hm_ne_far
        have hw_ne_max : w.val ≠ U64.max := by
          intro hmax; apply hm_ne_far
          apply UScalar.eq_of_val_eq
          rw [← hw_eq_m, hmax, seq.FAR_val]; scalar_tac
        have hw_lt_t : w.val < t := by
          by_contra hge
          apply hnot
          apply recoverable_of_rel_due_at_sync hRel.clock_inv hRel.host_queue hR hRows hDue
            (Nat.le_of_lt hlt_clk) hrec
          intro i row inc hact
          right
          obtain ⟨n, hn, hilt, hrow⟩ := hact.1
          rw [hcnt] at hn; obtain rfl := ok_inj hn
          refine ⟨?_, ?_⟩
          · intro hs1 hs2 hs3 ⟨hao, how⟩
            obtain ⟨p, hp⟩ := hplan_all i row hilt hrow
            have hpn := ack_owed_plan_not_nothing mem row p hp hao hs1 hs2 hs3
            exact hnohot ⟨i, row, p, Nat.zero_le _, hilt, hrow, hp, ⟨how, Or.inr hpn⟩⟩
          · intro _
            have hmle := hmin.2.1 i row (Nat.zero_le _) hilt hrow
            have hweq := hNB.timers_wake_eq i row ⟨count, hcnt, hilt, hrow⟩
            simp only [conn.Conn.timers] at hweq
            rw [← hw_eq_m] at hmle
            omega
        exact ⟨hw_ne_max, hw_lt_t⟩

#print axioms wake_step

end TcpLayerTopTimersWakeStep
