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
import TcpLayer.Lemmas.Timers.Wake.AcksQuiet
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

/-- `wake` answers 0, or a time before which no ACK is due; `U64.max` when none is due at all. -/
theorem wake_quiet {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {cs : Nat → List (Inc Msg)}
    (queue : HostQueueInv mem laws s l) (rows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (timed : NotBeforeInv deviceMtu mem laws s cs l) :
    ∃ w : U64, (tcpTakes mem).LayerInst.wake s = ok w ∧
      (w = 0#u64 ∨ ∀ t, w.val = U64.max ∨ t ≤ w.val → AcksQuiet deviceMtu laws s cs l t) := by
  obtain ⟨count, hcnt, _⟩ := rows.count_ok
  have hplan_all : ∀ (j : Usize) (row : conn.Conn Bf Rn), j.val < count.val →
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j = ok (some row) →
      ∃ p, planOf mem row = ok p :=
    fun j row hj hrow => planOf_total mem laws config key rows ⟨count, hcnt, hj, hrow⟩
  have at_ {i : Usize} {row : conn.Conn Bf Rn} (slot : SlotSome mem s i row) : i.val < count.val ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows i = ok (some row) := by
    obtain ⟨n, hn, hi, hr⟩ := slot
    rw [hcnt] at hn
    obtain rfl := ok_inj hn
    exact ⟨hi, hr⟩
  -- The answer is the least time `m`, unless `m` is `FAR`: then no row has a time.
  have low {w m : U64} (same : m ≠ seq.FAR → w = m) {t : Nat} (late : w.val = U64.max ∨ t ≤ w.val) :
      m = seq.FAR ∨ t ≤ m.val := by
    by_cases far : m = seq.FAR
    · exact .inl far
    · rw [same far] at late
      refine .inr (late.resolve_left fun most => far (UScalar.eq_of_val_eq ?_))
      rw [most, seq.FAR_val]; scalar_tac
  change ∃ w : U64, Tcp.earliest mem s = ok w ∧ _
  simp only [TcpEffect.Tcp.earliest_eq]
  simp only [lift, bind_ok]
  by_cases h1 : ((s.owed_len > 0#usize) && ((s.deferred_mask &&& DEFERRED_OWED) = 0#u8)) = true
  · exact ⟨0#u64, by simp only [h1, ↓reduceIte], .inl rfl⟩
  · simp only [h1, ↓reduceIte]
    by_cases hdef : (s.deferred_mask != 0#u8) = true
    · -- Deferred path: `Tcp.earliest_deferred`
      simp only [hdef, ↓reduceIte]
      obtain ⟨w, hw, hw_spec⟩ := earliest_deferred_spec mem laws.rows s count hcnt hplan_all
        _ ((owedLaw laws).as_ref s.owed)
      refine ⟨w, hw, hw_spec.imp_right fun ⟨hclk_eq, hnohot, m, hnd, hwm, _⟩ t late => ?_⟩
      refine acksQuiet_of_least rows timed (low hwm late) fun i row slot live => ?_
      obtain ⟨hi, hr⟩ := at_ slot
      by_cases bit : (row.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0
      · have mask := queue.deferred_rows_sync ⟨i, row, slot, live, bit⟩
        left
        rw [hclk_eq i row hi hr ⟨bne_iff_ne.mpr mask, bit⟩]
        exact queue.deferred_row_logged i row slot live bit
      · right
        have free : ¬ isDefRow ((s.deferred_mask &&& DEFERRED_ROWS) != 0#u8) row := fun d => bit d.2
        exact ⟨not_not.mp bit, fun p plan owes => by_contra fun some_ =>
          hnohot ⟨i, row, Nat.zero_le _, hi, hr, .inl ⟨free, p, plan, owes, .inr some_⟩⟩,
          hnd.2 i row (Nat.zero_le _) hi hr free⟩
    · -- Non-deferred path: `Tcp.earliest_loop`
      have hdef_f : (s.deferred_mask != 0#u8) = false := Bool.eq_false_iff.mpr hdef
      simp only [hdef_f, Bool.false_eq_true, ↓reduceIte, hcnt, bind_ok]
      change ∃ w : U64, walk mem s count seq.FAR 0#usize = ok w ∧ _
      rcases earliest_loop_spec mem laws.rows s count.val count 0#usize seq.FAR (by simp)
          (fun j row _ hj hr _ => hplan_all j row hj hr) with ⟨_, h0⟩ | ⟨hnohot, m, hmin, hend⟩
      · exact ⟨0#u64, h0, .inl rfl⟩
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
        refine ⟨w, hend.trans hw, .inr fun t late => ?_⟩
        refine acksQuiet_of_least rows timed (low hwm late) fun i row slot live => .inr ?_
        obtain ⟨hi, hr⟩ := at_ slot
        have here : (row.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0 := by
          by_contra bit
          have mask := queue.deferred_rows_sync ⟨i, row, slot, live, bit⟩
          rw [not_not.mp fun some_ => hdef (bne_iff_ne.mpr some_)] at mask
          refine mask (UScalar.eq_of_val_eq ?_)
          rw [UScalar.val_and]; change (0 &&& DEFERRED_ROWS.val) = 0; simp
        exact ⟨here, fun p plan owes => by_contra fun some_ =>
          hnohot ⟨i, row, p, Nat.zero_le _, hi, hr, plan, owes, .inr some_⟩,
          hmin.2.1 i row (Nat.zero_le _) hi hr⟩

/-- Complete unconditional proof of `MeetsRfc.wake`. -/
theorem wake_step {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (hRel : TcpTopRel mem laws config key cookieKey deviceMtu s l h) :
    let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
    ∃ w : U64, (tcpTakes mem).LayerInst.wake s = ok w ∧
      (r.Recoverable l (r.latest l) → ∀ t, ¬ r.Recoverable l t → w.val ≠ U64.max ∧ w.val < t) := by
  intro r
  obtain ⟨cs, hR, hRows, hNB, hDue⟩ := hRel.witness
  obtain ⟨w, run, answers⟩ := wake_quiet hRel.host_queue hRows hNB
  refine ⟨w, run, fun hrec t hnot => ?_⟩
  have hlt : s.clock.val < t := by
    by_contra hle
    have hle' : t ≤ r.latest l := by rw [← hRel.clock_inv.clock_eq]; omega
    exact hnot (recoverable_mono_le hle' hrec)
  rcases answers with rfl | quiet
  · exact ⟨by simp [U64.max, UScalar.max, U64.numBits], by change 0 < t; omega⟩
  · by_contra late
    exact hnot (recoverable_of_rel_due_at_sync hRel.clock_inv hRel.host_queue hR hRows hDue
      (Nat.le_of_lt hlt) hrec (quiet t (by by_contra other; rw [not_or, Nat.not_le] at other; exact late other)).rows)

#print axioms wake_step

end TcpLayerTopTimersWakeStep
