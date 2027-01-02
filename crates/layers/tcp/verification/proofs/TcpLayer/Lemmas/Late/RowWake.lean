import TcpLayer.Lemmas.Timers.Plan.PlanKeepAlive
import TcpLayer.Lemmas.Timers.Wake.Step.RecoverableOfRelDueAtSync
import TcpLayer.Effect.Tcp.Earliest

/-! # The host's wake against one row

`Tcp::wake` is no later than the timers of any row that is not put off at the host's clock, and it is
0 for such a row that owes a segment, or that was put off earlier. For a row put off at the host's clock it
is no later than the row's timers or the next millisecond, whichever is later, and it is 0 once the row's user
timeout is reached. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv
open TcpLayerHostWalks (walk)
open TcpLayerTopTimersWake (planOf walkEnd earliest_loop_spec near_max_loop_spec)
open TcpLayerTopTimersPlan (planOf_total)
open TcpLayerTopTimersWakeStep (isDefRow earliest_deferred_with_bounds)
open TcpLayerScoreboard (ok_inj)
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace TcpLayerLetGo

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize}
  {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
  {i : Usize} {row : conn.Conn Bf Rn} {w : U64}

/-- The layer below put the row off, and the host's clock has not moved since. -/
def RowPutOff (s : Tcp M Bf Rn Rw Ow) (row : conn.Conn Bf Rn) : Prop :=
  (row.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0 ∧ s.clock = s.deferred_at

/-- The row plans a segment. -/
def Plans (mem : memory.Memory M Bf Rn Rw Ow) (row : conn.Conn Bf Rn) : Prop :=
  ∀ p, planOf mem row = ok p → p ≠ .Nothing

/-- The row owes a segment now, or the layer below put it off. -/
def OwesNow (mem : memory.Memory M Bf Rn Rw Ow) (row : conn.Conn Bf Rn) : Prop :=
  (Plans mem row ∧ row.owes = true) ∨ (row.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0

/-- The row of the connection `nm`, unless the layer below put it off, has no timer before `w`, and owes nothing now when `w` is
not 0. -/
def RowWakes (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow) (nm : Nat) (w : U64) : Prop :=
  ∀ ⦃i row⦄, SlotSome mem s i row → slotRecordId i row = nm → row.state ≠ .Closed → ¬ RowPutOff s row →
    w.val ≤ row.timers.wake.val ∧ (OwesNow mem row → w.val = 0)

private theorem le_far (x : U64) : x.val ≤ seq.FAR.val := by rw [seq.FAR_val]; scalar_tac

/-- The least time of a walk, when it is `FAR` or the wake, is no later than what it is no later
than. -/
private theorem wake_le {m b : U64} (least : m.val ≤ b.val) (same : m ≠ seq.FAR → w = m) :
    w.val ≤ b.val := by
  by_cases far : m = seq.FAR
  · have := le_far w
    rw [far] at least
    omega
  · rw [same far]; exact least

/-- The wake against a row that is not put off, and against one that is. -/
theorem wake_row (rows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (queue : HostQueueInv mem laws s l) (slot : SlotSome mem s i row) (live : row.state ≠ .Closed)
    (run : (tcpTakes mem).LayerInst.wake s = ok w) :
    (¬ RowPutOff s row → w.val ≤ row.timers.wake.val ∧ (OwesNow mem row → w.val = 0)) ∧
      (RowPutOff s row → w.val ≤ max (s.deferred_at.val + 1) (TcpEffect.dueAfter row.timers s.deferred_at).val ∧
        (row.user_timeout_at.val ≤ s.clock.val → w.val = 0)) := by
  change Tcp.earliest mem s = ok w at run
  obtain ⟨count, counted, _⟩ := rows.count_ok
  have plans : ∀ (j : Usize) (row : conn.Conn Bf Rn), j.val < count.val →
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j = ok (some row) →
      ∃ p, planOf mem row = ok p :=
    fun j row inside read => planOf_total mem laws config key rows ⟨count, counted, inside, read⟩
  obtain ⟨n, countedAgain, inside, read⟩ := id slot
  rw [counted] at countedAgain
  obtain rfl := ok_inj countedAgain
  have atZero : w = 0#u64 →
      (¬ RowPutOff s row → w.val ≤ row.timers.wake.val ∧ (OwesNow mem row → w.val = 0)) ∧
        (RowPutOff s row → w.val ≤ max (s.deferred_at.val + 1) (TcpEffect.dueAfter row.timers s.deferred_at).val ∧
          (row.user_timeout_at.val ≤ s.clock.val → w.val = 0)) := by
    rintro rfl
    exact ⟨fun _ => ⟨Nat.zero_le _, fun _ => rfl⟩, fun _ => ⟨Nat.zero_le _, fun _ => rfl⟩⟩
  have masked (bit : (row.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0) :
      ((s.deferred_mask &&& DEFERRED_ROWS) != 0#u8) = true :=
    bne_iff_ne.mpr (queue.deferred_rows_sync ⟨i, row, slot, live, bit⟩)
  rw [TcpEffect.Tcp.earliest_eq] at run
  split at run
  · exact atZero (ok_inj run).symm
  by_cases putOff : (s.deferred_mask != 0#u8) = true
  · simp only [putOff, ↓reduceIte] at run
    obtain ⟨w', run', facts, deferred⟩ := earliest_deferred_with_bounds mem laws.rows s count counted
      plans _ ((owedLaw laws).as_ref s.owed)
    rw [run'] at run
    obtain rfl := ok_inj run
    refine ⟨fun free => ?_, fun ⟨bit, _⟩ => ⟨(deferred i row inside read ⟨masked bit, bit⟩).2, fun late => ?_⟩⟩
    swap
    · rcases facts with zero | ⟨-, calm, -⟩
      · rw [zero]; rfl
      · exact (calm ⟨i, row, Nat.zero_le _, inside, read, .inr ⟨⟨masked bit, bit⟩, late⟩⟩).elim
    rcases facts with zero | ⟨sameClock, cold, m, least, same, _⟩
    · exact (atZero zero).1 free
    have notDeferred : ¬ isDefRow ((s.deferred_mask &&& DEFERRED_ROWS) != 0#u8) row :=
      fun marked => free ⟨marked.2, sameClock i row inside read marked⟩
    refine ⟨wake_le (least.2 i row (Nat.zero_le _) inside read notDeferred) same, fun owes => ?_⟩
    rcases owes with owes | bit
    swap
    · exact absurd ⟨masked bit, bit⟩ notDeferred
    obtain ⟨p, plan⟩ := plans i row inside read
    exact (cold ⟨i, row, Nat.zero_le _, inside, read, .inl ⟨notDeferred, p, plan, owes.2,
      Or.inr (owes.1 p plan)⟩⟩).elim
  · have none_ : (s.deferred_mask != 0#u8) = false := Bool.eq_false_iff.mpr putOff
    simp only [none_, Bool.false_eq_true, ↓reduceIte, counted, bind_ok] at run
    change walk mem s count seq.FAR 0#usize = ok w at run
    have unmarked : (row.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0 := by
      by_contra bit
      have mask := masked bit
      rw [bne_eq_false_iff_eq.mp none_] at mask
      have zero : (0#u8 &&& DEFERRED_ROWS) = 0#u8 := by
        apply UScalar.eq_of_val_eq
        rw [UScalar.val_and]
        simp
      rw [zero] at mask
      simp at mask
    refine ⟨fun _ => ?_, fun marked => (marked.1 unmarked).elim⟩
    rcases earliest_loop_spec mem laws.rows s count.val count 0#usize seq.FAR (by simp)
        (fun j row _ inside read _ => plans j row inside read) with ⟨_, zero⟩ | ⟨cold, m, least, finish⟩
    · rw [zero] at run
      exact (atZero (ok_inj run).symm).1 (fun marked => marked.1 unmarked)
    rw [finish] at run
    have same : m ≠ seq.FAR → w = m := by
      intro near
      unfold walkEnd at run
      simp only [near, false_and, ↓reduceIte] at run
      exact (ok_inj run).symm
    refine ⟨wake_le (least.2.1 i row (Nat.zero_le _) inside read) same, fun owes => ?_⟩
    rcases owes with owes | bit
    swap
    · exact absurd unmarked bit
    obtain ⟨p, plan⟩ := plans i row inside read
    exact (cold ⟨i, row, p, Nat.zero_le _, inside, read, plan, owes.2,
      Or.inr (owes.1 p plan)⟩).elim

end TcpLayerLetGo
