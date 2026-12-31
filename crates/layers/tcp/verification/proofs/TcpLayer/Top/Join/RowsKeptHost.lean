import TcpLayer.Top.Join.RowsKept
import TcpLayer.Effect.Tcp.ClearDeferred
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Effect.Tcp.TickRowForTake
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Close.Pull
import TcpLayer.Lemmas.Timers.Deferred.UnblockedStep
import TcpLayer.Lemmas.Timers.Deferred.WalkRowColdMaskSound
import TcpLayer.Inv.OrphansShut

/-! # The host's own steps keep who holds each row

The clock step, a row's tick before a take, the walk that clears deferrals (`unblocked`)
and `pull`, each as one more step of a row frame. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopJoin

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {origin before after : Tcp M Bf Rn Rw Ow}

theorem rows_of_step_clock {asked now : U64} (run : Tcp.step_clock mem before asked = ok (now, after)) :
    after.rows = before.rows := by
  rw [TcpLayerStepClock.step_clock_ite] at run
  split at run <;> obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj run) <;> rfl

theorem RowsKept.of_step_clock {asked now : U64} (held : RowsKept mem origin before)
    (run : Tcp.step_clock mem before asked = ok (now, after)) : RowsKept mem origin after :=
  held.of_same_rows (rows_of_step_clock run)

/-- Clearing deferrals writes every row as the walk over the rows does. -/
theorem RowsRel.of_clear_deferred {R : conn.Conn Bf Rn → conn.Conn Bf Rn → Prop} (laws : TcpStorageLaws mem)
    (walked : ∀ marked row, R row (TcpLayerTopTimersDeferred.walkRow marked row)) {count : Usize}
    (countRead : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count before.rows = ok count)
    (run : Tcp.clear_deferred mem before = ok after) : RowsRel mem (fun _ => R) before after := by
  obtain ⟨_, cleared, sameCount, slots⟩ := TcpLayerTopTimersDeferred.clear_deferred_spec mem laws.rows before
    (fun _ => ⟨count, countRead⟩)
  obtain rfl := Library.ok_inj (cleared.symm.trans run)
  refine ⟨fun i row present => ?_, fun i old present => ?_, sameCount⟩
  · obtain ⟨prior, slot, rfl⟩ := (slots i row).mp present
    exact ⟨prior, slot, walked _ prior⟩
  · exact ⟨_, (slots i _).mpr ⟨old, present, rfl⟩, walked _ old⟩

/-- `unblocked` clears the deferrals, or leaves the host as it is. -/
theorem RowsRel.of_unblocked {R : conn.Conn Bf Rn → conn.Conn Bf Rn → Prop} (laws : TcpStorageLaws mem)
    (refl : ∀ row, R row row) (walked : ∀ marked row, R row (TcpLayerTopTimersDeferred.walkRow marked row))
    (run : (tcpTakes mem).LayerInst.unblocked before = ok after) : RowsRel mem (fun _ => R) before after := by
  rw [TcpLayerTopTimersDeferred.unblocked_spec] at run
  split at run
  · have cleared := run
    rw [TcpEffect.Tcp.clear_deferred_eq] at run
    simp only [lift, bind_ok] at run
    split at run
    · obtain ⟨_, counted, _⟩ := Library.bind_ok_inv run
      exact .of_clear_deferred laws walked counted cleared
    · obtain rfl := Library.ok_inj run
      exact .of_rows (fun _ => refl) rfl
  · obtain rfl := Library.ok_inj run
    exact .of_rows (fun _ => refl) rfl

/-- The walk changes scheduling fields only. -/
theorem SameHolder.of_walk (marked : Bool) (row : conn.Conn Bf Rn) :
    SameHolder row (TcpLayerTopTimersDeferred.walkRow marked row) := by
  obtain ⟨_, _, shaped⟩ := TcpLayerTopTimersDeferred.walkRow_eq marked row
  rw [shaped]
  exact .of_waiter (by keeps_row)

theorem RowsKept.of_unblocked (laws : TcpStorageLaws mem) {count : Usize}
    (held : RowsKept mem origin before)
    (countRead : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count before.rows = ok count)
    (run : (tcpTakes mem).LayerInst.unblocked before = ok after) : RowsKept mem origin after := by
  rw [TcpLayerTopTimersDeferred.unblocked_spec] at run
  split at run
  · exact held.trans (.of_clear_deferred laws .of_walk countRead run)
  · obtain rfl := Library.ok_inj run
    exact held

theorem RowsKept.of_tick_row (laws : TcpStorageLaws mem) {at_ : Usize} {now : U64} {closed : Bool}
    (held : RowsKept mem origin before)
    (run : Tcp.tick_row_for_take mem before at_ now = ok (closed, after)) :
    RowsKept mem origin after := by
  cases (TcpLayerTickRowForTake.tick_row_for_take_effect mem before at_ now closed after).mp run with
  | vacant slot =>
    exact held.trans (.of_rows (laws.rows.2.2.2 _ _ _ slot))
  | live slot tick =>
    dsimp only [TcpLayerTickRowForTake.TickRun] at tick
    refine held.of_row_write laws slot rfl (.of_waiter ?_)
    split at tick
    · have same := TcpEffect.tick_waiter tick
      exact same
    · obtain rfl := tick
      keeps_row

/-- `pull` drops the mark of a row with no report to hand up, and hands up one report: it writes reports alone. -/
theorem RowsRel.of_pull (laws : TcpStorageLaws mem) {now : U64} {up}
    (run : (tcpTakes mem).pull before now = ok (up, after)) :
    RowsRel mem (fun _ old row => ∃ reports, row = { old with reports }) before after := by
  have skimmed : ∀ {t : Rw} {lo hi : Nat}, TcpLayerTopClosePull.Skimmed mem before.rows t lo hi →
      ∀ i, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row t i =
          mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row before.rows i ∨
        ∃ old row, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row before.rows i = ok (some old) ∧
          mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row t i = ok (some row) ∧
          ∃ reports, row = { old with reports } := by
    intro t lo hi skim i
    by_cases inside : lo ≤ i.val ∧ i.val < hi
    · obtain ⟨o, read, _, late⟩ := (skim.2 i).1 inside.1 inside.2
      cases o with
      | none => exact .inl (late.trans read.symm)
      | some old =>
        simp only [TcpLayerTopClosePull.skim] at late
        split at late
        · exact .inr ⟨old, _, read, late, _, rfl⟩
        · exact .inl (late.trans read.symm)
    · exact .inl ((skim.2 i).2 inside)
  have all : ∀ (_ : Usize) (row : conn.Conn Bf Rn), ∃ reports, row = { row with reports } := fun _ _ => ⟨_, rfl⟩
  have spec := TcpLayerTopClosePull.takes_pull_spec mem before now
  change (tcpTakes mem).pull before now = _ at spec
  rw [run] at spec
  cases owed : before.reports_owed with
  | false =>
    rw [owed] at spec
    obtain ⟨_, rfl⟩ := Library.ok_pair_inj spec
    exact .of_rows all rfl
  | true =>
    rw [ite_eq_left owed] at spec
    let clocked : Tcp M Bf Rn Rw Ow := if before.clock.val < (TcpLayerStepClock.clockAt now).val then
      { before with clock := TcpLayerStepClock.clockAt now } else before
    have same : clocked.rows = before.rows := by
      dsimp only [clocked]; split <;> rfl
    have native := spec.symm
    rw [TcpEffect.Tcp.pull_report_eq] at native
    obtain ⟨count, countRead, _⟩ := Library.bind_ok_inv native
    obtain ⟨_, t, _, pulled, out⟩ := TcpLayerTopClosePull.pull_report_spec mem laws.rows clocked count countRead
    obtain ⟨_, rfl⟩ := Library.ok_pair_inj (spec.trans pulled)
    rw [same] at out
    rcases out with ⟨_, _, skim⟩ | ⟨i, row, _, reports, tr, _, _, skim, read, _, _, _, counted, reads, _⟩
    · exact .of_reads all skim.1 (skimmed skim)
    · refine .of_reads all (counted.trans skim.1) fun j => ?_
      by_cases chosen : j = i
      · subst chosen
        exact .inr ⟨row, { row with reports }, read, (reads j).trans (ite_eq_left rfl), _, rfl⟩
      · rcases skimmed skim j with same | ⟨old, next, prior, late, holder⟩
        · exact .inl ((reads j).trans ((ite_eq_right chosen).trans same))
        · exact .inr ⟨old, next, prior, (reads j).trans ((ite_eq_right chosen).trans late), holder⟩

theorem RowsKept.of_pull (laws : TcpStorageLaws mem) {now : U64} {up} (held : RowsKept mem origin before)
    (run : (tcpTakes mem).pull before now = ok (up, after)) : RowsKept mem origin after :=
  held.trans ((RowsRel.of_pull laws run).mono fun _ _ _ ⟨_, same⟩ => by
    subst same; exact .of_waiter (by keeps_row))

#print axioms RowsKept.of_pull
#print axioms RowsKept.of_unblocked
#print axioms RowsKept.of_tick_row

end TcpLayerTopJoin
