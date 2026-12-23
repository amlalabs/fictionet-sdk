import StackProofs.Top.Glue.PollEntryPrefixPullRuns
import StackProofs.Top.Glue.PollCachedGuardsCore

/-! The report scan can change the report fields in a TCP row. The
scheduler reads the row's pending send and timer, which survive the scan. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_layer_tcp fictionet_stack
open Machines.Storage TcpLayerTopClosePull
open TcpEffect (owed_or_mask_zero)

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM B G C O : Type} {mem : memory.Memory TM B G C O}

local notation "ops" => mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

structure ReportRows (mem : memory.Memory TM B G C O) (before after : C) : Prop where
  count : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count after =
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count before
  seen : ∀ i row, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row after i = ok (some row) →
    ∃ old reports, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row before i = ok (some old) ∧
      row = { old with reports }

namespace ReportRows

variable {t t' : C}

private theorem skimmed {lo hi} (run : Skimmed mem t t' lo hi) : ReportRows mem t t' := by
  refine ⟨run.1, ?_⟩
  intro i row read
  by_cases inside : lo ≤ i.val ∧ i.val < hi
  · obtain ⟨o, old, _, current⟩ := (run.2 i).1 inside.1 inside.2
    have eq := Library.ok_inj (current.symm.trans read)
    cases o with
    | none => cases eq
    | some orig =>
      simp only [skim] at eq
      split at eq <;> exact ⟨orig, _, old, (Option.some.inj eq).symm⟩
  · exact ⟨row, row.reports, ((run.2 i).2 inside).symm.trans read, rfl⟩

theorem of_loop {before after count at_ p}
    (run : LoopOut mem t before count at_ p t' after) : ReportRows mem t t' := by
  rcases run with ⟨_, _, skip⟩ | ⟨i, old, _, reports, _, _, _, skip, read, _, _, _, count, written, _⟩
  · exact skimmed skip
  refine ⟨count.trans skip.1, ?_⟩
  intro j row seen
  rw [written] at seen
  split at seen
  · rename_i eq
    subst j
    cases Option.some.inj (Library.ok_inj seen)
    exact ⟨old, reports, read, rfl⟩
  · exact (skimmed skip).seen j row seen

/-- The single-row shortcut provides the same all-quiet fact used by the
general scan, even when a later clock no longer takes the shortcut. -/
private theorem single {host : Tcp TM B G C O} {wake tick}
    (read : Tcp.single_row_idle_wake mem host = ok wake)
    (nz : wake ≠ 0#u64) (early : tick < wake) :
    ∃ n, (ops).count host.rows = ok n ∧ host.owed_len = 0#usize ∧ host.deferred_mask = 0#u8 ∧
      ∀ i row, i < n → (ops).row host.rows i = ok (some row) →
        row.owes = false ∧ tick < row.incarnation.timers.wake := by
  unfold Tcp.single_row_idle_wake at read
  simp only [lift, Std.bind_ok] at read
  split at read
  · rename_i zero
    obtain ⟨n, counted, read⟩ := Library.bind_ok_inv read
    split at read
    · rename_i small
      obtain ⟨_, _, read⟩ := Library.bind_ok_inv read
      split at read
      · obtain ⟨o, first, read⟩ := Library.bind_ok_inv read
        cases o with
        | none => exact (nz (Library.ok_inj read).symm).elim
        | some old =>
          dsimp only at read
          split at read
          · exact (nz (Library.ok_inj read).symm).elim
          · rename_i quiet
            obtain ⟨owed, deferred⟩ := owed_or_mask_zero _ _ zero
            refine ⟨n, counted, owed, deferred, ?_⟩
            intro i row hi present
            have firstIndex : i = 0#usize := by scalar_tac
            subst i
            cases Option.some.inj (Library.ok_inj (first.symm.trans present))
            rw [← Library.ok_inj read] at early
            exact ⟨by simpa using quiet, early⟩
      · exact (nz (Library.ok_inj read).symm).elim
    · exact (nz (Library.ok_inj read).symm).elim
  · exact (nz (Library.ok_inj read).symm).elim

theorem quiet {host : Tcp TM B G C O} {tick clock reports}
    (kept : ReportRows mem host.rows t') (live : TcpQuietReason mem host tick)
    (below : clock ≤ tick)
    (deferred : TcpLayerStepClock.clockAt tick ≤ host.clock → clock = host.clock) :
    TcpQuietReason mem { host with rows := t', clock, reports_owed := reports } tick := by
  rcases live with ⟨_, read, nz, early, _⟩ | ⟨size, owed, mask⟩ |
      ⟨n, size, owed, mask, all⟩ | ⟨mask, stamp, late, block, n, size, all⟩
  · obtain ⟨n, size, owed, mask, all⟩ := single read nz early
    refine .inr (.inr (.inl ⟨n, kept.count.trans size, owed, mask, ?_⟩))
    intro i row hi seen
    obtain ⟨old, _, read, rfl⟩ := kept.seen i row seen
    obtain ⟨silent, future⟩ := all i old hi read
    exact ⟨silent, future, lt_of_le_of_lt below future⟩
  · exact .inr (.inl ⟨kept.count.trans size, owed, mask⟩)
  · refine .inr (.inr (.inl ⟨n, kept.count.trans size, owed, mask, ?_⟩))
    intro i row hi seen
    obtain ⟨old, _, read, rfl⟩ := kept.seen i row seen
    obtain ⟨silent, future, _⟩ := all i old hi read
    exact ⟨silent, future, lt_of_le_of_lt below future⟩
  · rw [deferred late]
    refine .inr (.inr (.inr ⟨mask, stamp, late, block, n, kept.count.trans size, ?_⟩))
    intro i row hi seen
    obtain ⟨old, _, read, rfl⟩ := kept.seen i row seen
    exact all i old hi read

#print axioms of_loop
#print axioms quiet

end ReportRows

end StackGlue.Poll
