import TcpLayer.Effect.Assemble.RunsAdd
import TcpLayer.Effect.Assemble.RunsAddAt
import TcpLayer.Effect.Assemble.AddAt
import TcpLayer.Effect.Assemble.Insert
import TcpLayer.Effect.Assemble.MergeFrom
import TcpLayer.Effect.Assemble.PruneBelow
import TcpLayer.Effect.Assemble.Remove
import TcpLayer.Effect.Assemble.RunsPruneBelow
import TcpLayer.Effect.SliceUpdate
import Pool

/-! # A table of runs keeps its places

`Runs::add` and `Runs::prune_below` write the slice of the table in place, so the table has as many places after them
as before (`runs_add_places`, `runs_prune_below_places`). -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerQueue (update_len)

set_option autoImplicit false

namespace TcpEffect

section slice

variable {rows rows' : Slice assemble.Run} {len i count : Usize} {start stop ack : U64}

private theorem index_mut_length {run : assemble.Run} {back : assemble.Run → Slice assemble.Run}
    (read : Slice.index_mut_usize rows i = ok (run, back)) (next : assemble.Run) :
    (back next).length = rows.length := by
  unfold Slice.index_mut_usize at read
  obtain ⟨_, -, read⟩ := Library.bind_ok_inv read
  obtain ⟨-, rfl⟩ := Library.ok_pair_inj read
  simp [Slice.length]

private theorem remove_length {left : Usize} (run : assemble.remove rows len i count = ok (left, rows')) :
    rows'.length = rows.length := by
  have shifted {state out} (loop : Loop.LoopWhile (RemoveShiftStep len count) (RemoveShiftDone len count) state out) :
      out.length = state.1.length := by
    induction loop with
    | done last => cases last; rfl
    | step one _ ih => cases one with | mk _ _ _ write _ => exact ih.trans (update_len write)
  cases (remove_effect _ _ _ _ _).mp run with
  | zero => rfl
  | shifted _ shift _ => exact shifted shift

private theorem insert_length {out : Option Usize × Usize} (run : assemble.insert rows len i start stop = ok (out, rows')) :
    rows'.length = rows.length := by
  have shifted {state out} (loop : Loop.LoopWhile (InsertShiftStep i) (InsertShiftDone i) state out) :
      out.length = state.1.length := by
    induction loop with
    | done last => cases last; rfl
    | step one _ ih => cases one with | mk _ _ _ write => exact ih.trans (update_len write)
  cases (insert_effect _ _ _ _ _ _).mp run with
  | full => rfl
  | placed _ shift write _ => exact (update_len write).trans (shifted shift)

private theorem merge_from_length {out : U64 × Usize} (run : assemble.merge_from rows len i stop = ok (out, rows')) :
    rows'.length = rows.length := by
  cases (merge_from_effect _ _ _ _ _).mp run with
  | mk _ _ _ _ removed => exact remove_length removed

private theorem add_at_length {out : Option Usize × Usize} (run : assemble.add_at rows len start stop = ok (out, rows')) :
    rows'.length = rows.length := by
  cases (add_at_effect _ _ _ _ _).mp run with
  | empty => rfl
  | append _ _ _ inserted => exact insert_length inserted
  | before _ _ _ _ _ inserted => exact insert_length inserted
  | extendLeft _ _ _ _ _ _ left merged right =>
    exact (index_mut_length right _).trans ((merge_from_length merged).trans (index_mut_length left _))
  | merge _ _ _ _ _ _ merged right => exact (index_mut_length right _).trans (merge_from_length merged)

private theorem prune_below_length {out : Usize × U64} (run : assemble.prune_below rows len ack = ok (out, rows')) :
    rows'.length = rows.length := by
  cases (prune_below_effect _ _ _ _).mp run with
  | mk _ removed => exact remove_length removed

end slice

variable {E : Type} {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- The store `next` is `store` with as many runs written over its own. -/
def RunsWritten (eM : core.convert.AsMut E (Slice assemble.Run)) (store next : E) : Prop :=
  ∃ runs back runs', eM.as_mut store = ok (runs, back) ∧ runs'.length = runs.length ∧ next = back runs'

/-- The places of a store of runs, whatever is written in them. -/
def runsPlaces (eM : core.convert.AsMut E (Slice assemble.Run)) (store : E) : Quot (RunsWritten eM) := Quot.mk _ store

/-- Two stores with the same places have as many. -/
theorem runsPlaces_length (lw : PoolProofs.Lawful eR eM) {store next : E} (same : runsPlaces eM next = runsPlaces eM store) :
    (lw.view next).length = (lw.view store).length := by
  refine congrArg (Quot.lift (fun store => (lw.view store).length) fun store _ written => ?_) same
  obtain ⟨runs, back, runs', taken, as_many, rfl⟩ := written
  obtain ⟨_, read, wrote⟩ := lw.as_mut store
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (read.symm.trans taken)
  rw [wrote runs' as_many, as_many]

theorem runs_add_places {table next : assemble.Runs E} {start stop : U64} {added : Bool}
    (run : assemble.Runs.add eR eM table start stop = ok (added, next)) :
    runsPlaces eM next.rows = runsPlaces eM table.rows := by
  obtain ⟨addAt⟩ := (runs_add_effect _ _ _ _ _ _).mp run
  cases (runs_add_at_effect _ _ _ _ _ _).mp addAt with
  | dropped taken added => exact (Quot.sound ⟨_, _, _, taken, add_at_length added, rfl⟩).symm
  | kept taken added => exact (Quot.sound ⟨_, _, _, taken, add_at_length added, rfl⟩).symm

theorem runs_prune_below_places {table next : assemble.Runs E} {ack : U64}
    (run : assemble.Runs.prune_below eR eM table ack = ok next) :
    runsPlaces eM next.rows = runsPlaces eM table.rows := by
  cases (runs_prune_below_effect _ _ _ _ _).mp run with
  | raised taken pruned => exact (Quot.sound ⟨_, _, _, taken, prune_below_length pruned, rfl⟩).symm
  | kept taken pruned => exact (Quot.sound ⟨_, _, _, taken, prune_below_length pruned, rfl⟩).symm

end TcpEffect
