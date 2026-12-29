import TcpLayer.Effect.Assemble.Places
import TcpLayer.Inv.TopInv.OfFrame

/-! # The places of each row's scoreboard

`tablePlaces mem t`: what each place of the row table `t` has as the store of its scoreboard, whatever runs are written
in it. No call changes it (`Lemmas/NoHangs/Fixed`). -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpEffect (RunsWritten runsPlaces)
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerSackInv

variable {M Bf Rn Rw Ow : Type}

/-- The places of the scoreboard of each row of the table `t`. -/
def tablePlaces (mem : memory.Memory M Bf Rn Rw Ow) (t : Rw) (i : Usize) :
    Result (Option (Quot (RunsWritten mem.coreconvertAsMutSelf_RunsSliceRunInst))) := do
  let read ← mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row t i
  ok (read.map (runsPlaces _ ·.sacked.rows))

variable {mem : memory.Memory M Bf Rn Rw Ow} {t t' : Rw} {i : Usize}

theorem tablePlaces_of_read {o : Option (conn.Conn Bf Rn)}
    (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row t i = ok o) :
    tablePlaces mem t i = ok (o.map (runsPlaces _ ·.sacked.rows)) := by
  rw [tablePlaces, read, bind_ok]

/-- A row written back where `row_mut` read one, with the places of its scoreboard. -/
theorem tablePlaces_some (laws : TcpStorageLaws mem) {row row' : conn.Conn Bf Rn} {back : Option (conn.Conn Bf Rn) → Rw}
    (slot : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut t i = ok (some row, back))
    (same : runsPlaces mem.coreconvertAsMutSelf_RunsSliceRunInst row'.sacked.rows = runsPlaces _ row.sacked.rows) :
    tablePlaces mem (back (some row')) = tablePlaces mem t := by
  obtain ⟨_, _, before, again⟩ := laws.rows.1 t i
  obtain ⟨rfl, -⟩ := Library.ok_pair_inj (again.symm.trans slot)
  funext u
  obtain ⟨_, _, read, -⟩ := laws.rows.1 t u
  have written := (laws.rows.2.1 t i row back slot row').2 u
  by_cases at_ : u = i
  · subst at_
    rw [ite_eq_left rfl] at written
    rw [tablePlaces_of_read written, tablePlaces_of_read before]
    exact congrArg (ok ∘ some) same
  · rw [ite_eq_right at_] at written
    rw [tablePlaces_of_read (written.trans read), tablePlaces_of_read read]

end TcpLayerSackInv
