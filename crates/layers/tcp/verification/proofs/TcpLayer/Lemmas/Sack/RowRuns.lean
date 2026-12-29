import RfcFormTcpRowRuns
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Sack.TablePlaces

/-! # The places of a row's run table, as the text reads them (`rowRuns`)

A table that keeps the places of its rows (`tablePlaces`) has the same `rowRuns`. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpEffect (runsPlaces_length)
open TcpLayerTopInv
open TcpProtoSpec.HostCalls (RowRuns rowRuns)

set_option autoImplicit false

namespace TcpLayerSackInv

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} (laws : TcpStorageLaws mem) {t t' : Rw} {i : Usize}
  {row : conn.Conn Bf Rn}
include laws

private theorem rowRuns_iff (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row t i = ok (some row))
    (places : Nat) : RowRuns mem t i.val places ↔ ((runsLaw laws).view row.sacked.rows).length = places := by
  refine ⟨fun ⟨at_, conn, runs, same, found, shown, many⟩ => ?_, fun many =>
    ⟨i, row, _, rfl, read, (runsLaw laws).as_ref _, many⟩⟩
  obtain rfl := UScalar.eq_of_val_eq same
  cases Library.ok_inj (read.symm.trans found)
  cases Library.ok_inj (((runsLaw laws).as_ref _).symm.trans shown)
  exact many

/-- `rowRuns` is the length of the row's run table. -/
theorem rowRuns_of_read (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row t i = ok (some row)) :
    rowRuns mem t i.val = ((runsLaw laws).view row.sacked.rows).length := by
  have known : ∃ places, RowRuns mem t i.val places := ⟨_, (rowRuns_iff laws read _).mpr rfl⟩
  rw [rowRuns, dite_eq_left known]
  exact ((rowRuns_iff laws read _).mp (Classical.choose_spec known)).symm

/-- A step that keeps the places of the rows keeps `rowRuns`. -/
theorem rowRuns_of_places (same : tablePlaces mem t' = tablePlaces mem t) : rowRuns mem t' = rowRuns mem t := by
  have step {a b : Rw} (same : tablePlaces mem a = tablePlaces mem b) {n places : Nat} (held : RowRuns mem a n places) :
      RowRuns mem b n places := by
    obtain ⟨i, row, _, rfl, read, -⟩ := id held
    obtain ⟨other, _, before, -⟩ := laws.rows.1 b i
    have at_ := congrFun same i
    rw [tablePlaces_of_read read, tablePlaces_of_read before] at at_
    cases other with
    | none => cases Library.ok_inj at_
    | some old =>
      refine (rowRuns_iff laws before places).mpr ?_
      rw [← (rowRuns_iff laws read places).mp held]
      exact (runsPlaces_length (runsLaw laws) (Option.some.inj (Library.ok_inj at_))).symm
  funext n
  have iff_ : RowRuns mem t' n = RowRuns mem t n := funext fun _ => propext ⟨step same, step same.symm⟩
  rw [rowRuns, rowRuns, iff_]

end TcpLayerSackInv
