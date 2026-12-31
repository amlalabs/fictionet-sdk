import TcpLayer.Top.Join.NamesKept
import TcpLayer.Top.Join.ResolutionHost.CallRows

/-! # The place of each name an OPEN gave has a row

`RowsInv.names_given` does not say so: it reads the names the rows have, and a place that settled or was
opened again has another. No call takes a row out of the host's table, so a place that gave a name keeps one. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopJoin

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {before after : Tcp M Bf Rn Rw Ow} {log es : List (CallsEv Msg)}

/-- The host has a row at the place of each name the log gives. -/
def Seated (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow) (log : List (CallsEv Msg)) : Prop :=
  ∀ nm, NameGiven log nm → ∃ i row, SlotSome mem s i row ∧ i.val = nameRow nm

/-- Every place that has a row keeps one, and the table has as many places as before. -/
structure SeatsKept (mem : memory.Memory M Bf Rn Rw Ow) (before after : Tcp M Bf Rn Rw Ow) : Prop where
  row : ∀ i old, SlotSome mem before i old → ∃ row, SlotSome mem after i row
  count : ∀ n, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count before.rows = ok n →
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count after.rows = ok n

theorem HoldersKept.seats (kept : HoldersKept mem before after) : SeatsKept mem before after :=
  ⟨fun i old slot => (kept.forth i old slot).imp fun _ found => found.1, fun _ counted => kept.count.trans counted⟩

theorem Seated.nil : Seated mem before [] := fun _ given => (not_nameGiven_nil given).elim

/-- The frame: the places keep their rows, and each name the step gives has one. -/
theorem Seated.step (seated : Seated mem before log) (kept : SeatsKept mem before after)
    (added : Seated mem after es) : Seated mem after (log ++ es) := fun nm given => by
  rcases nameGiven_append.mp given with old | new
  · obtain ⟨i, row, slot, at_⟩ := seated nm old
    obtain ⟨next, there⟩ := kept.row i row slot
    exact ⟨i, next, there, at_⟩
  · exact added nm new

/-- A host call keeps the places' rows. -/
theorem CallRows.seats {call answer} (rows : CallRows mem before after call answer) :
    SeatsKept mem before after := by
  have others {place : Usize} {row} (rest : RowsKeptBut mem place before after)
      (slot : SlotSome mem after place row) : SeatsKept mem before after := by
    refine ⟨fun i old prior => ?_, fun _ counted => rest.count.trans counted⟩
    by_cases here : i = place
    · exact ⟨row, here ▸ slot⟩
    · exact (rest.forth i old here prior).imp fun _ found => found.1
  cases rows with
  | kept rows _ _ => exact rows.holders.seats
  | opened _ _ rest slot _ _ => exact others rest slot
  | released _ _ rest _ _ slot _ _ => exact others rest slot

/-- The place of the name an OPEN is answered with has its row. -/
theorem CallRows.named {call} {who : fictionet_interface_streams.tcp.TcpName}
    (rows : CallRows mem before after call (.Named who)) (opens : opensCall call = true) :
    ∃ row, SlotSome mem after who.row row := by
  cases rows with
  | kept _ unnamed _ => exact (unnamed opens who rfl).elim
  | opened answered _ _ slot _ _ =>
    cases answered
    exact ⟨_, slot⟩
  | released _ answered _ _ _ _ _ _ => cases answered

end TcpLayerTopJoin
