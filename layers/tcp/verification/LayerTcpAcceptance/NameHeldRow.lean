import LayerTcpAcceptance.CallAnswers
import TcpLayer.Top.Calls.Relation
import TcpLayer.Top.Join.Unheld

/-! # The row of a name the application holds

A name the application holds (`NameHeld`) is held by its row: the row has the name's generation and is not
released. The name of such a row is held, unless the row is CLOSED and its record was given up, as after an
ABORT. -/

open Aeneas Aeneas.Std fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin TcpTop

set_option autoImplicit false

namespace TcpLayerAcceptance

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
  {deviceMtu : U32} {s : Tcp M Bf Rn Rw Ow} {l : List TcpSettleEv} {h : List LayerEvSettle} {nm : Nat}

theorem row_of_nameHeld (rel : TcpRel mem laws config key cookieKey deviceMtu s l h) (held : NameHeld l nm) :
    ∃ i row, SlotSome mem s i row ∧ slotRecordId i row = nm ∧ row.generation ≠ 0#u64 ∧
      row.orphaned = false := by
  obtain ⟨given, kept, unsettled, last⟩ := held
  obtain ⟨-, _, base, named, -⟩ := rel
  rcases named.names nm with gone | gone | ⟨i, row, slot, rfl, owned⟩
  · rcases gone given with gone | ⟨later, given', row, above⟩
    · exact (kept gone).elim
    · exact (Nat.not_lt.mpr (last later given' row) above).elim
  · exact (unsettled gone).elim
  · obtain ⟨_, _, rows, -⟩ := base.witness
    have positive := (rows.rows.gen_mono i row.generation (mem_names_of_nameGiven given)).1
    exact ⟨i, row, slot, rfl, fun zero => by rw [zero] at positive; exact absurd positive (by decide), owned⟩

theorem nameHeld_of_row (rel : TcpRel mem laws config key cookieKey deviceMtu s l h) (free : Unheld mem s l)
    {i : Usize} {row : conn.Conn Bf Rn} (slot : SlotSome mem s i row) (numbered : row.generation ≠ 0#u64)
    (owned : row.orphaned = false) :
    NameHeld l (slotRecordId i row) ∨ (row.incarnation.state = .Closed ∧
      RecordGivenUp (subLog (slotRecordId i row) (toHostLog (project l)))) := by
  obtain ⟨-, _, base, named, -⟩ := rel
  have ours := named.rows i row slot
  by_cases gone : RecordGivenUp (subLog (slotRecordId i row) (toHostLog (project l)))
  · exact .inr ⟨(ours.kept numbered owned gone).1, gone⟩
  · refine .inl ⟨named.numbered i row slot numbered, gone, free i row slot, fun later given place => ?_⟩
    exact ours.latest numbered later given (place.trans (slotRecordId_row i row))

end TcpLayerAcceptance
