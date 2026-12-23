import LayerTcpAcceptance.CallAnswers
import LayerTcpAcceptance.StackCalls
import TcpLayer.Top.Calls.PlaceReads
import TcpLayer.Top.Calls.Relation
import TcpLayer.Top.Join.Unheld

/-! # The row of a name the application holds

A name the application holds (`NameHeld`) is held by its row: the row has the name's generation and is not
released. The name of such a row is held, unless the row is CLOSED and its record was given up, as after an
ABORT; the row of a name the application aborted is CLOSED, not released, and has nothing unread
(`row_of_aborted`), so its place says nothing (`place_aborted`). -/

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

theorem row_of_aborted (rel : TcpRel mem laws config key cookieKey deviceMtu s l h) {i : Usize}
    {row : conn.Conn Bf Rn} (slot : SlotSome mem s i row) (numbered : row.generation ≠ 0#u64)
    (aborted : Aborted l (slotRecordId i row)) :
    row.orphaned = false ∧ row.incarnation.state = .Closed ∧ row.recv_buffer.len = 0#usize := by
  obtain ⟨-, _, -, named, -⟩ := rel
  have ours := named.rows i row slot
  have owned : row.orphaned = false := by
    by_contra gone
    have released := (ours.released.1 (Bool.eq_true_of_not_eq_false gone)).releasedIn
    exact nomatch aborted.2.symm.trans released
  exact ⟨owned, ours.kept numbered owned aborted.1⟩

/-- The place of a name the application aborted says nothing (RFC 9293 3.10.5). -/
theorem place_aborted (rel : TcpRel mem laws config key cookieKey deviceMtu s l h) {i : Usize}
    {row : conn.Conn Bf Rn} (slot : SlotSome mem s i row) (numbered : row.generation ≠ 0#u64)
    (aborted : Aborted l (slotRecordId i row)) : SaysNothing mem s i := by
  obtain ⟨-, closed, empty⟩ := row_of_aborted rel slot numbered aborted
  obtain ⟨-, _, base, -⟩ := rel
  obtain ⟨_, _, rows, -⟩ := base.witness
  exact place_closed rows slot closed empty

end TcpLayerAcceptance
