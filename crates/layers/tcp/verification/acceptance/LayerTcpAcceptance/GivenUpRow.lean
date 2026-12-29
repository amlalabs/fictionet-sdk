import LayerTcpAcceptance.NameHeldRow
import RfcFormTcpAborted

/-! # The row of a name whose record was given up

A row that is not released, whose name has a record that the log gives up (`RecordGivenUp`), is CLOSED and
says nothing: no octet, no FIN and no end is left in it, so a RECEIVE is answered as in CLOSED with no
connection, "connection does not exist" (RFC 9293 3.10.5, 3.10.3). Of the entries that give a record up only an
ABORT is left for such a row: a RELEASE would have released it, and this host logs no reclaim. The ABORT is
in the last connection log of the name (`Uniq.abort_in_last`), and against such a log the row keeps nothing
(`ClosedRowOk.dropped`). That a taken ABORT leaves such an entry is not said here. -/

open Aeneas Aeneas.Std fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin TcpTop

set_option autoImplicit false

namespace TcpLayerAcceptance

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
  {deviceMtu : U32} {s : Tcp M Bf Rn Rw Ow} {l : List TcpSettleEv} {h : List LayerEvSettle}

theorem row_of_given_up (rel : TcpRel mem laws config key cookieKey deviceMtu s l h) {i : Usize}
    {row : conn.Conn Bf Rn} (slot : SlotSome mem s i row) (numbered : row.generation ≠ 0#u64)
    (owned : row.orphaned = false)
    (gone : RecordGivenUp (subLog (slotRecordId i row) (toHostLog (project l)))) :
    row.incarnation.state = .Closed ∧ row.recv_buffer.len = 0#usize ∧ row.incarnation.recv.fin = false ∧
      row.incarnation.ended = none := by
  obtain ⟨-, _, base, named, -⟩ := rel
  have ours := named.rows i row slot
  obtain ⟨closed, -⟩ := ours.kept numbered owned gone
  refine ⟨closed, ?_⟩
  obtain ⟨cs, reads, rows, -⟩ := base.witness
  have inNames := mem_names_of_nameGiven (named.numbered i row slot numbered)
  have record := reads.1 _ inNames
  obtain ⟨c, last⟩ : ∃ c, (cs (slotRecordId i row)).getLast? = some c := by
    obtain ⟨⟨c, rest, is, -⟩, -⟩ := record
    exact ⟨_, List.getLast?_eq_some_getLast (by rw [is]; exact List.cons_ne_nil _ _)⟩
  have against := (rows.2.ends i row slot).against closed numbered c last
  refine against.closed.dropped ?_ owned
  obtain ⟨before, x, after, split, ⟨e, is, discards⟩, -⟩ := gone
  have inside : x ∈ subLog (slotRecordId i row) (toHostLog (project l)) := by rw [split]; simp
  suffices abort : ∃ t, e = .user t .abort by
    obtain ⟨t, rfl⟩ := abort
    have inLast := Uniq.abort_in_last record (base.opened.first _) (Uniq.passiveFirst_of_hostRules reads.2 _)
      inside is last against.begun
    unfold heldAfterEnd
    rw [List.any_eq_true.mpr ⟨_, inLast, rfl⟩, Bool.not_true, Bool.and_false]
  cases e with
  | user t call =>
    cases call with
    | abort => exact ⟨t, rfl⟩
    | release => exact nomatch owned.symm.trans (ours.released.2 ⟨x, inside, t, is⟩)
    | _ => cases discards
  | reclaimed t => exact nomatch base.only_logged _ _ _ (Uniq.mem_subLog inside) is
  | _ => cases discards

end TcpLayerAcceptance
