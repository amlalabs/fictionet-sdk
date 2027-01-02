import StorageLaws
import TcpLayer.Effect.Tcp.Settle
import TcpLayer.Lemmas.Settle.SettleKeeps
import TcpLayer.Lemmas.Start.ResetClosedInPlaceSpec

/-! # `Tcp::settle` at a CLOSED row that has nothing left to tell or send -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerTopInv (TcpStorageLaws)

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {s : Tcp M Bf Rn Rw Ow} {slot : Usize}
  {row : conn.Conn Bf Rn}

/-- `clean` is CLOSED and has the memory of `row`, with no octet in it. -/
structure ClearedRow (row clean : conn.Conn Bf Rn) : Prop where
  state : clean.incarnation.state = .Closed
  unread : clean.recv_buffer.len = 0#usize
  unsent : clean.send_buffer.len = 0#usize
  receive : clean.recv_buffer.storage = row.recv_buffer.storage
  send : clean.send_buffer.storage = row.send_buffer.storage
  runs : clean.early.rows = row.early.rows

/-- The row is cleared, and nothing else of the host changes. -/
theorem settle_closed_row (laws : TcpStorageLaws mem) {back : Option (conn.Conn Bf Rn) → Rw}
    (place : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows slot = ok (some row, back))
    (closed : row.incarnation.state = .Closed) (reports : row.reports.pending = false) (reset : row.reset = .None)
    (prepared : s.prepared = .Nothing) :
    ∃ clean, Tcp.settle mem s slot = ok (true, { s with rows := back (some clean) }) ∧ ClearedRow row clean := by
  obtain ⟨clean, run⟩ := TcpLayerSettle.reset_closed_in_place_total laws row
  obtain ⟨state, -, -, -, -, -, -, -, -, receive, -, unread, send, -, unsent, runs, -⟩ :=
    TcpLayerTopStart.reset_closed_in_place_spec _ _ _ _ _ _ run
  obtain ⟨_, _, read, place'⟩ := laws.rows.1 s.rows slot
  obtain ⟨rfl, -⟩ := Library.ok_pair_inj (place'.symm.trans place)
  refine ⟨clean, ?_, ⟨state, unread, unsent, receive, send, runs⟩⟩
  rw [TcpEffect.Tcp.settle_eq, read, bind_ok]
  simp only [closed, reports, reset, prepared, Bool.or_false, decide_eq_true_eq, not_true_eq_false, ↓reduceIte, bind_ok,
    uncurry_apply_pair, Bool.false_eq_true, place, run]

/-- The same by what the rows read after it. -/
theorem settle_closed_read (laws : TcpStorageLaws mem)
    (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows slot = ok (some row))
    (closed : row.incarnation.state = .Closed) (reports : row.reports.pending = false) (reset : row.reset = .None)
    (prepared : s.prepared = .Nothing) :
    ∃ clean after, Tcp.settle mem s slot = ok (true, { s with rows := after }) ∧ ClearedRow row clean ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count after =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows ∧
      ∀ i, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row after i =
        if i = slot then ok (some clean) else mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows i := by
  obtain ⟨_, back, again, place⟩ := laws.rows.1 s.rows slot
  obtain rfl := Library.ok_inj (again.symm.trans read)
  obtain ⟨clean, run, cleared⟩ := settle_closed_row laws place closed reports reset prepared
  exact ⟨clean, _, run, cleared, laws.rows.2.1 s.rows slot row back place clean⟩

end TcpTop
