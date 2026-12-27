import TcpLayer.Top.Calls.NewHost

/-! # What the rows of a new host lie on

`Tcp::new` clears each row in place: the host's table has as many places as the one given, and each
row keeps the buffers, the run tables and the table of sent packets' boundaries it came with. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type}

theorem new_rows_on {mem : memory.Memory M Bf Rn Rw Ow} (laws : TcpLayerTopInv.TcpStorageLaws mem)
    {config : memory.Config} {arenas : memory.Arenas M Bf Rn Rw Ow} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} (made : Tcp.new mem config arenas key = ok (some s)) :
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count arenas.rows ∧
      ∀ i row, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows i = ok (some row) →
        ∃ was, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row arenas.rows i = ok (some was) ∧
          row.recv_buffer.storage = was.recv_buffer.storage ∧ row.send_buffer.storage = was.send_buffer.storage ∧
          row.early.rows = was.early.rows ∧ row.sacked.rows = was.sacked.rows ∧
          row.flight.arena = was.flight.arena := by
  obtain ⟨-, -, ⟨n, counted, -⟩, -, -, ⟨table, reset, rfl⟩⟩ :=
    (TcpEffect.Tcp.new_some _ _ _ _ _).mp made
  obtain ⟨after, cleared⟩ := TcpLayerTopStart.reset_rows_spec laws.rows counted reset
  refine ⟨after.trans counted.symm, fun i row present => ?_⟩
  by_cases inside : i.val < n.val
  swap
  · cases Library.ok_inj (present.symm.trans (laws.rows.2.2.1 table n i after (by omega)))
  obtain ⟨was, read, clear⟩ := cleared i inside row present
  obtain ⟨-, -, -, -, -, -, -, -, -, rx, -, -, tx, -, -, early, -, sacked, -, flight, -⟩ :=
    TcpLayerTopStart.reset_closed_in_place_spec _ _ _ _ _ _ clear
  exact ⟨was, read, rx, tx, early, sacked, by rw [flight]⟩

end TcpTop
