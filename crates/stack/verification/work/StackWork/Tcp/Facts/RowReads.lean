import StackWork.Tcp.Facts.Tables

/-! # The tables of a row the table reads, within their places

Under `TcpTopInvPlus`, a row the row table reads (`row`, which is `none`
from the count on) is a row in a slot: its flight table holds at most its
arena's places, its scoreboard and its early runs at most their tables'
places (`row_tables`). With those places at most `F`, `R` and `E`, so are
the tables. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp TcpLayerTopInv TcpLayerTopRowsInvPlus

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace StackWork.Tcp

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpProtoSpec.HostCalls.TcpHostConfig} {key : Std.Array U8 32#usize}
  {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
  {s : fictionet_layer_tcp.Tcp M Bf Rn Rw Ow}

/-- A row the table reads is a row in a slot. -/
theorem slot_of_read
    (law : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    {n : Usize} (hn : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok n)
    {j : Usize} {row : conn.Conn Bf Rn}
    (hj : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j = ok (some row)) :
    SlotSome mem s j row := by
  have lt : j.val < n.val := by
    by_contra ge
    rw [law.2.2.1 s.rows n j hn (by omega)] at hj
    simp at hj
  exact ⟨n, hn, lt, hj⟩

theorem read_flight_le {l : _} {h : _} (inv : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    {n : Usize}
    (hn : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok n) {F : Nat}
    (hF : ∀ i row, SlotSome mem s i row → flightPlaces (runsLaw laws) row.flight ≤ F) :
    ∀ j row, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j =
      ok (some row) → row.flight.len.val ≤ F := by
  intro j row hj
  have slot := slot_of_read laws.rows hn hj
  obtain ⟨-, -, flight, -, -⟩ := row_tables inv slot
  have places := hF j row slot
  omega

theorem read_sacked_le {l : _} {h : _} (inv : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    {n : Usize}
    (hn : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok n) {R : Nat}
    (hR : ∀ i row, SlotSome mem s i row → ((runsLaw laws).view row.sacked.rows).length ≤ R) :
    ∀ j row, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j =
      ok (some row) → row.sacked.len.val ≤ R := by
  intro j row hj
  have slot := slot_of_read laws.rows hn hj
  obtain ⟨sacked, -, -, -, -⟩ := row_tables inv slot
  have places := hR j row slot
  omega

theorem read_early_le {l : _} {h : _} (inv : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    {n : Usize}
    (hn : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok n) {E : Nat}
    (hE : ∀ i row, SlotSome mem s i row → ((runsLaw laws).view row.early.rows).length ≤ E) :
    ∀ j row, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j =
      ok (some row) → row.early.len.val ≤ E := by
  intro j row hj
  have slot := slot_of_read laws.rows hn hj
  obtain ⟨-, early, -, -, -⟩ := row_tables inv slot
  have places := hE j row slot
  omega

end StackWork.Tcp
