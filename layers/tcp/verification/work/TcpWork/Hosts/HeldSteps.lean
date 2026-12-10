import TcpWork.Hosts.RowsHeld
import TcpWork.Hosts.ArriveRowWork
import FictionetLayerTcpCounted.Tcp_tick_row_for_take
import FictionetLayerTcpCounted.ring_Ring_copy_into_free
import FictionetLayerTcpCounted.Syns

/-! # The host steps of an arrival keep `RowsHeld`

The clock step and the flow table change no row; the tick for a take, a
declined header-predicted take and a SYN cookie's listener opening write back
a row that still satisfies `P` (`ArriveRowWork`'s facts). The lemmas take
their run first, so a backward search reads the state off it. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {P : conn.Conn Bf Rn → Prop} {n : Std.Usize} {F K : Nat}

/-- `RowsHeld.of_row_mut`, its read first. -/
theorem held_row
    (laws : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    {t : Rw} {i : Std.Usize} {row : conn.Conn Bf Rn} {back : Option (conn.Conn Bf Rn) → Rw}
    (hr : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut t i =
      ok (some row, back)) (h : RowsHeld mem P n t) : P row :=
  h.of_row_mut laws hr

/-- `RowsHeld.write`, its read first. -/
theorem held_write
    (laws : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    {t : Rw} {i : Std.Usize} {row row' : conn.Conn Bf Rn} {back : Option (conn.Conn Bf Rn) → Rw}
    (hr : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut t i =
      ok (some row, back)) (h : RowsHeld mem P n t) (hp : P row') :
    RowsHeld mem P n (back (some row')) :=
  h.write laws hr hp

/-- `RowsHeld.vacant`, its read first. -/
theorem held_vacant
    (laws : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    {t : Rw} {i : Std.Usize} {back : Option (conn.Conn Bf Rn) → Rw}
    (hr : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut t i = ok (none, back))
    (h : RowsHeld mem P n t) : RowsHeld mem P n (back none) :=
  h.vacant laws hr

/-- `parts`, with `P` of the old row first. -/
theorem ArriveRowWork.parts' (rw : ArriveRowWork mem P F K) {row row' : conn.Conn Bf Rn}
    (hp : P row) (h1 : row'.recv_buffer = row.recv_buffer)
    (h2 : row'.send_buffer = row.send_buffer) (h3 : row'.early = row.early)
    (h4 : row'.sacked = row.sacked) (h5 : row'.flight = row.flight) : P row' :=
  rw.parts row row' h1 h2 h3 h4 h5 hp

/-- The flight of each row of a held table. -/
theorem held_flight
    (laws : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (rw : ArriveRowWork mem P F K) {t : Rw} (h : RowsHeld mem P n t) :
    ∀ i row back, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut t i =
      ok (some row, back) → row.flight.len.val ≤ F :=
  fun _ _ _ hr => rw.flight_le _ (h.of_row_mut laws hr)

/-- The search the host steps' own facts close their premises with. -/
macro "held_base" laws:term:max rw:term:max : tactic => `(tactic|
  solve_by_elim (config := { maxDepth := 14 }) only [held_row $laws, held_write $laws,
    held_vacant $laws,
    RowsHeld.count, ArriveRowWork.parts' $rw, $(rw).tick_keeps, $(rw).end_keeps,
    $(rw).accept_keeps, $(rw).seat_keeps, rfl, *])

theorem Tcp.step_clock_held {self : Tcp M Bf Rn Rw Ow} {now : Std.U64} {r : Std.U64}
    {s1 : Tcp M Bf Rn Rw Ow} {c : Nat} (h : (Tcp.step_clock mem self now).run = ok ((r, s1), c))
    (hh : RowsHeld mem P n self.rows) : RowsHeld mem P n s1.rows := by
  unfold Tcp.step_clock at h
  run_walk h
  all_goals (obtain ⟨hy, -⟩ := Counted.run_pure_ok h; cases hy; exact hh)

theorem Tcp.tick_row_for_take_held
    (laws : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (rw : ArriveRowWork mem P F K) {self : Tcp M Bf Rn Rw Ow} {«at» : Std.Usize}
    {now : Std.U64} {b : Bool} {s1 : Tcp M Bf Rn Rw Ow} {c : Nat}
    (h : (Tcp.tick_row_for_take mem self «at» now).run = ok ((b, s1), c))
    (hh : RowsHeld mem P n self.rows) : RowsHeld mem P n s1.rows := by
  unfold Tcp.tick_row_for_take at h
  run_walk h
  all_goals (obtain ⟨hy, -⟩ := Counted.run_pure_ok h; cases hy; dsimp only)
  all_goals held_base laws rw

theorem cookie.Tcp.open_cookie_listener_held
    (laws : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (rw : ArriveRowWork mem P F K) {self : Tcp M Bf Rn Rw Ow} {«at» : Std.Usize}
    {network : fictionet_proto_tcp.segment.Network}
    {decoded : fictionet_proto_tcp.segment.Decoded} {seg : arrive.Seg} {syns : Syns}
    {now : Std.U64} {mtu : Std.U32} {s1 : Tcp M Bf Rn Rw Ow} {c : Nat}
    (h : (cookie.Tcp.open_cookie_listener mem self «at» network decoded seg syns now
      mtu).run = ok (s1, c))
    (hh : RowsHeld mem P n self.rows) : RowsHeld mem P n s1.rows := by
  unfold cookie.Tcp.open_cookie_listener at h
  run_walk h
  all_goals (obtain ⟨hy, -⟩ := Counted.run_pure_ok h; cases hy; dsimp only)
  all_goals held_base laws rw

/-- A declined header-predicted take writes back the row it read, its tables
unchanged. -/
theorem Tcp.take_fast_held
    (laws : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (rw : ArriveRowWork mem P F K) {self : Tcp M Bf Rn Rw Ow} {«at» : Std.Usize}
    {bytes : Slice Std.U8} {seq_wire ack_wire w3 w4 : Std.U32}
    {data_offset header_len : Std.Usize}
    {flags : Std.U8} {window : Std.U16} {now : Std.U64} {s1 : Tcp M Bf Rn Rw Ow} {c : Nat}
    (h : (Tcp.take_fast mem self «at» bytes seq_wire ack_wire w3 w4 data_offset header_len flags
      window now).run = ok ((none, s1), c))
    (hh : RowsHeld mem P n self.rows) : RowsHeld mem P n s1.rows := by
  unfold Tcp.take_fast at h
  run_walk h
  all_goals (obtain ⟨hy, -⟩ := Counted.run_pure_ok h; cases hy; dsimp only)
  all_goals held_base laws rw

/-- The search the host bounds close their premises with. -/
macro "held_search" laws:term:max rw:term:max : tactic => `(tactic|
  solve_by_elim (config := { maxDepth := 16 }) only [held_row $laws, held_write $laws,
    held_vacant $laws, RowsHeld.count, ArriveRowWork.parts' $rw, $(rw).tick_keeps,
    $(rw).end_keeps, $(rw).accept_keeps, $(rw).seat_keeps, Tcp.step_clock_held,
    Tcp.tick_row_for_take_held $laws $rw, cookie.Tcp.open_cookie_listener_held $laws $rw,
    Tcp.take_fast_held $laws $rw, held_flight $laws $rw, rfl, *])

end fictionet_layer_tcp.Counted
