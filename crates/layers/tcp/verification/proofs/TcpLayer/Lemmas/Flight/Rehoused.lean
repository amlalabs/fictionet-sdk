import TcpLayer.Lemmas.Flight.Grown

/-! # The rows after `Tcp::grow_sent`, whatever the host

Each place holds the row it held, maybe with its sent packets in other memory (`Rehoused`). Unlike
`Moved`, this says nothing of the packets, and so asks nothing of the host. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpEffect TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerFlight

/-- `row` is `old` with other memory for its sent packets. -/
def Rehoused {B E : Type} (old row : conn.Conn B E) : Prop :=
  ∃ arena capacity head, row = { old with flight := { old.flight with arena, capacity, head } }

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}

theorem MovedTo.rehoused {row : conn.Conn Bf Rn} {flight : flight.Flight Rn}
    (moved : MovedTo mem row.flight flight) : Rehoused row { row with flight } := by
  obtain ⟨_, run⟩ := moved
  cases (flight_move_to_effect _ _ _ _ _).mp run with
  | no_more | no_arena => exact ⟨_, _, _, rfl⟩
  | moved => exact ⟨_, _, _, rfl⟩

/-- What `Tcp::grow_sent` leaves at each place. -/
theorem grow_sent_reads (laws : TcpStorageLaws mem) {s after : Tcp M Bf Rn Rw Ow} {chosen : Prepared}
    (run : Tcp.grow_sent mem s chosen = ok after) (i : Usize) :
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row after.rows i =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows i ∨
      ∃ old row, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows i = ok (some old) ∧
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row after.rows i = ok (some row) ∧
        Rehoused old row :=
  ((grow_sent_grown laws run).row i).imp_right fun ⟨old, _, moved, before, now⟩ =>
    ⟨old, _, before, now, moved.rehoused⟩

end TcpLayerFlight
