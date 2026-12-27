import TcpLayer.Effect.Memory.RowFits

/-! # `memory::row_fits`, from the capacities of a row -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp

set_option autoImplicit false

namespace TcpTop

/-- A row whose buffers have exactly the configured lengths, and whose run tables have at least the
configured places, fits. -/
theorem row_fits_of_capacities {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {row : conn.Conn B E} {lay : memory.Layout} {early sacked : Usize}
    (receive : ring.Ring.capacity bR bM row.recv_buffer = ok lay.receive_bytes)
    (send : ring.Ring.capacity bR bM row.send_buffer = ok lay.send_bytes)
    (earlyRead : assemble.Runs.capacity eR eM row.early = ok early)
    (sackedRead : assemble.Runs.capacity eR eM row.sacked = ok sacked)
    (earlyPlaces : lay.early ≤ early) (sackedPlaces : lay.runs ≤ sacked) :
    memory.row_fits bR bM eR eM row lay = ok true :=
  (TcpEffect.row_fits_effect _ _ _ _ _ _ _).2
    (.read receive send earlyRead sackedRead (by simp [earlyPlaces, sackedPlaces]))

end TcpTop

#print axioms TcpTop.row_fits_of_capacities
