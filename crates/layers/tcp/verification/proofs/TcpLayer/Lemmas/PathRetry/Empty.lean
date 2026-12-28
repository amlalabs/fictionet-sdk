import TcpLayer.Inv.PathRetry.RowRetry

/-! # The path retry of an empty table with nothing outstanding

A row whose flight table holds no group and no armed retry, with SND.UNA at
SND.MAX and no FIN sent, meets `RowPathRetry` against any log: every clause
reads a group, an outstanding position, a sent FIN or an armed retry. This is
the row the SYN is seated on before it is sent (`Flight` empty before the
SYN, `EmptyFlightBeforeSyn`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec
open TcpLayerTopInv
open TcpLayerTopHandshakeIcmpSpecs (FlightAtWireCut)

set_option autoImplicit false

namespace TcpLayerPathRetry

variable {B E Message : Type}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- An empty, idle table with nothing outstanding and no FIN sent. -/
theorem RowPathRetry.of_empty {law : PoolProofs.Lawful eR eM} {row : conn.Conn B E}
    {agreed : Agreed} {tr : List (Entry Message)}
    (empty : row.flight.len.val = 0) (idle : row.flight.retry_end = 0#u64)
    (whole : row.flight.pending_packet_end = 0#u64)
    (closed : row.send.una = row.send.max)
    (unsentFin : ∀ at_ : U64, row.incarnation.send.fin ≠ .Sent at_) :
    RowPathRetry law row agreed tr :=
  RowPathRetry.of_idle
    ⟨fun pos low high => by rw [closed] at low; omega,
      fun i _ indexed => by omega,
      fun at_ sent => (unsentFin at_ sent).elim⟩
    idle whole (.of_empty empty)

/-- The seat of a SYN on a row whose SYN is not sent: the table is kept and
empty and idle (`EmptyFlightBeforeSyn`), and the seated row has SND.UNA at
SND.MAX and no FIN sent. -/
theorem RowPathRetry.seat {law : PoolProofs.Lawful eR eM} {before after : conn.Conn B E}
    {agreed : Agreed} {tr tr' : List (Entry Message)}
    (retry : RowPathRetry law before agreed tr)
    (tracked : after.flight = before.flight)
    (empty : before.flight.len.val = 0) (idle : before.flight.retry_end.val = 0)
    (closed : after.send.una = after.send.max)
    (unsentFin : ∀ at_ : U64, after.incarnation.send.fin ≠ .Sent at_) :
    RowPathRetry law after agreed tr' := by
  have stopped : before.flight.retry_end = 0#u64 := by
    apply UScalar.eq_of_val_eq
    simpa using idle
  have whole : before.flight.pending_packet_end = 0#u64 := by
    by_contra marked
    exact (retry.marked marked) stopped
  exact RowPathRetry.of_empty (by rw [tracked]; exact empty) (by rw [tracked]; exact stopped)
    (by rw [tracked]; exact whole) closed unsentFin

end TcpLayerPathRetry
