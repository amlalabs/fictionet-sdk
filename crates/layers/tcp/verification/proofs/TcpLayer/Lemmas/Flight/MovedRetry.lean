import TcpLayer.Inv.PathRetry.RowRetry
import TcpLayer.Lemmas.Flight.MoveTo

/-! # A row whose table moved keeps its path retry

`RowPathRetry` reads the groups and the marks of the table, not where they are stored. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpLayerTopInv TcpLayerPathRetry

set_option autoImplicit false

namespace TcpLayerFlight

variable {B E Message : Type}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
  {lw : PoolProofs.Lawful eR eM}

/-- A moved table has the groups it had. -/
theorem Moved.group {before after : flight.Flight E} (moved : Moved lw before after) {i : Nat}
    (here : i < before.len.val) : flightGroupAt lw after i = flightGroupAt lw before i := by
  simp only [flightGroupAt, moved.runs i here]

theorem Moved.retry {row : conn.Conn B E} {flight : flight.Flight E}
    (moved : Moved lw row.flight flight) {agreed : Agreed} {tr : List (Entry Message)}
    (retry : RowPathRetry lw row agreed tr) : RowPathRetry lw { row with flight } agreed tr := by
  obtain ⟨len, last, fin, finLen, start, stop, pending, resent⟩ :
      flight.len = row.flight.len ∧ flight.retry_fin = row.flight.retry_fin ∧
      flight.fin_packet_len = row.flight.fin_packet_len ∧ flight.tail = row.flight.tail ∧
      flight.retry_at = row.flight.retry_at ∧ flight.retry_end = row.flight.retry_end ∧
      flight.pending_packet_end = row.flight.pending_packet_end ∧
      flight.fin_resent = row.flight.fin_resent := by
    rw [moved.marks]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have group : ∀ i, i < row.flight.len.val →
      flightGroupAt lw flight i = flightGroupAt lw row.flight i := fun _ => moved.group
  refine ⟨⟨retry.history.outstanding, fun i pos here low => ?_, fun at_ sent low stored => ?_⟩,
    ?_, fun active => ?_, ?_, ?_, ?_⟩
  · have old : i < row.flight.len.val := len ▸ here
    simpa only [group i old] using retry.history.dataLast i pos old low
  · dsimp only at stored ⊢
    rw [fin] at stored ⊢
    exact retry.history.finLast at_ sent low stored
  · simpa only [pending, stop] using retry.marked
  · dsimp only at active
    rw [stop] at active
    obtain ⟨j, limit, armed⟩ := retry.armed active
    refine ⟨j, limit, armed.reduced, armed.unconfirmed, armed.budget, fun pos low choice => ?_,
      fun wants => armed.fin (last ▸ wants)⟩
    obtain ⟨i, here, inside⟩ := choice
    have old : i < row.flight.len.val := len ▸ here
    simp only [group i old, pending] at inside
    exact armed.data pos low ⟨i, old, inside⟩
  · exact retry.pending.of_groups le_rfl (.inl pending) fun i here =>
      ⟨i, len ▸ here, group i (len ▸ here)⟩
  · simpa using retry.once.frame (es := []) (after := { row with flight })
      (HasPacket.of_groups fun i here => ⟨i, len ▸ here, moved.runs i (len ▸ here)⟩) le_rfl resent
      (fun _ => .rfl) Inert.nil
  · simpa only [start, stop] using retry.cursor

end TcpLayerFlight
