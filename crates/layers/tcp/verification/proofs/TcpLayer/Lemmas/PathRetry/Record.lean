import TcpLayer.Lemmas.PathRetry.Sent
import TcpLayer.Inv.PathRetry.Pending
import TcpLayer.Lemmas.Flight.Mutate

/-! # The path retry across recording new data

`Flight::record` adds a packet at or past SND.MAX: the last group grows by it,
or a new group holds it, or the table is full and drops it or groups of small
packets. No group it keeps changes its packet length, and the pending mark
stays where it was, at or below the new packet. So a send of new data no
longer than the MSS makes no position selectable. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv
open TcpLayerFlight (FlightRecordPost)

set_option autoImplicit false

namespace TcpLayerPathRetry

variable {E : Type}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

variable {law : PoolProofs.Lawful eR eM} {before after : flight.Flight E}
  {packet : flight.PacketRun} {una mss max max' : Nat}

/-- `SentKeeps` for a recorded packet at or past SND.MAX, no longer than the MSS. -/
theorem FlightRecordPost.sentKeeps (post : FlightRecordPost law before after packet)
    (pending : PendingWf law before max) (atMax : max ≤ packet.start.val)
    (ends : ∀ k, k < before.len.val → (flightGroupAt law before k).2.1 ≤ packet.start.val)
    (short : packet.packet_len.val ≤ mss)
    (marked : before.pending_packet_end ≠ 0#u64 → before.retry_end ≠ 0#u64) :
    SentKeeps law before after una mss packet.start.val packet.end.val := by
  have markLe := pending.le_max
  refine ⟨?_, by rw [post.pending_end_eq, post.retry_end_eq]; exact marked,
    by rw [post.retry_end_eq]; exact id⟩
  intro pos _ selectable
  obtain ⟨i, present, low, high, why⟩ := selectable
  rw [post.pending_end_eq] at why
  have origin := post.group_origin i present
  dsimp only at origin
  rcases origin with ⟨k, old, same⟩ | ⟨k, old, sameStart, priorEnd, groupEnd, sameLen, isLen⟩ | whole
  · rw [same] at low high why
    have stop := ends k old
    exact ⟨⟨k, old, low, high, why⟩, by omega⟩
  · rcases why with large | ⟨markSet, afterStart, beforeEnd, belowMark⟩
    · omega
    · exact ⟨⟨k, old, by omega, by omega, Or.inr ⟨markSet, by omega, by omega, belowMark⟩⟩,
        by omega⟩
  · rw [whole] at low high why
    dsimp only at low high why
    rcases why with large | ⟨_, afterStart, _, _⟩ <;> omega

/-- The pending mark after a recorded packet. -/
theorem FlightRecordPost.pending (post : FlightRecordPost law before after packet)
    (pending : PendingWf law before max) (atMax : max ≤ packet.start.val) (grown : max ≤ max')
    (ordered : packet.start.val ≤ packet.end.val)
    (divides : packet.packet_len.val ∣ packet.end.val - packet.start.val) :
    PendingWf law after max' := by
  have markLe := pending.le_max
  refine ⟨by rw [post.pending_end_eq]; omega, ?_⟩
  intro i present afterStart beforeEnd
  rw [post.pending_end_eq] at afterStart beforeEnd ⊢
  have origin := post.group_origin i present
  dsimp only at origin
  rcases origin with ⟨k, old, same⟩ | ⟨k, old, sameStart, priorEnd, groupEnd, sameLen, isLen⟩ | whole
  · rw [same] at afterStart beforeEnd ⊢
    exact pending.aligned k old afterStart beforeEnd
  · have prior := pending.aligned k old (by omega) (by omega)
    have split : (flightGroupAt law after i).2.1 - before.pending_packet_end.val =
        (packet.end.val - packet.start.val) +
          ((flightGroupAt law before k).2.1 - before.pending_packet_end.val) := by
      omega
    rw [split]
    exact Nat.dvd_add (by rw [isLen]; exact divides) (by rw [sameLen]; exact prior)
  · rw [whole] at afterStart
    dsimp only at afterStart
    omega

end TcpLayerPathRetry
