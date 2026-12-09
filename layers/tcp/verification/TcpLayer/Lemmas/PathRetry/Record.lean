import TcpLayer.Lemmas.PathRetry.Sent
import TcpLayer.Inv.PathRetry.Pending
import TcpLayer.Lemmas.Flight.Mutate

/-! # The path retry across recording new data

`Flight::record` and `Flight::record_packet` add a packet at or past SND.MAX:
the last group grows by it, or a new group holds it, or the table is full and
drops it. No group they keep changes its packet length, and the pending mark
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

/-- `SentKeeps` for a recorded packet `[start, finish)` at or past SND.MAX, no
longer than the MSS. -/
theorem FlightRecordPost.sentKeeps {law : PoolProofs.Lawful eR eM}
    {before after : flight.Flight E} {una mss max start finish packetLen : Nat}
    (post : FlightRecordPost law before after start finish packetLen)
    (pending : PendingWf law before max) (atMax : max ≤ start)
    (ends : ∀ k, k < before.len.val → (flightGroupAt law before k).2.1 ≤ start)
    (short : packetLen ≤ mss)
    (marked : before.pending_packet_end ≠ 0#u64 → before.retry_end ≠ 0#u64) :
    SentKeeps law before after una mss start finish := by
  have markLe := pending.le_max
  refine ⟨?_, by rw [post.pending_end_eq, post.retry_end_eq]; exact marked,
    by rw [post.retry_end_eq]; exact id⟩
  intro pos _ selectable
  obtain ⟨i, present, low, high, why⟩ := selectable
  rw [post.pending_end_eq] at why
  have origin := post.group_origin i present
  dsimp only at origin
  rcases origin with ⟨k, old, lo, sameEnd, sameLen⟩ |
    ⟨k, old, sameStart, priorEnd, groupEnd, sameLen, isLen⟩ | whole
  · have stop := ends k old
    refine ⟨⟨k, old, by omega, by omega, ?_⟩, by omega⟩
    rcases why with large | ⟨markSet, afterStart, beforeEnd, belowMark⟩
    · exact Or.inl (by omega)
    · exact Or.inr ⟨markSet, by omega, by omega, belowMark⟩
  · rcases why with large | ⟨markSet, afterStart, beforeEnd, belowMark⟩
    · omega
    · exact ⟨⟨k, old, by omega, by omega, Or.inr ⟨markSet, by omega, by omega, belowMark⟩⟩,
        by omega⟩
  · rw [whole] at low high why
    dsimp only at low high why
    rcases why with large | ⟨_, afterStart, _, _⟩ <;> omega

/-- The pending mark after a recorded packet. -/
theorem FlightRecordPost.pending {law : PoolProofs.Lawful eR eM}
    {before after : flight.Flight E} {max max' start finish packetLen : Nat}
    (post : FlightRecordPost law before after start finish packetLen)
    (pending : PendingWf law before max) (atMax : max ≤ start) (grown : max ≤ max')
    (ordered : start ≤ finish) (divides : packetLen ∣ finish - start) :
    PendingWf law after max' := by
  have markLe := pending.le_max
  refine ⟨by rw [post.pending_end_eq]; omega, ?_⟩
  intro i present afterStart beforeEnd
  rw [post.pending_end_eq] at afterStart beforeEnd ⊢
  have origin := post.group_origin i present
  dsimp only at origin
  rcases origin with ⟨k, old, lo, sameEnd, sameLen⟩ |
    ⟨k, old, sameStart, priorEnd, groupEnd, sameLen, isLen⟩ | whole
  · rw [sameEnd, sameLen]
    exact pending.aligned k old (by omega) (by omega)
  · have prior := pending.aligned k old (by omega) (by omega)
    have split : (flightGroupAt law after i).2.1 - before.pending_packet_end.val =
        (finish - start) + ((flightGroupAt law before k).2.1 - before.pending_packet_end.val) := by
      omega
    rw [split]
    exact Nat.dvd_add (by rw [isLen]; exact divides) (by rw [sameLen]; exact prior)
  · rw [whole] at afterStart
    dsimp only at afterStart
    omega

end TcpLayerPathRetry
