import TcpLayer.Inv.PathRetry.Frame
import TcpLayer.Lemmas.Flight.Groups

/-! # The path retry across an advancing ACK

`Flight::acknowledge` drops acknowledged groups, moves the retry cursor up
to SND.UNA and may end the retry. Every group and the pending mark that
remain were there before, so the reduction that armed the retry still backs
every position the planner may select. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec
open TcpLayerTopInv
open TcpLayerFlight (FlightAcknowledgeOrigin groupAt_of_run)
open TcpLayerTopHandshakeIcmpSpecs (FlightAtWireCut)

set_option autoImplicit false

namespace TcpLayerPathRetry

variable {B E Message : Type}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- A position selectable after the ACK was selectable before it. -/
theorem Selectable.of_ack {law : PoolProofs.Lawful eR eM} {before after : flight.Flight E}
    {ack : U64} {mss pos : Nat} (origin : FlightAcknowledgeOrigin law before after ack)
    (selectable : Selectable law after mss pos) : Selectable law before mss pos := by
  obtain ⟨i, present, start, stop, why⟩ := selectable
  obtain ⟨k, old, same⟩ := groupAt_of_run origin.groups i present
  rw [same] at start stop why
  refine ⟨k, old, start, stop, ?_⟩
  rcases why with large | ⟨markSet, afterStart, beforeEnd, belowMark⟩
  · exact Or.inl large
  · rcases origin.retry with ⟨unchanged, _⟩ | ⟨_, whole⟩ | ⟨_, _, whole | ⟨_, samePending⟩⟩
    · rw [unchanged] at markSet afterStart beforeEnd belowMark
      exact Or.inr ⟨markSet, afterStart, beforeEnd, belowMark⟩
    · rw [whole] at markSet
      exact (markSet rfl).elim
    · rw [whole] at markSet
      exact (markSet rfl).elim
    · rw [samePending] at markSet afterStart beforeEnd belowMark
      exact Or.inr ⟨markSet, afterStart, beforeEnd, belowMark⟩

/-- A retry still running after the ACK was running before it, with the same FIN flag. -/
theorem running_before_ack {law : PoolProofs.Lawful eR eM}
    {before after : flight.Flight E} {ack : U64}
    (origin : FlightAcknowledgeOrigin law before after ack)
    (active : after.retry_end ≠ 0#u64) : before.retry_end ≠ 0#u64 := by
  rcases origin.retry with ⟨unchanged, stopped⟩ | ⟨stopped, _⟩ | ⟨sameEnd, _⟩
  · rw [unchanged] at active
    exact (active stopped).elim
  · exact (active stopped).elim
  · rw [sameEnd] at active
    exact active

/-- The row after an ACK that advanced SND.UNA: the packet history `history`
of the new row is the one `FlightAtWireCut.after_advancing_ack` gives. -/
theorem RowPathRetry.after_ack {law : PoolProofs.Lawful eR eM} {before after : conn.Conn B E}
    {agreed : Agreed} {tr es : List (Entry Message)} {ack : U64}
    (retry : RowPathRetry law before agreed tr)
    (history : FlightAtWireCut law after agreed (tr ++ es))
    (origin : FlightAcknowledgeOrigin law before.flight after.flight ack)
    (retryFin : after.flight.retry_fin = true → before.flight.retry_fin = true)
    (una : before.send.una.val ≤ after.send.una.val) (acked : after.send.una = ack)
    (max : before.send.max.val ≤ after.send.max.val)
    (mss : after.agreed.send_mss = before.agreed.send_mss)
    (fin : ∀ at_ : U64, after.send.fin = .Sent at_ ↔ before.send.fin = .Sent at_)
    (unsent : ∀ e ∈ es, ∀ z m, e ≠ .sent z m)
    (unconfirmed : ∀ e ∈ es, ∀ t n, e ≠ .wire (.pathMtuConfirmed t n)) :
    RowPathRetry law after agreed (tr ++ es) := by
  have mark : after.flight.pending_packet_end = before.flight.pending_packet_end ∨
      after.flight.pending_packet_end = 0#u64 := by
    rcases origin.retry with ⟨unchanged, _⟩ | ⟨_, whole⟩ | ⟨_, _, whole | ⟨_, samePending⟩⟩
    · exact Or.inl (by rw [unchanged])
    · exact Or.inr whole
    · exact Or.inr whole
    · exact Or.inl samePending
  refine ⟨history, ?_, ?_, retry.pending.of_groups max mark (groupAt_of_run origin.groups),
    retry.once.frame (.of_groups origin.groups) una origin.finResent fin (.of_unsent unsent), ?_⟩
  · intro partial_
    rcases origin.retry with ⟨unchanged, _⟩ | ⟨_, whole⟩ | ⟨sameEnd, _, whole | ⟨_, samePending⟩⟩
    · rw [unchanged] at partial_ ⊢
      exact retry.marked partial_
    · exact (partial_ whole).elim
    · exact (partial_ whole).elim
    · rw [samePending] at partial_
      rw [sameEnd]
      exact retry.marked partial_
  · intro active
    obtain ⟨j, limit, armed⟩ := retry.armed (running_before_ack origin active)
    have inside := armed.index_lt
    obtain ⟨t, entry⟩ := armed.reduced
    refine ⟨j, limit, ⟨t, by rw [List.getElem?_append_left inside]; exact entry⟩, ?_, ?_, ?_, ?_⟩
    · intro k t' n later _ confirmed
      by_cases old : k < tr.length
      · rw [List.getElem?_append_left old] at confirmed
        exact armed.unconfirmed k t' n later old confirmed
      · rw [List.getElem?_append_right (Nat.le_of_not_lt old)] at confirmed
        exact unconfirmed _ (List.mem_of_getElem? confirmed) t' n rfl
    · rw [mss]
      exact armed.budget
    · intro pos low selectable
      rw [mss] at selectable
      exact (armed.data pos (una.trans low) (selectable.of_ack origin)).append inside.le unsent
    · intro pending at_ sent low
      exact (armed.fin (retryFin pending) at_ ((fin at_).mp sent) (una.trans low)).append inside.le unsent
  · intro active
    rcases origin.retry with ⟨unchanged, stopped⟩ | ⟨stopped, _⟩ | ⟨_, at_, _⟩
    · exact (active (unchanged ▸ stopped)).elim
    · exact (active stopped).elim
    · rw [acked, at_]
      exact Nat.le_max_right _ _

end TcpLayerPathRetry
