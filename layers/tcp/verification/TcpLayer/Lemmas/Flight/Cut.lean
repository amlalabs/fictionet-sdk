import TcpLayer.Inv.TopInv.RowDefs.FlightWf
import TcpLayer.Effect.Flight.CancelRetry

/-! # Where the groups come from after a resend

`Flight::repaired` and `Flight::retransmitted` replace the packet boundaries
across a resent range `[start, finish)`. `CutOrigin` says where each group of
the new table comes from: an old group kept or cut at one of its packet
boundaries, a piece of one old packet beside the resent range, the resent
range itself, or an old group kept whole around a resent packet of its own
length. `RepairedCut` adds where `Flight::repaired` leaves the pending mark. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerFlight

/-- The origin of every group of `after`, once `[start, finish)` was resent
out of `before`. -/
def CutOrigin {E : Type _}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    (law : PoolProofs.Lawful eR eM) (before after : flight.Flight E) (start finish : Nat) :
    Prop :=
  ∀ i, i < after.len.val →
    -- An old group, whole or cut at a packet boundary, clear of the range.
    (∃ k, k < before.len.val ∧
      (flightGroupAt law before k).1 ≤ (flightGroupAt law after i).1 ∧
      (flightGroupAt law after i).2.1 ≤ (flightGroupAt law before k).2.1 ∧
      (flightGroupAt law after i).2.2 = (flightGroupAt law before k).2.2 ∧
      (flightGroupAt law before k).2.2 ∣
        ((flightGroupAt law before k).2.1 - (flightGroupAt law after i).2.1) ∧
      ((flightGroupAt law after i).2.1 ≤ start ∨ finish ≤ (flightGroupAt law after i).1)) ∨
    -- A piece of the old packet `[a, b)`: its rest after the range, or its
    -- start before the range.
    (∃ k a b, k < before.len.val ∧
      (flightGroupAt law before k).1 ≤ a ∧ a ≤ (flightGroupAt law after i).1 ∧
      (flightGroupAt law after i).2.1 ≤ b ∧ b ≤ (flightGroupAt law before k).2.1 ∧
      b - a = (flightGroupAt law before k).2.2 ∧
      (flightGroupAt law before k).2.2 ∣ ((flightGroupAt law before k).2.1 - b) ∧
      (flightGroupAt law after i).2.2 ≤ (flightGroupAt law before k).2.2 ∧
      (((flightGroupAt law after i).2.1 = b ∧ finish ≤ (flightGroupAt law after i).1) ∨
        ((flightGroupAt law after i).2.1 ≤ start ∧ start < b))) ∨
    -- The resent range.
    (start ≤ (flightGroupAt law after i).1 ∧ (flightGroupAt law after i).2.1 ≤ finish ∧
      (flightGroupAt law after i).2.2 ≤ finish - start) ∨
    -- An old group kept whole around a resent packet of its own length; no
    -- mark is left.
    (∃ k, k < before.len.val ∧ flightGroupAt law after i = flightGroupAt law before k ∧
      (flightGroupAt law after i).2.2 ≤ finish - start ∧ after.pending_packet_end.val = 0)

/-- The table after `Flight::repaired` resent `[start, finish)` out of one
stored packet: the origin of its groups, and the pending mark, which is
cleared or at the end `b` of that packet `[a, b)` of the old group `k`. -/
structure RepairedCut {E : Type _}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    (law : PoolProofs.Lawful eR eM) (before after : flight.Flight E) (start finish : Nat) :
    Prop where
  groups : CutOrigin law before after start finish
  mark : after.pending_packet_end = 0#u64 ∨
    ∃ k a b, k < before.len.val ∧ after.pending_packet_end.val = b ∧ finish < b ∧
      (flightGroupAt law before k).1 ≤ a ∧ a ≤ start ∧ b ≤ (flightGroupAt law before k).2.1 ∧
      b - a = (flightGroupAt law before k).2.2 ∧
      (flightGroupAt law before k).2.2 ∣ ((flightGroupAt law before k).2.1 - b)
  running : after.retry_end = before.retry_end ∨ after.pending_packet_end = 0#u64

/-- Cancelling the retry keeps the groups and clears the mark. -/
theorem RepairedCut.cancelled {E : Type _}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    {law : PoolProofs.Lawful eR eM} {before after : flight.Flight E} {start finish : Nat}
    (cut : RepairedCut law before after start finish) :
    RepairedCut law before (TcpEffect.flightCancelled after) start finish := by
  refine ⟨?_, Or.inl rfl, Or.inr rfl⟩
  intro i present
  rcases cut.groups i present with kept | piece | sent | ⟨k, old, whole, len, _⟩
  · exact Or.inl kept
  · exact Or.inr (Or.inl piece)
  · exact Or.inr (Or.inr (Or.inl sent))
  · exact Or.inr (Or.inr (Or.inr ⟨k, old, whole, len, rfl⟩))

end TcpLayerFlight
