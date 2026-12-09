import TcpLayer.Inv.TopInv.RowDefs.FlightWf

/-! # Where the groups come from after a resend

`Flight::repaired` and `Flight::retransmitted` replace the packet boundaries
across a resent range `[start, finish)`. `CutOrigin` says where each group of
the new table comes from: an old group kept or cut at one of its packet
boundaries, a piece of one old packet beside the resent range, or the resent
range itself. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerFlight

/-- The origin of every group of `after`, once `[start, finish)` was resent
out of `before`. -/
def CutOrigin {E : Type}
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
      (flightGroupAt law after i).2.2 ≤ finish - start)

end TcpLayerFlight
