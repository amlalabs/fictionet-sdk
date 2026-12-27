import TcpLayer.Inv.TopInv.RowDefs.FlightWf

/-! # The pending mark of a partly repaired packet

`Flight::repaired` leaves `pending_packet_end` at the end of a packet it
resent only in part, so the planner still selects the rest. `PendingWf`
says where the mark may be: at or below SND.MAX, and on a packet boundary of
the group it lies in. The planner reads the mark against `PacketRun::packet`,
which cuts a group at those boundaries.

`crates/layers/tcp/src/flight.rs`, test `path_retry_history_matches_last_packets`,
checks both clauses on the native table. A mark need not be the end of its
group: the test reaches marks inside a group. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerPathRetry

variable {E : Type}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- The pending mark of `stored` is at or below `max` and on a packet
boundary of the group it lies in. -/
structure PendingWf (law : PoolProofs.Lawful eR eM) (stored : flight.Flight E) (max : Nat) :
    Prop where
  le_max : stored.pending_packet_end.val ≤ max
  aligned : ∀ i, i < stored.len.val →
    (flightGroupAt law stored i).1 < stored.pending_packet_end.val →
    stored.pending_packet_end.val ≤ (flightGroupAt law stored i).2.1 →
    (flightGroupAt law stored i).2.2 ∣
      ((flightGroupAt law stored i).2.1 - stored.pending_packet_end.val)

/-- A table with no mark. -/
theorem PendingWf.of_unmarked {law : PoolProofs.Lawful eR eM} {stored : flight.Flight E}
    {max : Nat} (whole : stored.pending_packet_end = 0#u64) : PendingWf law stored max := by
  have zero : (0#u64).val = 0 := rfl
  refine ⟨by rw [whole, zero]; exact Nat.zero_le _, ?_⟩
  intro i _ below
  rw [whole, zero] at below
  exact (Nat.not_lt_zero _ below).elim

/-- SND.MAX may rise. -/
theorem PendingWf.mono {law : PoolProofs.Lawful eR eM} {stored : flight.Flight E}
    {max max' : Nat} (wf : PendingWf law stored max) (le : max ≤ max') :
    PendingWf law stored max' :=
  ⟨wf.le_max.trans le, wf.aligned⟩

/-- The frame of `PendingWf`: every group that remains was there before, and
the mark is the same or cleared. -/
theorem PendingWf.of_groups {law : PoolProofs.Lawful eR eM} {before after : flight.Flight E}
    {max max' : Nat} (wf : PendingWf law before max) (le : max ≤ max')
    (mark : after.pending_packet_end = before.pending_packet_end ∨
      after.pending_packet_end = 0#u64)
    (groups : ∀ i, i < after.len.val → ∃ k, k < before.len.val ∧
      flightGroupAt law after i = flightGroupAt law before k) :
    PendingWf law after max' := by
  rcases mark with same | whole
  · refine ⟨by rw [same]; exact wf.le_max.trans le, ?_⟩
    intro i present below within
    obtain ⟨k, old, group⟩ := groups i present
    rw [group, same] at below within ⊢
    exact wf.aligned k old below within
  · exact .of_unmarked whole

/-- Two multiples of `L` below `E` differ by a multiple of `L`. -/
theorem dvd_gap {L E p e : Nat} (hp : L ∣ E - p) (he : L ∣ E - e) (pe : p ≤ e) (eE : e ≤ E) :
    L ∣ e - p := by
  obtain ⟨c, hc⟩ := hp
  obtain ⟨d, hd⟩ := he
  refine ⟨c - d, ?_⟩
  rw [Nat.mul_sub, ← hc, ← hd]
  omega

/-- A packet boundary inside the packet `[a, b)` is `b`. -/
theorem boundary_eq {L E a b p : Nat} (hp : L ∣ E - p) (hb : L ∣ E - b) (width : b - a = L)
    (low : a < p) (high : p ≤ b) (bE : b ≤ E) : p = b := by
  have gap := dvd_gap hp hb high bE
  have small : b - p < L := by omega
  have none := Nat.eq_zero_of_dvd_of_lt gap small
  omega

/-- At most one group holds a given position as an inner or end boundary. -/
theorem group_unique {law : PoolProofs.Lawful eR eM} {stored : flight.Flight E}
    {iss una max textBound x i k : Nat}
    (wf : FlightWf law stored iss una max textBound)
    (hi : i < stored.len.val) (hk : k < stored.len.val)
    (il : (flightGroupAt law stored i).1 < x) (ih : x ≤ (flightGroupAt law stored i).2.1)
    (kl : (flightGroupAt law stored k).1 < x) (kh : x ≤ (flightGroupAt law stored k).2.1) :
    i = k := by
  rcases Nat.lt_trichotomy i k with lt | eq | gt
  · have sorted := wf.groups_sorted i k lt hk
    omega
  · exact eq
  · have sorted := wf.groups_sorted k i gt hi
    omega

end TcpLayerPathRetry
