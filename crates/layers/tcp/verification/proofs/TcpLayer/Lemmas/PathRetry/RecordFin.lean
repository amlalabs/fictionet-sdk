import TcpLayer.Lemmas.PathRetry.Sent
import TcpLayer.Lemmas.Flight.FinHistory
import TcpLayer.Lemmas.Flight.Mutate

/-! # The path retry across a recorded FIN packet

`Flight::record_fin` stores the length of the FIN packet. It changes no data
group. With storage for the table, no FIN repair is pending afterwards, and a
repaired FIN cancels the whole retry; without storage the table is as it was,
and a well-formed table without storage has no FIN length and no FIN repair.

`crates/layers/tcp/src/flight.rs`, test `path_retry_history_matches_last_packets`,
checks on the native table that a FIN packet keeps the groups, leaves the
pending mark or clears it, and leaves no FIN repair pending. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpEffect TcpLayerTopInv
open TcpLayerFlight (flight_ensure_capacity_total)

set_option autoImplicit false

namespace TcpLayerPathRetry

variable {E : Type}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- What `Flight::record_fin` does to a well-formed table. -/
structure RecordedFinTable (law : PoolProofs.Lawful eR eM) (before after : flight.Flight E)
    (packetLen : U64) (resent : Bool) : Prop where
  len : after.len = before.len
  runs : ∀ i, i < after.len.val → flightRunAt law after i = flightRunAt law before i
  mark : after.pending_packet_end = before.pending_packet_end ∨
    after.pending_packet_end = 0#u64
  running : after.retry_end = before.retry_end ∨
    (after.retry_end = 0#u64 ∧ after.pending_packet_end = 0#u64)
  noRepair : after.retry_fin = false
  stored : after.fin_packet_len = packetLen ∨
    (after.fin_packet_len = 0#u64 ∧ before.fin_packet_len = 0#u64)
  again : after.fin_resent = resent ∨ after.len.val = 0

theorem RecordedFinTable.groups {law : PoolProofs.Lawful eR eM} {before after : flight.Flight E}
    {packetLen : U64} {resent : Bool} (table : RecordedFinTable law before after packetLen resent)
    (i : Nat) (present : i < after.len.val) :
    flightGroupAt law after i = flightGroupAt law before i := by
  simp only [flightGroupAt, table.runs i present]

/-- The table after `Flight::record_fin`. -/
theorem flight_record_fin_table {law : PoolProofs.Lawful eR eM} {before after : flight.Flight E}
    {packetLen : U64} {repaired resent : Bool} {iss una maxBound textBound : Nat}
    (wf : FlightWf law before iss una maxBound textBound)
    (run : flight.Flight.record_fin eR eM before packetLen repaired resent = ok after) :
    RecordedFinTable law before after packetLen resent := by
  obtain ⟨ready, ensured, readyWf, sameLen, _, _, _, _, sameEnd, samePending, sameGroups, actual⟩ :=
    flight_ensure_capacity_total wf
  have expected : flight.Flight.record_fin eR eM before packetLen repaired resent =
      ok (flightRecordedFin ready packetLen repaired resent) :=
    (flight_record_fin_effect eR eM before packetLen repaired resent _).mpr (.mk ensured)
  obtain rfl := Library.ok_inj (run.symm.trans expected)
  by_cases configured : ready.capacity = 0#usize
  · rw [flight_recorded_fin_without_capacity ready packetLen repaired resent configured]
    have unstored : ¬ FlightStoresFin law ready := by
      intro stored
      exact readyWf.cap.capacity_of_fin_storage stored configured
    have noLength : ready.fin_packet_len = 0#u64 := by
      by_contra present
      exact unstored (readyWf.fin_storage (Or.inl present))
    have noRepair : ready.retry_fin = false := by
      cases pending : ready.retry_fin
      · rfl
      · exact (unstored (readyWf.fin_storage (Or.inr pending))).elim
    have priorLength : before.fin_packet_len = 0#u64 := by
      by_contra present
      have stored := wf.fin_storage (Or.inl present)
      have capacity := TcpLayerFlight.flight_record_fin_capacity_of_storage wf.cap stored run
      rw [flight_recorded_fin_without_capacity ready packetLen repaired resent configured] at capacity
      exact capacity configured
    exact ⟨sameLen, sameGroups, Or.inl samePending, Or.inl sameEnd, noRepair,
      Or.inr ⟨noLength, priorLength⟩, Or.inr (Nat.le_zero.mp
        (readyWf.cap.len_le_cap.trans_eq (congrArg UScalar.val configured)))⟩
  · cases repaired with
    | false =>
      rw [flight_recorded_fin_with_capacity ready packetLen resent configured]
      exact ⟨sameLen, sameGroups, Or.inl samePending, Or.inl sameEnd, rfl, Or.inl rfl, Or.inl rfl⟩
    | true =>
      rw [flight_recorded_fin_after_repair ready packetLen resent configured]
      exact ⟨sameLen, sameGroups, Or.inr rfl, Or.inr ⟨rfl, rfl⟩, rfl, Or.inl rfl, Or.inl rfl⟩

/-- A FIN packet makes no position selectable. -/
theorem RecordedFinTable.sentKeeps {law : PoolProofs.Lawful eR eM}
    {before after : flight.Flight E} {packetLen : U64} {resent : Bool} {una mss at_ : Nat}
    (table : RecordedFinTable law before after packetLen resent)
    (marked : before.pending_packet_end ≠ 0#u64 → before.retry_end ≠ 0#u64) :
    SentKeeps law before after una mss at_ at_ := by
  refine ⟨?_, ?_, ?_⟩
  · intro pos _ selectable
    obtain ⟨i, present, low, high, why⟩ := selectable
    rw [table.groups i present] at low high why
    refine ⟨⟨i, table.len ▸ present, low, high, ?_⟩, Nat.lt_or_ge pos at_⟩
    rcases why with large | ⟨markSet, afterStart, beforeEnd, belowMark⟩
    · exact Or.inl large
    · rcases table.mark with same | cleared
      · rw [same] at markSet afterStart beforeEnd belowMark
        exact Or.inr ⟨markSet, afterStart, beforeEnd, belowMark⟩
      · rw [cleared] at markSet
        exact (markSet rfl).elim
  · intro partial_
    rcases table.running with sameEnd | ⟨_, cleared⟩
    · rw [sameEnd]
      apply marked
      rcases table.mark with same | cleared
      · rw [← same]
        exact partial_
      · exact (partial_ cleared).elim
    · exact (partial_ cleared).elim
  · intro active
    rcases table.running with sameEnd | ⟨stopped, _⟩
    · rw [sameEnd] at active
      exact active
    · exact (active stopped).elim

/-- The pending mark after a FIN packet. -/
theorem RecordedFinTable.pending {law : PoolProofs.Lawful eR eM}
    {before after : flight.Flight E} {packetLen : U64} {resent : Bool} {max : Nat}
    (table : RecordedFinTable law before after packetLen resent)
    (pending : PendingWf law before max) : PendingWf law after max :=
  pending.of_groups (Nat.le_refl _) table.mark
    (fun i present => ⟨i, table.len ▸ present, table.groups i present⟩)

end TcpLayerPathRetry
