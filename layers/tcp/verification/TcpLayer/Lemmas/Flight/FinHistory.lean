import TcpLayer.Effect.Flight.FinNeedsRepair
import TcpLayer.Effect.Flight.RecordFin
import TcpLayer.Lemmas.Flight.Mutate
import Library

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp TcpEffect TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerFlight

/-- A committed FIN replaces its previous packet length and consumes the
pending FIN. The selective FIN write also clears the current retry interval. -/
structure RecordedFin {E : Type _} (after : flight.Flight E) (packetLen : U64)
    (repaired : Bool) : Prop where
  packetLength : after.fin_packet_len = packetLen
  finConsumed : after.retry_fin = false
  repairFinished : repaired = true → after.retry_end = 0#u64

theorem flight_record_fin_history {E : Type _}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)} {before after : flight.Flight E}
    {packetLen : U64} {repaired : Bool}
    (run : flight.Flight.record_fin eR eM before packetLen repaired = ok after)
    (configured : after.capacity ≠ 0#usize) : RecordedFin after packetLen repaired := by
  cases (flight_record_fin_effect eR eM before packetLen repaired after).mp run with
  | @mk ready _ =>
    by_cases empty : ready.capacity = 0#usize
    · rw [flight_recorded_fin_without_capacity ready packetLen repaired empty] at configured
      exact (configured empty).elim
    · cases repaired with
      | false =>
        rw [flight_recorded_fin_with_capacity ready packetLen empty]
        exact ⟨rfl, rfl, fun impossible => nomatch impossible⟩
      | true =>
        rw [flight_recorded_fin_after_repair ready packetLen empty]
        exact ⟨rfl, rfl, fun _ => rfl⟩

private theorem flight_recorded_fin_preserves_wf {E : Type _}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lw : PoolProofs.Lawful eR eM} {ready : flight.Flight E}
    (packetLen : U64) (repaired : Bool) {iss una maxBound textBound : Nat}
    (prior : FlightWf lw ready iss una maxBound textBound)
    (actual : ∀ arena, ready.arena = some arena → ready.capacity.val = (lw.view arena).length) :
    FlightWf lw (flightRecordedFin ready packetLen repaired) iss una maxBound textBound := by
  by_cases configured : ready.capacity = 0#usize
  · rw [flight_recorded_fin_without_capacity ready packetLen repaired configured]
    exact prior
  · have stored : FlightStoresFin lw ready := by
      have cap := prior.cap.cap_ok
      cases arena : ready.arena with
      | none =>
        rw [arena] at cap
        obtain ⟨empty, _, _⟩ := cap
        exact (configured (UScalar.eq_of_val_eq empty)).elim
      | some runs =>
        simp only [FlightStoresFin, arena]
        rw [← actual runs arena]
        exact Nat.pos_of_ne_zero (fun empty => configured (UScalar.eq_of_val_eq empty))
    have changed (retryFin : Bool) :
        FlightWf lw { ready with fin_packet_len := packetLen, retry_fin := retryFin }
          iss una maxBound textBound :=
        { cap := ⟨prior.cap.cap_ok⟩, empty_tail := prior.empty_tail,
          groups_wf := prior.groups_wf, groups_sorted := prior.groups_sorted,
          retry_end_le := prior.retry_end_le, retry_after_syn := prior.retry_after_syn,
          fin_storage := fun _ => stored }
    cases repaired with
    | false =>
      rw [flight_recorded_fin_with_capacity ready packetLen configured]
      exact changed false
    | true =>
      rw [flight_recorded_fin_after_repair ready packetLen configured]
      exact (changed ready.retry_fin).of_cancel_retry

theorem flight_record_fin_total {E : Type _}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lw : PoolProofs.Lawful eR eM} {before : flight.Flight E}
    (packetLen : U64) (repaired : Bool) {iss una maxBound textBound : Nat}
    (prior : FlightWf lw before iss una maxBound textBound) :
    ∃ after, flight.Flight.record_fin eR eM before packetLen repaired = ok after ∧
      FlightWf lw after iss una maxBound textBound := by
  obtain ⟨ready, ensured, readyWf, _, _, _, _, _, _, _, _, actual⟩ := flight_ensure_capacity_total prior
  refine ⟨flightRecordedFin ready packetLen repaired, ?_,
    flight_recorded_fin_preserves_wf packetLen repaired readyWf actual⟩
  exact (flight_record_fin_effect eR eM before packetLen repaired _).mpr (.mk ensured)

theorem flight_record_fin_capacity_of_storage {E : Type _}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lw : PoolProofs.Lawful eR eM} {before after : flight.Flight E}
    {packetLen : U64} {repaired : Bool}
    (prior : FlightCapWf lw before) (stored : FlightStoresFin lw before)
    (run : flight.Flight.record_fin eR eM before packetLen repaired = ok after) :
    after.capacity ≠ 0#usize := by
  cases (flight_record_fin_effect eR eM before packetLen repaired after).mp run with
  | @mk ready capacity =>
    have configured : ready.capacity ≠ 0#usize := by
      cases capacity with
      | ready => exact prior.capacity_of_fin_storage stored
      | init _ resolved =>
        cases (flight_initialize_capacity_effect eR eM before _).mp resolved with
        | no_arena arena => simp [FlightStoresFin, arena] at stored
        | @with_arena arena bytes present observed =>
          have same := Library.ok_inj (observed.symm.trans (lw.as_ref arena))
          subst bytes
          simp only [FlightStoresFin, present] at stored
          intro empty
          have value := congrArg UScalar.val empty
          change (Slice.len (lw.view arena)).val = 0 at value
          have length : (Slice.len (lw.view arena)).val = (lw.view arena).length := by
            simp [Slice.len, Slice.length]
          omega
    cases repaired with
    | false =>
      rw [flight_recorded_fin_with_capacity ready packetLen configured]
      exact configured
    | true =>
      rw [flight_recorded_fin_after_repair ready packetLen configured]
      exact configured

/-- Sending the FIN in a nonempty selective retry strictly reduces the
remaining interval, including when it contained no data to repair. -/
theorem RecordedFin.repairShrinks {E : Type _} {before after : flight.Flight E} {packetLen : U64}
    (committed : RecordedFin after packetLen true)
    (outstanding : before.retry_at.val < before.retry_end.val) :
    after.retry_end.val - after.retry_at.val < before.retry_end.val - before.retry_at.val := by
  rw [committed.repairFinished rfl]
  change 0 - after.retry_at.val < before.retry_end.val - before.retry_at.val
  rw [Nat.zero_sub]
  exact Nat.sub_pos_of_lt outstanding

/-- Remaining bytes come first, with one final unit for an owed FIN repair. -/
def flightRetryWork {E : Type _} (f : flight.Flight E) : Nat :=
  2 * (f.retry_end.val - f.retry_at.val) + if f.retry_fin then 1 else 0

theorem flightRetryWork_data_eq {E : Type _} (f : flight.Flight E)
    (fin : f.retry_fin = false) :
    flightRetryWork f = 2 * (f.retry_end.val - f.retry_at.val) := by
  simp [flightRetryWork, fin]

theorem flightRetryWork_with_fin_eq {E : Type _} (f : flight.Flight E)
    (fin : f.retry_fin = true) :
    flightRetryWork f = 2 * (f.retry_end.val - f.retry_at.val) + 1 := by
  simp [flightRetryWork, fin]

theorem flightRetryWork_congr {E : Type _} {before after : flight.Flight E}
    (retryEnd : after.retry_end = before.retry_end)
    (retryAt : after.retry_at = before.retry_at) (fin : after.retry_fin = before.retry_fin) :
    flightRetryWork after = flightRetryWork before := by
  simp only [flightRetryWork, retryEnd, retryAt, fin]

@[simp] theorem flightRetryWork_cancelled {E : Type _} (f : flight.Flight E) :
    flightRetryWork (flightCancelled f) = 0 := by
  rw [flightRetryWork_data_eq _ rfl]
  simp

theorem flightRetryWork_lt {E : Type _} (f : flight.Flight E) :
    flightRetryWork f < 2 * (U64.max + 1) := by
  have bounded : f.retry_end.val ≤ U64.max := by scalar_tac
  unfold flightRetryWork
  cases f.retry_fin <;> simp <;> omega

/-- Committing a FIN consumes its pending work in a configured flight table.
It also clears the byte interval when the send finishes a selective repair. -/
theorem flight_record_fin_retry_work {E : Type _}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)} {before after : flight.Flight E}
    {packetLen : U64} {repaired : Bool}
    (run : flight.Flight.record_fin eR eM before packetLen repaired = ok after) :
    flightRetryWork after ≤ flightRetryWork before ∧
      (after.capacity ≠ 0#usize → before.retry_fin = true →
        flightRetryWork after < flightRetryWork before) := by
  cases (flight_record_fin_effect eR eM before packetLen repaired after).mp run with
  | @mk ready capacity =>
    obtain ⟨upper, cursor, fin⟩ := capacity.retry_fields
    have work : flightRetryWork ready = flightRetryWork before := by
      unfold flightRetryWork
      rw [upper, cursor, fin]
    rw [← work]
    by_cases configured : ready.capacity = 0#usize
    · rw [flight_recorded_fin_without_capacity ready packetLen repaired configured]
      exact ⟨Nat.le_refl _, fun positive _ => (positive configured).elim⟩
    · cases repaired with
      | false =>
        rw [flight_recorded_fin_with_capacity ready packetLen configured]
        simp only [flightRetryWork, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, ← fin]
        cases ready.retry_fin <;> simp
      | true =>
        rw [flight_recorded_fin_after_repair ready packetLen configured]
        simp only [flightRetryWork, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, ← fin]
        simp only [show (0#u64 : U64).val = 0 from rfl, Nat.zero_sub, Nat.mul_zero]
        change 0 ≤ _ ∧ (_ → _)
        exact ⟨Nat.zero_le _, fun _ pending => by rw [pending]; simp⟩

end TcpLayerFlight
