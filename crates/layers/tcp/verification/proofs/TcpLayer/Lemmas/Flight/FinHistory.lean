import TcpLayer.Effect.Flight.FinNeedsRepair
import TcpLayer.Effect.Flight.RecordFin
import TcpLayer.Lemmas.Flight.Mutate
import Library

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp TcpEffect TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerFlight

private theorem flight_recorded_fin_preserves_wf {E : Type _}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lw : PoolProofs.Lawful eR eM} {ready : flight.Flight E}
    (packetLen : U64) (repaired : Bool) (resent : Bool) {iss una maxBound textBound : Nat}
    (prior : FlightWf lw ready iss una maxBound textBound)
    (actual : ∀ arena, ready.arena = some arena → ready.capacity.val = (lw.view arena).length / 2) :
    FlightWf lw (flightRecordedFin ready packetLen repaired resent) iss una maxBound textBound := by
  by_cases configured : ready.capacity = 0#usize
  · rw [flight_recorded_fin_without_capacity ready packetLen repaired resent configured]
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
        have half := actual runs arena
        have some_place : ready.capacity.val ≠ 0 := fun empty =>
          configured (UScalar.eq_of_val_eq empty)
        omega
    have changed (retryFin : Bool) :
        FlightWf lw { ready with fin_packet_len := packetLen, fin_resent := resent, retry_fin := retryFin }
          iss una maxBound textBound :=
        prior.of_marks prior.retry_end_le prior.retry_after_syn fun _ => stored
    cases repaired with
    | false =>
      rw [flight_recorded_fin_with_capacity ready packetLen resent configured]
      exact changed false
    | true =>
      rw [flight_recorded_fin_after_repair ready packetLen resent configured]
      exact (changed ready.retry_fin).of_cancel_retry

theorem flight_record_fin_total {E : Type _}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lw : PoolProofs.Lawful eR eM} {before : flight.Flight E}
    (packetLen : U64) (repaired : Bool) (resent : Bool) {iss una maxBound textBound : Nat}
    (prior : FlightWf lw before iss una maxBound textBound) :
    ∃ after, flight.Flight.record_fin eR eM before packetLen repaired resent = ok after ∧
      FlightWf lw after iss una maxBound textBound := by
  obtain ⟨ready, ensured, readyWf, _, _, _, _, _, _, _, _, actual⟩ := flight_ensure_capacity_total prior
  refine ⟨flightRecordedFin ready packetLen repaired resent, ?_,
    flight_recorded_fin_preserves_wf packetLen repaired resent readyWf actual⟩
  exact (flight_record_fin_effect eR eM before packetLen repaired resent _).mpr (.mk ensured)

theorem flight_record_fin_capacity_of_storage {E : Type _}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lw : PoolProofs.Lawful eR eM} {before after : flight.Flight E}
    {packetLen : U64} {repaired resent : Bool}
    (prior : FlightCapWf lw before) (stored : FlightStoresFin lw before)
    (run : flight.Flight.record_fin eR eM before packetLen repaired resent = ok after) :
    after.capacity ≠ 0#usize := by
  cases (flight_record_fin_effect eR eM before packetLen repaired resent after).mp run with
  | @mk ready capacity =>
    have configured : ready.capacity ≠ 0#usize := by
      cases capacity with
      | ready => exact prior.capacity_of_fin_storage stored
      | init _ resolved =>
        cases (flight_initialize_capacity_effect eR eM before _).mp resolved with
        | no_arena arena => simp [FlightStoresFin, arena] at stored
        | @with_arena arena bytes half present observed halved =>
          have same := Library.ok_inj (observed.symm.trans (lw.as_ref arena))
          subst bytes
          simp only [FlightStoresFin, present] at stored
          intro empty
          have value : half.val = 0 := congrArg UScalar.val empty
          obtain ⟨whole, divides, divided⟩ :=
            UScalar.div_spec (x := Slice.len (lw.view arena)) (y := 2#usize) (by decide)
          obtain rfl := Library.ok_inj (halved.symm.trans divides)
          have length : half.val = (lw.view arena).length / 2 := by
            simpa [Slice.len, Slice.length] using divided
          omega
    cases repaired with
    | false =>
      rw [flight_recorded_fin_with_capacity ready packetLen resent configured]
      exact configured
    | true =>
      rw [flight_recorded_fin_after_repair ready packetLen resent configured]
      exact configured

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
    {packetLen : U64} {repaired resent : Bool}
    (run : flight.Flight.record_fin eR eM before packetLen repaired resent = ok after) :
    flightRetryWork after ≤ flightRetryWork before ∧
      (after.capacity ≠ 0#usize → before.retry_fin = true →
        flightRetryWork after < flightRetryWork before) := by
  cases (flight_record_fin_effect eR eM before packetLen repaired resent after).mp run with
  | @mk ready capacity =>
    obtain ⟨upper, cursor, fin⟩ := capacity.retry_fields
    have work : flightRetryWork ready = flightRetryWork before := by
      unfold flightRetryWork
      rw [upper, cursor, fin]
    rw [← work]
    by_cases configured : ready.capacity = 0#usize
    · rw [flight_recorded_fin_without_capacity ready packetLen repaired resent configured]
      exact ⟨Nat.le_refl _, fun positive _ => (positive configured).elim⟩
    · cases repaired with
      | false =>
        rw [flight_recorded_fin_with_capacity ready packetLen resent configured]
        simp only [flightRetryWork, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, ← fin]
        cases ready.retry_fin <;> simp
      | true =>
        rw [flight_recorded_fin_after_repair ready packetLen resent configured]
        simp only [flightRetryWork, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, ← fin]
        simp only [show (0#u64 : U64).val = 0 from rfl, Nat.zero_sub, Nat.mul_zero]
        change 0 ≤ _ ∧ (_ → _)
        exact ⟨Nat.zero_le _, fun _ pending => by rw [pending]; simp⟩

end TcpLayerFlight
