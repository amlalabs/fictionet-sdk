import TcpLayer.Effect.Flight.InitializeCapacity
import TcpLayer.Effect.Flight.CancelRetry
import FictionetLayerTcp.Groups.flight_Flight_record_fin

/-! The committed FIN packet updates its own history and consumes its pending
repair. A FIN which finishes a selective repair clears the retry interval. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

abbrev flightRecordedFin {E : Type _} (self : flight.Flight E) (packetLen : U64)
    (repaired : Bool) (resent : Bool) : flight.Flight E :=
  if self.capacity != 0#usize then
    if repaired then flightCancelled { self with fin_packet_len := packetLen, fin_resent := resent }
    else { self with fin_packet_len := packetLen, fin_resent := resent, retry_fin := false }
  else self

theorem flight_recorded_fin_without_capacity {E : Type _} (self : flight.Flight E)
    (packetLen : U64) (repaired : Bool) (resent : Bool) (empty : self.capacity = 0#usize) :
    flightRecordedFin self packetLen repaired resent = self := by
  simp only [flightRecordedFin, empty, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]

theorem flight_recorded_fin_with_capacity {E : Type _} (self : flight.Flight E)
    (packetLen : U64) (resent : Bool) (configured : self.capacity ≠ 0#usize) :
    flightRecordedFin self packetLen false resent =
      { self with fin_packet_len := packetLen, fin_resent := resent, retry_fin := false } := by
  simp only [flightRecordedFin, bne_iff_ne.mpr configured, Bool.false_eq_true, ↓reduceIte]

theorem flight_recorded_fin_after_repair {E : Type _} (self : flight.Flight E)
    (packetLen : U64) (resent : Bool) (configured : self.capacity ≠ 0#usize) :
    flightRecordedFin self packetLen true resent = flightCancelled { self with fin_packet_len := packetLen, fin_resent := resent } := by
  simp only [flightRecordedFin, bne_iff_ne.mpr configured, ↓reduceIte]

inductive RecordFinRun {E : Type _}
    (eR : core.convert.AsRef E (Slice assemble.Run))
    (eM : core.convert.AsMut E (Slice assemble.Run)) (self : flight.Flight E)
    (packetLen : U64) (repaired : Bool) (resent : Bool) : flight.Flight E → Prop where
  | mk {ready : flight.Flight E} (capacity : EnsureCapacity eR eM self ready) :
      RecordFinRun eR eM self packetLen repaired resent (flightRecordedFin ready packetLen repaired resent)

private theorem flight_record_fin_read_eq {E : Type _}
    (eR : core.convert.AsRef E (Slice assemble.Run))
    (eM : core.convert.AsMut E (Slice assemble.Run)) (self : flight.Flight E)
    (packetLen : U64) (repaired : Bool) (resent : Bool) :
    flight.Flight.record_fin eR eM self packetLen repaired resent = (do
      let ready ← ensureFlightCapacity eR eM self
      ok (flightRecordedFin ready packetLen repaired resent)) := by
  unfold flight.Flight.record_fin ensureFlightCapacity
  congr 1
  funext ready
  by_cases empty : ready.capacity = 0#usize
  · simp only [flight_recorded_fin_without_capacity ready packetLen repaired resent empty,
      empty, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  · cases repaired with
    | false => simp only [bne_iff_ne.mpr empty, Bool.false_eq_true, ↓reduceIte,
        flight_recorded_fin_with_capacity ready packetLen resent empty]
    | true => simp only [bne_iff_ne.mpr empty, ↓reduceIte, flight_cancel_retry_eq,
        flight_recorded_fin_after_repair ready packetLen resent empty]

theorem flight_record_fin_effect {E : Type _}
    (eR : core.convert.AsRef E (Slice assemble.Run))
    (eM : core.convert.AsMut E (Slice assemble.Run)) (self : flight.Flight E)
    (packetLen : U64) (repaired : Bool) (resent : Bool) (out : flight.Flight E) :
    flight.Flight.record_fin eR eM self packetLen repaired resent = ok out ↔
      RecordFinRun eR eM self packetLen repaired resent out := by
  rw [flight_record_fin_read_eq]
  constructor
  · intro run
    obtain ⟨ready, capacity, written⟩ := Library.bind_ok_inv run
    obtain rfl := (Library.ok_inj written).symm
    exact .mk ((ensure_flight_capacity_effect eR eM self ready).mp capacity)
  · rintro ⟨capacity⟩
    rw [(ensure_flight_capacity_effect eR eM self _).mpr capacity, bind_ok]

end TcpEffect
