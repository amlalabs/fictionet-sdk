import FictionetLayerTcp.Groups.flight_Flight_initialize_capacity
import Library

/-! # `Flight::initialize_capacity`, the one place proofs read it

Lazily sets `capacity` to half of `arena`'s slice length, two runs for a group, when `arena` is `some`, or
returns `self` unchanged when `arena` is `none`.

`flight_initialize_capacity_effect` states a run as `InitializeCapacityRun`.
This is the only file that unfolds `flight.Flight.initialize_capacity`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- What a run of `Flight::initialize_capacity` answers. -/
inductive InitializeCapacityRun {E : Type _}
    (eR : core.convert.AsRef E (Slice assemble.Run))
    (self : flight.Flight E) : flight.Flight E → Prop
  /-- No arena: returns `self` unchanged. -/
  | no_arena (is_none : self.arena = none) :
      InitializeCapacityRun eR self self
  /-- Arena present: sets `capacity` to half of `Slice.len s`. -/
  | with_arena {arena : E} {s : Slice assemble.Run} {half : Usize}
      (is_some : self.arena = some arena)
      (as_ref_ok : eR.as_ref arena = ok s)
      (half_ok : Slice.len s / 2#usize = ok half) :
      InitializeCapacityRun eR self { self with capacity := half }

/-- The effect lemma of `Flight::initialize_capacity`, the only proof that unfolds it. -/
theorem flight_initialize_capacity_effect {E : Type _}
    (eR : core.convert.AsRef E (Slice assemble.Run))
    (eM : core.convert.AsMut E (Slice assemble.Run))
    (self out : flight.Flight E) :
    flight.Flight.initialize_capacity eR eM self = ok out ↔
      InitializeCapacityRun eR self out := by
  constructor
  · intro h
    unfold flight.Flight.initialize_capacity at h
    cases ha : self.arena with
    | none =>
      simp only [ha] at h
      cases Library.ok_inj h
      exact .no_arena ha
    | some arena =>
      simp only [ha] at h
      obtain ⟨s, href, h⟩ := Library.bind_ok_inv h
      obtain ⟨half, hhalf, h⟩ := Library.bind_ok_inv h
      cases Library.ok_inj h
      simpa [ha] using InitializeCapacityRun.with_arena ha href hhalf
  · intro run
    unfold flight.Flight.initialize_capacity
    match run with
    | .no_arena (is_none := ha) => simp only [ha]
    | .with_arena (is_some := ha) (as_ref_ok := href) (half_ok := hhalf) =>
      simp only [ha, href, bind_ok, hhalf]

/-- Resolves capacity before a flight-table write when it still has its initial marker. -/
abbrev ensureFlightCapacity {E : Type _}
    (eR : core.convert.AsRef E (Slice assemble.Run))
    (eM : core.convert.AsMut E (Slice assemble.Run)) (self : flight.Flight E) : Result (flight.Flight E) :=
  if self.capacity = core.num.Usize.MAX then flight.Flight.initialize_capacity eR eM self
  else ok self

/-- Capacity initialization step before a flight-table write. -/
inductive EnsureCapacity {E : Type _}
    (eR : core.convert.AsRef E (Slice assemble.Run))
    (eM : core.convert.AsMut E (Slice assemble.Run))
    (self : flight.Flight E) : flight.Flight E → Prop
  | init {self1 : flight.Flight E}
      (is_max : self.capacity = core.num.Usize.MAX)
      (init_ok : flight.Flight.initialize_capacity eR eM self = ok self1) :
      EnsureCapacity eR eM self self1
  | ready (not_max : self.capacity ≠ core.num.Usize.MAX) :
      EnsureCapacity eR eM self self

theorem ensure_flight_capacity_effect {E : Type _}
    (eR : core.convert.AsRef E (Slice assemble.Run))
    (eM : core.convert.AsMut E (Slice assemble.Run)) (self ready : flight.Flight E) :
    ensureFlightCapacity eR eM self = ok ready ↔ EnsureCapacity eR eM self ready := by
  constructor
  · intro run
    by_cases marker : self.capacity = core.num.Usize.MAX
    · exact .init marker (by simpa only [ensureFlightCapacity, marker, ↓reduceIte] using run)
    · simp only [ensureFlightCapacity, marker, ↓reduceIte, Result.ok.injEq] at run
      subst ready
      exact .ready marker
  · intro run
    cases run with
    | init marker checked => simpa only [ensureFlightCapacity, marker, ↓reduceIte] using checked
    | ready marker => simp only [ensureFlightCapacity, marker, ↓reduceIte]

/-- The repair interval and pending FIN carry through capacity initialization. -/
structure FlightRetryFields {E : Type _} (before after : flight.Flight E) : Prop where
  upper : after.retry_end = before.retry_end
  cursor : after.retry_at = before.retry_at
  fin : after.retry_fin = before.retry_fin

theorem FlightRetryFields.trans {E : Type _} {before middle after : flight.Flight E}
    (first : FlightRetryFields before middle) (last : FlightRetryFields middle after) :
    FlightRetryFields before after :=
  ⟨last.upper.trans first.upper, last.cursor.trans first.cursor, last.fin.trans first.fin⟩

theorem EnsureCapacity.retry_fields {E : Type _}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    {before after : flight.Flight E} (run : EnsureCapacity eR eM before after) :
    FlightRetryFields before after := by
  cases run with
  | ready => exact ⟨rfl, rfl, rfl⟩
  | init _ resolved =>
    cases (flight_initialize_capacity_effect eR eM _ _).mp resolved <;> exact ⟨rfl, rfl, rfl⟩

end TcpEffect
