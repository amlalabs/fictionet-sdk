import FictionetLayerTcp.Groups.flight_Flight_initialize_capacity
import Library
import FictionetLayerTcp.Groups.flight_Flight_record
import FictionetLayerTcp.Groups.flight_Flight_record_packet

/-! # `Flight::record`, the one place proofs read it

Records a newly sent range `start..end` when `end.saturating_sub(start)`
exceeds `SMALLEST_MSS`, delegating to `record_packet`, or returns `self`
unchanged otherwise.

`flight_record_effect` states a run as `RecordRun`. This is the only file that
unfolds `flight.Flight.record`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- What a run of `Flight::record` answers. -/
inductive RecordRun {E : Type _}
    (eR : core.convert.AsRef E (Slice assemble.Run))
    (eM : core.convert.AsMut E (Slice assemble.Run))
    (self : flight.Flight E) (start «end» una : U64) : flight.Flight E → Prop
  /-- Length exceeds `SMALLEST_MSS`: delegates to `record_packet`. -/
  | kept {min_mss : U64} {out : flight.Flight E}
      (min_ok : flight.SMALLEST_MSS = ok min_mss)
      (gt : core.num.U64.saturating_sub «end» start > min_mss)
      (record_ok : flight.Flight.record_packet eR eM self start «end» una
        (core.num.U64.saturating_sub «end» start) = ok out) :
      RecordRun eR eM self start «end» una out
  /-- Length fits within `SMALLEST_MSS`: returns `self` unchanged. -/
  | small {min_mss : U64}
      (min_ok : flight.SMALLEST_MSS = ok min_mss)
      (le : ¬ core.num.U64.saturating_sub «end» start > min_mss) :
      RecordRun eR eM self start «end» una self

/-- The effect lemma of `Flight::record`, the only proof that unfolds it. -/
theorem flight_record_effect {E : Type _}
    (eR : core.convert.AsRef E (Slice assemble.Run))
    (eM : core.convert.AsMut E (Slice assemble.Run))
    (self : flight.Flight E) (start «end» una : U64) (out : flight.Flight E) :
    flight.Flight.record eR eM self start «end» una = ok out ↔
      RecordRun eR eM self start «end» una out := by
  constructor
  · intro h
    unfold flight.Flight.record at h
    simp only [lift, bind_ok] at h
    obtain ⟨mm, hmin, h⟩ := Library.bind_ok_inv h
    by_cases hgt : core.num.U64.saturating_sub «end» start > mm
    · simp only [hgt, ↓reduceIte] at h
      exact .kept hmin hgt h
    · simp only [hgt, ↓reduceIte] at h
      cases Library.ok_inj h
      exact .small hmin hgt
  · intro run
    unfold flight.Flight.record
    match run with
    | .kept (min_ok := hmin) (gt := hgt) (record_ok := hrec) =>
      simp only [lift, bind_ok, hmin, hgt, ↓reduceIte]
      exact hrec
    | .small (min_ok := hmin) (le := hle) =>
      simp only [lift, bind_ok, hmin, hle, ↓reduceIte]

end TcpEffect
