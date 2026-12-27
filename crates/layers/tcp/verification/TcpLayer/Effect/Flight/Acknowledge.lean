import FictionetLayerTcp.Groups.flight_PacketRun_unpack
import Library
import FictionetLayerTcp.Groups.flight_Flight_acknowledge
import FictionetLayerTcp.Groups.flight_Flight_acknowledge_retry

/-! # `Flight::acknowledge`, the one place proofs read it

Fast path when no retry is active (`has_retry = false`): returns `(false, self)`
unchanged. Otherwise delegates to `acknowledge_retry`.

`flight_acknowledge_effect` states a run as `AcknowledgeRun`. This is the only
file that unfolds `flight.Flight.acknowledge`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- What a run of `Flight::acknowledge` answers. -/
inductive AcknowledgeRun {E : Type _}
    (eR : core.convert.AsRef E (Slice assemble.Run))
    (eM : core.convert.AsMut E (Slice assemble.Run))
    (self : flight.Flight E) (una : U64) : Bool × flight.Flight E → Prop
  /-- No retry active: returns `(false, self)`. -/
  | inactive
      (has_retry_ok : flight.Flight.has_retry self = ok false) :
      AcknowledgeRun eR eM self una (false, self)
  /-- Retry active: delegates to `acknowledge_retry`. -/
  | active {out : Bool × flight.Flight E}
      (has_retry_ok : flight.Flight.has_retry self = ok true)
      (retry_ok : flight.Flight.acknowledge_retry eR eM self una = ok out) :
      AcknowledgeRun eR eM self una out

/-- The effect lemma of `Flight::acknowledge`, the only proof that unfolds it. -/
theorem flight_acknowledge_effect {E : Type _}
    (eR : core.convert.AsRef E (Slice assemble.Run))
    (eM : core.convert.AsMut E (Slice assemble.Run))
    (self : flight.Flight E) (una : U64) (out : Bool × flight.Flight E) :
    flight.Flight.acknowledge eR eM self una = ok out ↔
      AcknowledgeRun eR eM self una out := by
  constructor
  · intro h
    unfold flight.Flight.acknowledge at h
    obtain ⟨b, hb, h⟩ := Library.bind_ok_inv h
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      cases Library.ok_inj h
      exact .inactive hb
    | true =>
      simp only [↓reduceIte] at h
      exact .active hb h
  · intro run
    unfold flight.Flight.acknowledge
    match run with
    | .inactive (has_retry_ok := hb) =>
      rw [hb, bind_ok]
      simp only [Bool.false_eq_true, ↓reduceIte]
    | .active (has_retry_ok := hb) (retry_ok := hret) =>
      rw [hb, bind_ok]
      simp only [↓reduceIte]
      exact hret

end TcpEffect
