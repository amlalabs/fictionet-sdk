import FictionetLayerTcp.Groups.flight_Flight_initialize_capacity
import Library
import FictionetLayerTcp.Groups.flight_Flight_append_group
import FictionetLayerTcp.Groups.flight_Flight_record_packet

/-! # `Flight::record_packet`, the one place proofs read it

Extends `self.tail.end` in place when the new packet is adjacent and has the
same `packet_len`, or otherwise delegates to `append_group`.

`flight_record_packet_effect` states a run as `RecordPacketRun`. This is the
only file that unfolds `flight.Flight.record_packet`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- What a run of `Flight::record_packet` answers. -/
inductive RecordPacketRun {E : Type _}
    (eR : core.convert.AsRef E (Slice assemble.Run))
    (eM : core.convert.AsMut E (Slice assemble.Run))
    (self : flight.Flight E) (start «end» una packet_len : U64) : flight.Flight E → Prop
  /-- Adjacent packet of equal size: extends `self.tail.end` to `end`. -/
  | extend
      (adjacent : self.tail.end = start)
      (same_len : self.tail.packet_len = packet_len) :
      RecordPacketRun eR eM self start «end» una packet_len
        { self with tail := { self.tail with «end» } }
  /-- Non-adjacent or different size: delegates to `append_group`. -/
  | append {out : flight.Flight E}
      (not_extend : ¬ (self.tail.end = start ∧ self.tail.packet_len = packet_len))
      (append_ok : flight.Flight.append_group eR eM self start «end» packet_len una = ok out) :
      RecordPacketRun eR eM self start «end» una packet_len out

/-- The effect lemma of `Flight::record_packet`, the only proof that unfolds it. -/
theorem flight_record_packet_effect {E : Type _}
    (eR : core.convert.AsRef E (Slice assemble.Run))
    (eM : core.convert.AsMut E (Slice assemble.Run))
    (self : flight.Flight E) (start «end» una packet_len : U64) (out : flight.Flight E) :
    flight.Flight.record_packet eR eM self start «end» una packet_len = ok out ↔
      RecordPacketRun eR eM self start «end» una packet_len out := by
  constructor
  · intro h
    unfold flight.Flight.record_packet at h
    by_cases hadj : self.tail.end = start
    · simp only [hadj, ↓reduceIte] at h
      by_cases hsl : self.tail.packet_len = packet_len
      · simp only [hsl, ↓reduceIte] at h
        cases Library.ok_inj h
        simpa [hsl] using RecordPacketRun.extend hadj hsl
      · simp only [hsl, ↓reduceIte] at h
        exact .append (fun ⟨_, h2⟩ => hsl h2) h
    · simp only [hadj, ↓reduceIte] at h
      exact .append (fun ⟨h1, _⟩ => hadj h1) h
  · intro run
    unfold flight.Flight.record_packet
    match run with
    | .extend (adjacent := hadj) (same_len := hsl) =>
      simp only [hadj, hsl, ↓reduceIte]
    | .append (not_extend := hne) (append_ok := happ) =>
      by_cases hadj : self.tail.end = start
      · have hsl : self.tail.packet_len ≠ packet_len := fun h => hne ⟨hadj, h⟩
        simp only [hadj, hsl, ↓reduceIte]
        exact happ
      · simp only [hadj, ↓reduceIte]
        exact happ

end TcpEffect
