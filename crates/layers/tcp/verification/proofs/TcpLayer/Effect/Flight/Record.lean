import FictionetLayerTcp.Groups.flight_Flight_record
import Library

/-! # `Flight::record`, the one place proofs read it

Records a packet `start..end` sent at `sentAt`: the last group grows when the
packet is adjacent, of the same length and sent in the same millisecond;
otherwise `append_group` gets it as a group of its own.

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
    (self : flight.Flight E) (start «end» una sentAt : U64) : flight.Flight E → Prop
  /-- The packet continues the last group. -/
  | extend {len : U64}
      (len_ok : «end» - start = ok len)
      (adjacent : self.tail.end = start)
      (same_len : self.tail.packet_len = len)
      (same_time : self.tail.sent_at = sentAt) :
      RecordRun eR eM self start «end» una sentAt { self with tail := { self.tail with «end» } }
  /-- The packet is a group of its own. -/
  | append {len : U64} {out : flight.Flight E}
      (len_ok : «end» - start = ok len)
      (not_extend : ¬ (self.tail.end = start ∧ self.tail.packet_len = len ∧
        self.tail.sent_at = sentAt))
      (append_ok : flight.Flight.append_group eR eM self
        { start, «end», packet_len := len, sent_at := sentAt } una = ok out) :
      RecordRun eR eM self start «end» una sentAt out

/-- The effect lemma of `Flight::record`, the only proof that unfolds it. -/
theorem flight_record_effect {E : Type _}
    (eR : core.convert.AsRef E (Slice assemble.Run))
    (eM : core.convert.AsMut E (Slice assemble.Run))
    (self : flight.Flight E) (start «end» una sentAt : U64) (out : flight.Flight E) :
    flight.Flight.record eR eM self start «end» una sentAt = ok out ↔
      RecordRun eR eM self start «end» una sentAt out := by
  have joined : flight.Flight.record eR eM self start «end» una sentAt = (do
      let len ← «end» - start
      (if self.tail.end = start ∧ self.tail.packet_len = len ∧ self.tail.sent_at = sentAt then
        ok { self with tail := { self.tail with «end» } }
      else flight.Flight.append_group eR eM self
        { start, «end», packet_len := len, sent_at := sentAt } una)) := by
    unfold flight.Flight.record
    congr 1
    funext len
    by_cases h1 : self.tail.end = start <;> by_cases h2 : self.tail.packet_len = len <;>
      by_cases h3 : self.tail.sent_at = sentAt <;> simp only [h1, h2, h3, ↓reduceIte, and_self,
        and_true, and_false]
  rw [joined]
  constructor
  · intro h
    obtain ⟨len, hlen, h⟩ := Library.bind_ok_inv h
    split at h
    · next same =>
      cases Library.ok_inj h
      exact .extend hlen same.1 same.2.1 same.2.2
    · next other => exact .append hlen other h
  · intro run
    match run with
    | .extend hlen h1 h2 h3 => rw [hlen, bind_ok, ite_eq_left ⟨h1, h2, h3⟩]
    | .append hlen other happ => rw [hlen, bind_ok, ite_eq_right other, happ]

end TcpEffect
