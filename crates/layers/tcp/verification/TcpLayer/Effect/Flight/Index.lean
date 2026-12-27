import FictionetLayerTcp.Groups.flight_index
import Library

/-! # `flight::index`, the one place proofs read it

Ring index into a flight arena of length `capacity` starting at `head` with
offset `offset`: `head + offset` when `offset < capacity - head`, else
`offset - (capacity - head)`.

`flight_index_effect` states a run as `FlightIndexRun`. This is the only file
that unfolds `flight.index`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- What a run of `flight::index` answers. -/
inductive FlightIndexRun (head capacity offset : Usize) : Usize → Prop
  /-- `offset < capacity - head`: returns `head + offset`. -/
  | lower {room out : Usize}
      (sub_ok : capacity - head = ok room)
      (lt : offset < room)
      (add_ok : head + offset = ok out) :
      FlightIndexRun head capacity offset out
  /-- `¬ offset < capacity - head`: returns `offset - (capacity - head)`. -/
  | wrap {room out : Usize}
      (sub_ok : capacity - head = ok room)
      (ge : ¬ offset < room)
      (sub2_ok : offset - room = ok out) :
      FlightIndexRun head capacity offset out

/-- The effect lemma of `flight::index`, the only proof that unfolds it. -/
theorem flight_index_effect (head capacity offset out : Usize) :
    flight.index head capacity offset = ok out ↔ FlightIndexRun head capacity offset out := by
  constructor
  · intro h
    unfold flight.index at h
    obtain ⟨room, hroom, h⟩ := Library.bind_ok_inv h
    by_cases hlt : offset < room
    · simp only [hlt, ↓reduceIte] at h
      exact .lower hroom hlt h
    · simp only [hlt, ↓reduceIte] at h
      exact .wrap hroom hlt h
  · intro run
    unfold flight.index
    match run with
    | .lower (sub_ok := hroom) (lt := hlt) (add_ok := hadd) =>
      rw [hroom, bind_ok]
      simp only [hlt, ↓reduceIte]
      exact hadd
    | .wrap (sub_ok := hroom) (ge := hge) (sub2_ok := hsub) =>
      rw [hroom, bind_ok]
      simp only [hge, ↓reduceIte]
      exact hsub

end TcpEffect
