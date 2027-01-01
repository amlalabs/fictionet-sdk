import NetProofs.Lemmas.Calls.Times
import StackProofs.Lemmas.TcpPlacesOf
import TcpLayer.Top.Calls.ClosedWithFlight

/-! # New memory for a TCP row -/

open Aeneas Aeneas.Std Result fictionet_stack
open NetAccept SameVec
open fictionet_layer_tcp.assemble (Run)
open sockets.layout (TcpBuffers TcpPlaces)

set_option autoImplicit false

namespace NetCalls

/-- New memory with the places `places`. -/
def newRowMemory (places : TcpPlaces) : fictionet_layer_tcp.memory.RowMemory (alloc.vec.Vec U8) (alloc.vec.Vec Run) where
  receive := same 0#u8 places.receive
  send := same 0#u8 places.send
  early := same Run.EMPTY places.early
  scoreboard := same Run.EMPTY places.scoreboard
  flights := same Run.EMPTY places.flights

/-- The closed row on it. -/
def closedOn (places : TcpPlaces) : Result HeapTcpRow :=
  let memory := newRowMemory places
  closedRow memory.receive memory.send memory.early memory.scoreboard memory.flights

/-- There is such a row. -/
theorem closed_on (places : TcpPlaces) : ∃ row, closedOn places = ok row ∧
    TcpEffect.RowOn (newRowMemory places).receive (newRowMemory places).send (newRowMemory places).early
      (newRowMemory places).scoreboard row :=
  TcpEffect.closed_with_flight_on _ _ _ _ _ _ rfl rfl

variable {A G : Type} {later : fictionet_net.iface.heap.Heap G A} {asked : TcpBuffers} {places : TcpPlaces} {row : HeapTcpRow}

/-- It is a new row for a socket that starts with these places. -/
theorem new_tcp_row (start : StartPlaces later asked places) (made : closedOn places = ok row) : NewTcpRow later asked row :=
  ⟨places, _, _, _, _, _, start, same_val _ _, same_val _ _, same_val _ _, same_val _ _, same_val _ _, made⟩

/-- And every new row is one. -/
theorem _root_.NetAccept.NewTcpRow.made (new : NewTcpRow later asked row) :
    ∃ places, StartPlaces later asked places ∧ closedOn places = ok row := by
  obtain ⟨places, _, _, _, _, _, start, rx, tx, early, sacked, flights, made⟩ := new
  exact ⟨places, start, by rw [← made, rx.same, tx.same, early.same, sacked.same, flights.same]; rfl⟩

/-- `TcpPlaces::of` gives what a socket asks for. -/
theorem places_of (asked : TcpBuffers) : ∃ places, TcpPlaces.of asked = ok places ∧ PlacesFor asked places :=
  have ⟨_, _, ran, scoreboard, flights⟩ := StackEffect.tcpPlaces_of asked
  ⟨_, ran, rfl, rfl, rfl, scoreboard, flights⟩

/-- The places a new network chooses for a row are those `StartPlaces` says. -/
theorem start_places {whether : Bool} (is : later.LATER = ok whether) (asked : TcpBuffers) : ∃ places,
    (if whether then ok TcpPlaces.NONE else TcpPlaces.of asked) = ok places ∧ StartPlaces later asked places := by
  cases whether with
  | true => exact ⟨_, rfl, .inl ⟨is, by rw [TcpPlaces.NONE]⟩⟩
  | false =>
    obtain ⟨_, ran, places⟩ := places_of asked
    exact ⟨_, ran, .inr ⟨is, places⟩⟩

end NetCalls
