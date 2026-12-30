import StackProofs.Acceptance.RightBegun

/-! # The rest of a datagram, and the broadcast address

An address becomes a broadcast address of the interface, or is none any more, when the program sets another prefix length between
two fragments: 192.0.2.7 is one with 192.0.2.1/29 and none with /24. The program named the station of 192.0.2.7.

* `router_wrong`: the first fragment went to a router, and the rest may not go to every station (RFC 1122 3.3.6).
* `now_every`: a datagram for 192.0.2.7 itself goes on to every station once this is a broadcast address.
* `now_one`: it goes on to the station of 192.0.2.7 once this is none any more.
* `every_wrong`: then it may not go on to every station. -/

open Aeneas Aeneas.Std fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

/-- The station of all. -/
def allStations : List U8 := List.replicate 6 255#u8

/-- `pieceTo` for the hardware address `station`, for 192.0.2.7 itself. -/
def pieceNear (station : List U8) (place : U8 × U8) : List U8 :=
  station ++ ((pieceTo 7#u8 place).drop 6).take 24 ++ [192#u8, 0#u8, 2#u8, 7#u8]

/-- `pieceTo` for every station: its destination is off the link. -/
def pieceToAll (place : U8 × U8) : List U8 := allStations ++ (pieceTo 7#u8 place).drop 6

private def named : List (Nat × List U8) := [(3221225991, (stationOf 7#u8).val)]

/-- A frame for every station goes along with a fragment only to a broadcast address: `named` has no such station. -/
private theorem to_all {held : List (Nat × Nat)} {sent : List (List U8)} {frame : List U8} (every : frame.take 6 = allStations)
    (goes : GoesAlong held named sent frame) : ToAll held (long frame 30) := by
  have none (hop : Nat) : (hop, frame.take 6) ∉ named := by
    rw [every]
    exact fun mem => absurd (Prod.mk.inj (List.mem_singleton.mp mem)).2 (by decide)
  obtain ⟨-, -, -, -, -, -, -, ⟨-, all⟩ | ⟨hop, -, mem⟩ | ⟨-, -, mem⟩ | ⟨-, all, -⟩⟩ := goes
  · exact all (by unfold ToEvery; rw [every]; decide)
  · exact (none hop mem).elim
  · exact (none _ mem).elim
  · exact all

/-- **The rest does not go to every station when the router's address is a broadcast address now.** -/
theorem router_wrong : ¬ GoesAlong [(3221225985, 29)] named [pieceTo 7#u8 firstPlace] (pieceToAll nextPlace) :=
  fun goes => absurd (to_all (by decide) goes) (by unfold ToAll Shares; decide)

/-- **It goes to every station when its own destination is a broadcast address now.** -/
theorem now_every : GoesAlong [(3221225985, 29)] named [pieceNear (stationOf 7#u8).val firstPlace]
    (pieceNear allStations nextPlace) :=
  ⟨[], _, [], rfl, nofun, by unfold OfOneDatagram; decide, by decide,
      .inr (.inr (.inr (by unfold ToAll Shares ToEvery named; decide)))⟩

/-- **It goes to the station of its destination when this is no broadcast address any more.** -/
theorem now_one : GoesAlong [(3221225985, 24)] named [pieceNear allStations firstPlace]
    (pieceNear (stationOf 7#u8).val nextPlace) :=
  ⟨[], _, [], rfl, nofun, by unfold OfOneDatagram; decide, by decide,
      .inr (.inr (.inl (by unfold ToAll Shares ToEvery named; decide)))⟩

/-- **And to every station no more.** -/
theorem every_wrong : ¬ GoesAlong [(3221225985, 24)] named [pieceNear allStations firstPlace] (pieceNear allStations nextPlace) :=
  fun goes => absurd (to_all (by decide) goes) (by unfold ToAll Shares; decide)

end StackAccept

#print axioms StackAccept.router_wrong
#print axioms StackAccept.now_every
#print axioms StackAccept.now_one
#print axioms StackAccept.every_wrong
