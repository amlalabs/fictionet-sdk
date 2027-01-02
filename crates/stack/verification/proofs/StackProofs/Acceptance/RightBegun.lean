import StackProofs.Acceptance.WrongHop

/-! # The rest of a datagram that has begun to leave, whatever the routes are now

The interface has 192.0.2.1/24, and the program named the stations of 192.0.2.7 and 192.0.2.8. An Echo Reply to 198.51.100.5 was cut
in three.

* `rest_goes_on`: the first fragment went to the station of 192.0.2.7, and the second goes there, by any routes: those that name
  another router, those that expired, and none.
* `rest_wrong`: it may not go to the station of 192.0.2.8, not even when the routes lead there now.
* `none_before`: the second goes nowhere when the first never left.
* `first_wrong`: a first fragment has no such leave. When the route names the host itself, it may not go to the station of
  192.0.2.7. -/

open Aeneas Aeneas.Std fictionet_core fictionet_stack
open fictionet_layer_ip.given (GivenRoute)

set_option autoImplicit false

namespace StackAccept

/-- To 198.51.100.0/24 by the host itself. -/
def byItself : GivenRoute :=
  { byRouter with via_router := .V4 (Std.Array.make 4#usize [192#u8, 0#u8, 2#u8, 1#u8] (by decide)) }

/-- The start of a frame from 192.0.2.1 for the station `last`: a fragment of the ICMP message with the Identification 5 to
198.51.100.5, where `place` is the octets of the flags and the offset. -/
def pieceTo (last : U8) (place : U8 × U8) : List U8 :=
  [2#u8, 0#u8, 0#u8, 0#u8, 0#u8, last, 2#u8, 0#u8, 0#u8, 0#u8, 0#u8, 1#u8, 8#u8, 0#u8, 69#u8, 0#u8, 0#u8, 28#u8, 0#u8, 5#u8,
      place.1, place.2,
    64#u8, 1#u8, 0#u8, 0#u8, 192#u8, 0#u8, 2#u8, 1#u8, 198#u8, 51#u8, 100#u8, 5#u8]

/-- More fragments come, and this is the first. -/
def firstPlace : U8 × U8 := (32#u8, 0#u8)

/-- More fragments come, and this one starts at the octet 8. -/
def nextPlace : U8 × U8 := (32#u8, 1#u8)

/-- What the program knows, with the frames `sent` that went before. -/
structure Began (g : Program) (step : Step) (sent : List (Int × List U8)) : Prop where
  held : heldBy step.addressing false = [(3221225985, 24)]
  named : g.named = [(3221225991, (stationOf 7#u8).val), (3221225992, (stationOf 8#u8).val)]
  got : g.got = []
  quiet : step.read = []
  sent : g.sent = sent

variable {g : Program} {step : Step} {sent : List (Int × List U8)}

private theorem value_itself : valueOf byItself.via_router = 3221225985 := by
  simp only [byItself, valueOf]
  rw [CodecMeaning.u32_from_be_bytes]
  decide

/-- The route leads to the host itself alone, at every time. -/
theorem only_inside {clock : Int} {hop : Nat} :
    NextHop [(3221225985, 24)] [byItself] clock 3221225985 3325256709 hop ↔ hop = 3221225985 := by
  have leads : Leads clock 3325256709 byItself := by
    obtain ⟨one, -, -, rest⟩ := route_leads clock
    exact ⟨one, rfl, by rw [value_itself]; decide, rest⟩
  constructor
  · rintro (⟨no, -⟩ | ⟨-, r, mem, -, is, -⟩)
    · exact (not_straight no).elim
    · rw [is, List.mem_singleton.mp mem, value_itself]
  · rintro rfl
    exact .inr ⟨not_straight, byItself, List.mem_singleton.mpr rfl, leads, value_itself.symm, fun other mem _ => by
      rw [List.mem_singleton.mp mem]⟩

/-- What the text asks of a later fragment here: it goes along with an earlier one. -/
private theorem right_iff (began : Began g step sent) {frame : List U8} (later : word frame 20 % 2 ^ 13 ≠ 0) :
    RightStation g step [] frame ↔
      GoesAlong [(3221225985, 24)] [(3221225991, (stationOf 7#u8).val), (3221225992, (stationOf 8#u8).val)] (sent.map Prod.snd)
          frame := by
  unfold RightStation
  simp only [ite_eq_left later, began.held, began.named, began.got, began.quiet, began.sent, List.map_nil, List.append_nil,
      List.filterMap_nil]

/-- **The rest goes on to the station where the first fragment went**, whatever the routes are now. -/
theorem rest_goes_on (began : Began g step [(0, pieceTo 7#u8 firstPlace)]) : RightStation g step [] (pieceTo 7#u8 nextPlace) := by
  have one : OfOneDatagram (pieceTo 7#u8 firstPlace) (pieceTo 7#u8 nextPlace) := by unfold OfOneDatagram; decide
  exact (right_iff began (by decide)).mpr ⟨[], _, [], rfl, nofun, one, by decide,
      .inl ⟨rfl, fun every => absurd every (by unfold ToEvery; decide)⟩⟩

/-- **It goes to no other station**, whatever the routes are now. -/
theorem rest_wrong (began : Began g step [(0, pieceTo 7#u8 firstPlace)]) : ¬ RightStation g step [] (pieceTo 8#u8 nextPlace) := by
  rw [right_iff began (by decide)]
  rintro ⟨before, earlier, after, is, -, -, -, goes⟩
  obtain rfl : pieceTo 7#u8 firstPlace = earlier := by
    cases before with
    | nil => exact (List.cons.inj is).1
    | cons _ before => cases before <;> cases is
  rcases goes with ⟨same, -⟩ | ⟨hop, one, two⟩ | ⟨every, -⟩ | ⟨-, -, every⟩
  · exact absurd same (by decide)
  · have here : (pieceTo 7#u8 firstPlace).take 6 = (stationOf 7#u8).val := by decide
    have there : (pieceTo 8#u8 nextPlace).take 6 = (stationOf 8#u8).val := by decide
    have differ : (stationOf 7#u8).val ≠ (stationOf 8#u8).val := by decide
    rw [here] at one
    rw [there] at two
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false, differ, differ.symm, and_true, and_false, or_false,
      false_or] at one two
    omega
  all_goals exact absurd every (by unfold ToEvery; decide)

/-- **It goes nowhere when no fragment of its datagram went before.** -/
theorem none_before (began : Began g step []) : ¬ RightStation g step [] (pieceTo 7#u8 nextPlace) := by
  rw [right_iff began (by decide)]
  rintro ⟨before, _, _, is, -⟩
  cases before <;> cases is

/-- **A first fragment goes by the routes of now**, whatever went before: here they name the host itself, which has no station. -/
theorem first_wrong (began : Began g step sent) (routes : g.routes = [byItself]) :
    ¬ RightStation g step [] (pieceTo 7#u8 firstPlace) := by
  have first : ¬ word (pieceTo 7#u8 firstPlace) 20 % 2 ^ 13 ≠ 0 := by decide
  have src : long (pieceTo 7#u8 firstPlace) 26 = 3221225985 := by decide
  have dst : long (pieceTo 7#u8 firstPlace) 30 = 3325256709 := by decide
  have away := (to_one_station began.held).1
  rw [← dst] at away
  unfold RightStation
  simp only [ite_eq_right first, ite_eq_right away, src, dst, began.held, began.named, began.got, began.quiet, routes, List.map_nil,
    List.append_nil, goesBy_none, only_inside, List.filterMap_nil, List.not_mem_nil, false_and, exists_false, and_false, or_false]
  rintro ⟨_, claimed, rfl⟩
  simp at claimed

end StackAccept

#print axioms StackAccept.rest_goes_on
#print axioms StackAccept.rest_wrong
#print axioms StackAccept.first_wrong
