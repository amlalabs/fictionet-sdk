import TcpLayer.Effect.Flight.Oversized
import TcpLayer.Lemmas.Flight.MoveTo

/-! # Two tables with the same packets

`Alike` tables have the same groups, last one and marks, each at its own places. What a row reads of them is
the same, and so is what it writes while both have the places, or have as many. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpEffect TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerFlight

variable {E : Type _}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
  {lw : PoolProofs.Lawful eR eM} {one two : flight.Flight E}

/-- How many groups the memory of a table can hold. -/
noncomputable def flightPlaces (lw : PoolProofs.Lawful eR eM) (f : flight.Flight E) : Nat :=
  match f.arena with
  | none => 0
  | some arena => (lw.view arena).length / 2

/-- The capacity is known: it is not the mark of a table whose memory was not looked at yet. -/
def Counted (lw : PoolProofs.Lawful eR eM) (f : flight.Flight E) : Prop := f.capacity.val = flightPlaces lw f

/-- `two` has the packets and the marks of `one`, maybe at other places. They have `size` and `size'` places, which
is as many, or else room for `more` groups in each. -/
structure Alike (lw : PoolProofs.Lawful eR eM) (size size' more : Nat) (one two : flight.Flight E) : Prop where
  cap : FlightCapWf lw one
  cap' : FlightCapWf lw two
  runs : ∀ i, i < one.len.val → flightRunAt lw two i = flightRunAt lw one i
  marks : two = { one with arena := two.arena, capacity := two.capacity, head := two.head }
  places : flightPlaces lw one = size
  places' : flightPlaces lw two = size'
  room : size' = size ∨ one.len.val + more ≤ size ∧ one.len.val + more ≤ size'

variable {size size' more less : Nat}

theorem Alike.weaken (alike : Alike lw size size' more one two) (fewer : less ≤ more) : Alike lw size size' less one two :=
  { alike with room := alike.room.imp_right fun both => by omega }

theorem Alike.len (alike : Alike lw size size' more one two) : two.len = one.len := by rw [alike.marks]

theorem Alike.groups (alike : Alike lw size size' more one two) : flightGroups lw two = flightGroups lw one := by
  rw [flightGroups, alike.len]
  exact List.map_congr_left fun i here => alike.runs i (List.mem_range.mp here)

/-- Tables with the same groups at each place. -/
theorem runs_of_groups (groups : flightGroups lw two = flightGroups lw one) (len : two.len = one.len) (i : Nat)
    (here : i < one.len.val) : flightRunAt lw two i = flightRunAt lw one i := by
  have := congrArg (·[i]?) groups
  simpa [flightGroups, here, len] using this

section
variable (alike : Alike lw size size' more one two)
include alike

/-- A group that `one` answers, `two` does. -/
theorem Alike.group {offset : Usize} (here : offset < one.len) {g : flight.PacketRun}
    (read : flight.Flight.group eR eM one offset = ok g) : flight.Flight.group eR eM two offset = ok g := by
  rw [flight_group_ok alike.cap offset here] at read
  rw [flight_group_ok alike.cap' offset (alike.len ▸ here), alike.runs _ here, read]

theorem Alike.first_after {position : U64} {off : Usize} (read : flight.Flight.first_after eR eM one position = ok off) :
    flight.Flight.first_after eR eM two position = ok off := by
  rw [flight_first_after_effect] at read ⊢
  rw [FirstAfterRun, alike.len]
  suffices go : ∀ p, Loop.LoopWhile (FirstAfterStep eR eM one position) FirstAfterDone p off → p.2.val ≤ one.len.val →
      Loop.LoopWhile (FirstAfterStep eR eM two position) FirstAfterDone p off from go _ read (Nat.le_refl _)
  clear read
  intro p run
  induction run with
  | done ended => exact fun _ => .done ended
  | step round _ ih =>
    intro inside
    have half {low high span half mid : Usize} (lt : low < high) (sub_ok : high - low = ok span)
        (div_ok : span / 2#usize = ok half) (mid_ok : low + half = ok mid) : mid.val < high.val := by
      obtain ⟨_, again, halved⟩ := UScalar.div_spec (x := span) (y := 2#usize) (by decide)
      cases Library.ok_inj (again.symm.trans div_ok)
      have := Library.sub_val sub_ok
      have := Library.add_val mid_ok
      scalar_tac
    cases round with
    | upper lt sub_ok div_ok mid_ok group_ok le next_ok =>
      have below := half lt sub_ok div_ok mid_ok
      exact .step (.upper lt sub_ok div_ok mid_ok (alike.group (below.trans_le inside) group_ok) le next_ok) (ih inside)
    | lower lt sub_ok div_ok mid_ok group_ok gt =>
      have below := half lt sub_ok div_ok mid_ok
      exact .step (.lower lt sub_ok div_ok mid_ok (alike.group (below.trans_le inside) group_ok) gt)
        (ih (below.le.trans inside))

theorem Alike.oversized {from_ una mss : U64} {found : Option assemble.Run}
    (read : flight.Flight.oversized eR eM one from_ una mss = ok found) :
    flight.Flight.oversized eR eM two from_ una mss = ok found := by
  have group := @Alike.group _ _ _ _ _ _ _ _ _ alike
  have first := @Alike.first_after _ _ _ _ _ _ _ _ _ alike
  obtain ⟨arena, capacity, head, rfl⟩ : ∃ arena capacity head, two = { one with arena, capacity, head } :=
    ⟨_, _, _, alike.marks⟩
  rw [flight_oversized_effect] at read ⊢
  cases read with
  | mk cursor_ok first_ok loop_run =>
    refine .mk cursor_ok (first first_ok) ?_
    clear first_ok
    induction loop_run with
    | done ended =>
      refine .done ?_
      cases ended with
      | past_end => exact .past_end ‹_›
      | past_retry lt read => exact .past_retry lt (group lt read) ‹_› ‹_› ‹_› ‹_›
      | hit_first_oversized lt read =>
        exact .hit_first_oversized lt (group lt read) ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_›
      | hit_first_pending lt read =>
        exact .hit_first_pending lt (group lt read) ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_›
      | hit_next_oversized lt read =>
        exact .hit_next_oversized lt (group lt read) ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_›
      | hit_next_pending lt read =>
        exact .hit_next_pending lt (group lt read) ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_›
    | step round _ ih =>
      refine .step ?_ ih
      cases round with
      | skip_last lt read => exact .skip_last lt (group lt read) ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_›
      | skip_next lt read =>
        exact .skip_next lt (group lt read) ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_›

end

end TcpLayerFlight
