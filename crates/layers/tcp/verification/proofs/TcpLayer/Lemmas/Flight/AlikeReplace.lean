import TcpLayer.Lemmas.Flight.AlikeAppend
import TcpLayer.Lemmas.Flight.Replace

/-! # Groups replaced in alike tables leave them alike -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpEffect TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerFlight

variable {E : Type _}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
  {lw : PoolProofs.Lawful eR eM} {one two one' two' : flight.Flight E} {size size' more : Nat}

private theorem spill_runs_unique {f : flight.Flight E} {runs out out' : Slice assemble.Run}
    (run : SpillRuns f runs out) (run' : SpillRuns f runs out') : out = out' := by
  cases run with
  | skip none_ =>
    cases run' with
    | skip => rfl
    | write some_ => exact absurd none_ some_
  | write some_ sub_ok last_ok store_ok =>
    cases run' with
    | skip none_ => exact absurd none_ some_
    | write _ sub_ok' last_ok' store_ok' =>
      cases Library.ok_inj (sub_ok.symm.trans sub_ok')
      cases Library.ok_inj (last_ok.symm.trans last_ok')
      exact Library.ok_inj (store_ok.symm.trans store_ok')

private theorem reload_unique {f out out' : flight.Flight E} {runs : Slice assemble.Run} {len : Usize}
    (run : ReloadTail f runs len out) (run' : ReloadTail f runs len out') : out = out' := by
  cases run with
  | empty none_ =>
    cases run' with
    | empty => rfl
    | last some_ => exact absurd none_ some_
  | last some_ sub_ok last_ok load_ok =>
    cases run' with
    | empty none_ => exact absurd none_ some_
    | last _ sub_ok' last_ok' load_ok' =>
      cases Library.ok_inj (sub_ok.symm.trans sub_ok')
      cases Library.ok_inj (last_ok.symm.trans last_ok')
      cases Library.ok_inj (load_ok.symm.trans load_ok')
      rfl

private theorem written_unique {f out out' : flight.Flight E} {first after_ count removed base room : Usize}
    {parts : Slice flight.PacketRun} (run : ReplaceWritten eM f first after_ count removed base room parts out)
    (run' : ReplaceWritten eM f first after_ count removed base room parts out') : out = out' := by
  cases run with
  | overflow over =>
    cases run' with
    | overflow => rfl
    | no_arena fits => exact absurd over fits
    | written fits => exact absurd over fits
  | no_arena fits _ none_ =>
    cases run' with
    | overflow over => exact absurd over fits
    | no_arena => rfl
    | written _ _ is_some => rw [none_] at is_some; cases is_some
  | written fits len_ok is_some lent spill shift_ok write_ok reload =>
    cases run' with
    | overflow over => exact absurd over fits
    | no_arena _ _ none_ => rw [none_] at is_some; cases is_some
    | written _ len_ok' is_some' lent' spill' shift_ok' write_ok' reload' =>
      cases Option.some.inj (is_some.symm.trans is_some')
      cases Library.ok_inj (lent.symm.trans lent')
      cases Library.ok_inj (len_ok.symm.trans len_ok')
      cases spill_runs_unique spill spill'
      cases Library.ok_inj (shift_ok.symm.trans shift_ok')
      cases Library.ok_inj (write_ok.symm.trans write_ok')
      exact reload_unique reload reload'

/-- Room freed for `wanted` groups, in alike tables. `wanted` is at most the `more` groups they have room for. -/
private theorem Alike.free (alike : Alike lw size size' more one two) (counted : Counted lw one) (counted' : Counted lw two)
    {first wanted first1 first1' : Usize} {after_ : Result Usize} {small : U64}
    (fits : wanted.val ≤ one.len.val + more)
    (run : FreeRoom eR eM one first after_ wanted small (one', first1))
    (run' : FreeRoom eR eM two first after_ wanted small (two', first1')) :
    first1' = first1 ∧ Alike lw size size' more one' two' ∧ Counted lw one' ∧ Counted lw two' := by
  rcases alike.room with same | both
  · have places : two.capacity = one.capacity := UScalar.eq_of_val_eq (by rw [counted, counted', alike.places, alike.places', same])
    cases run with
    | drop over excess_ok after_ok drop_ok first_ok =>
      cases run' with
      | drop _ excess_ok' after_ok' drop_ok' first_ok' =>
        rw [places] at excess_ok'
        cases Library.ok_inj (excess_ok.symm.trans excess_ok')
        cases Library.ok_inj (after_ok.symm.trans after_ok')
        obtain ⟨rfl, alike, counted, counted', _⟩ := alike.drop_small counted counted' places drop_ok drop_ok'
        cases Library.ok_inj (first_ok.symm.trans first_ok')
        exact ⟨rfl, alike, counted, counted'⟩
      | keep fits => exact absurd (places ▸ over) fits
    | keep fits =>
      cases run' with
      | drop over => exact absurd (places ▸ over) fits
      | keep => exact ⟨rfl, alike, counted, counted'⟩
  · rw [← alike.places, ← alike.places', ← counted, ← counted'] at both
    cases run with
    | drop over => exact absurd over (by scalar_tac)
    | keep =>
      cases run' with
      | drop over => exact absurd over (by scalar_tac)
      | keep => exact ⟨rfl, alike, counted, counted'⟩

/-- The groups to replace are still in the table once room is freed. -/
private theorem freed_inside {f f' : flight.Flight E} (cap : FlightCapWf lw f) {first removed size first' : Usize}
    {after_ : Result Usize} {small : U64} (hafter : after_ = first + removed) (inside : first.val + removed.val ≤ f.len.val)
    (run : FreeRoom eR eM f first after_ size small (f', first')) :
    f'.capacity = f.capacity ∧ first'.val + removed.val ≤ f'.len.val := by
  cases run with
  | keep => exact ⟨rfl, inside⟩
  | @drop _ end_ _ _ _ over excess_ok after_ok drop_ok first_ok =>
    refine ⟨by cases (flight_drop_small_effect ..).mp drop_ok <;> rfl, ?_⟩
    have less := Library.sub_val first_ok
    have ends := Library.add_val (hafter.symm.trans after_ok)
    by_cases some_ : 0 < f.len.val
    · obtain ⟨_, is_some, half, _, hhead, fits⟩ := cap.arena_of_pos some_
      obtain ⟨_, _, _, _, drop_ok', _, _, _, _, _, _, groups, count⟩ :=
        flight_drop_small_total (eR := eR) (eM := eM) is_some half hhead some_ fits _ first end_ small (by omega)
      cases Library.ok_inj (drop_ok'.symm.trans drop_ok)
      have := congrArg List.length groups
      simp at this count ⊢
      omega
    · omega

/-- What the parts written in the place of the groups `first..after_` leave. -/
private theorem written_groups {f f' : flight.Flight E} (cap : FlightCapWf lw f) (counted : Counted lw f)
    (some_place : f.capacity ≠ 0#usize) {first after_ count removed base room : Usize}
    {parts : Slice flight.PacketRun} (count_ok : flight.count_non_empty parts = ok count)
    (inside : after_.val ≤ f.len.val) (after_ok : first + removed = ok after_)
    (base_ok : f.len - removed = ok base) (room_ok : f.capacity - base = ok room)
    (run : ReplaceWritten eM f first after_ count removed base room parts f') :
    FlightCapWf lw f' ∧ flightPlaces lw f' = flightPlaces lw f ∧
      (count > room ∧ f' = flightCancelled { f with len := 0#usize, tail := { f.tail with packet_len := 0#u64 } } ∨
      ¬ count > room ∧ ∃ arena len tail, f' = { f with arena, len, tail } ∧ base + count = ok len ∧
        (len = 0#usize → tail = { f.tail with packet_len := 0#u64 }) ∧
        flightGroups lw f' = (flightGroups lw f).take first.val ++ nonEmptyParts parts.val ++
          (flightGroups lw f).drop after_.val) := by
  have pos : 0 < f.capacity.val := Nat.pos_of_ne_zero fun zero => some_place (UScalar.eq_of_val_eq zero)
  obtain ⟨arena, is_some⟩ : ∃ arena, f.arena = some arena := by
    cases none_ : f.arena with
    | none => simp only [Counted, flightPlaces, none_] at counted; omega
    | some arena => exact ⟨arena, rfl⟩
  have half : f.capacity.val = (lw.view arena).length / 2 := by simpa only [Counted, flightPlaces, is_some] using counted
  have hhead : f.head.val < f.capacity.val := by
    have wf := cap.cap_ok
    rw [is_some] at wf
    rcases wf with ⟨_, zero, _⟩ | ⟨_, _, inside⟩
    · omega
    · exact (inside pos).1
  obtain ⟨_, vcount', vcount⟩ := flight_count_non_empty_total parts
  cases Library.ok_inj (vcount'.symm.trans count_ok)
  have vafter := Library.add_val after_ok
  have vbase : base.val = f.len.val - removed.val := (Library.sub_ok_val base_ok).2
  have vroom : room.val = f.capacity.val - base.val := (Library.sub_ok_val room_ok).2
  obtain ⟨_, run', cap', _, _, ⟨arena', is_some', size⟩, result⟩ := replace_written (eM := eM) is_some half hhead
    cap.len_le_cap vcount inside vafter vbase vroom
  cases written_unique run run'
  refine ⟨cap', by simp only [flightPlaces, is_some, is_some', size], ?_⟩
  cases run with
  | overflow over => exact .inl ⟨over, rfl⟩
  | no_arena _ _ none_ => rw [none_] at is_some; cases is_some
  | written fits len_ok _ _ _ _ _ reload =>
    refine .inr ⟨fits, ?_⟩
    have groups := (result.resolve_left fun cleared => fits cleared.1).2.2.2
    cases reload with
    | empty none_ => exact ⟨_, _, _, rfl, none_ ▸ len_ok, fun _ => rfl, groups⟩
    | last some_ => exact ⟨_, _, _, rfl, len_ok, fun none_ => absurd none_ some_, groups⟩

/-- **Alike tables are alike after groups are replaced**, where each has the places for them. -/
theorem Alike.replace (alike : Alike lw size size' (more + 4) one two) (counted : Counted lw one)
    (counted' : Counted lw two) (some_place : one.capacity ≠ 0#usize) (some_place' : two.capacity ≠ 0#usize) {first after_ : Usize}
    {parts : Slice flight.PacketRun} (inside : after_.val ≤ one.len.val)
    (few : (nonEmptyParts parts.val).length + first.val ≤ after_.val + 4)
    (run : flight.Flight.replace_groups eR eM one first after_ parts = ok one')
    (run' : flight.Flight.replace_groups eR eM two first after_ parts = ok two') : Alike lw size size' more one' two' := by
  cases (flight_replace_groups_effect ..).mp run with
  | @mk count removed _ _ _ _ _ _ _ base room _ _ _ count_ok removed_ok rest_ok size_ok free rest1_ok size1_ok free2 after_ok base_ok room_ok written =>
  cases (flight_replace_groups_effect ..).mp run' with
  | @mk _ _ _ _ _ _ _ _ _ _ room' _ _ _ count_ok' removed_ok' rest_ok' size_ok' free' rest1_ok' size1_ok' free2' after_ok' base_ok' room_ok' written' =>
  obtain ⟨_, vcount', vcount⟩ := flight_count_non_empty_total parts
  cases Library.ok_inj (vcount'.symm.trans count_ok)
  cases Library.ok_inj (count_ok.symm.trans count_ok')
  cases Library.ok_inj (removed_ok.symm.trans removed_ok')
  rw [alike.len] at rest_ok'
  cases Library.ok_inj (rest_ok.symm.trans rest_ok')
  cases Library.ok_inj (size_ok.symm.trans size_ok')
  obtain ⟨order, vremoved⟩ := Library.sub_ok_val removed_ok
  have := (Library.sub_ok_val rest_ok).2
  have := Library.add_val size_ok
  have whole : ok after_ = first + removed := by
    obtain ⟨_, again, same⟩ := Library.usize_add_ok first removed (by scalar_tac)
    rw [again]; exact congrArg ok (UScalar.eq_of_val_eq (by omega))
  obtain ⟨capacity1, inside1⟩ := freed_inside alike.cap whole (by omega) free
  obtain ⟨capacity1', _⟩ := freed_inside alike.cap' whole (by rw [alike.len]; omega) free'
  obtain ⟨rfl, alike, counted, counted'⟩ := alike.free counted counted' (by omega) free free'
  rw [alike.len] at rest1_ok'
  cases Library.ok_inj (rest1_ok.symm.trans rest1_ok')
  cases Library.ok_inj (size1_ok.symm.trans size1_ok')
  have := (Library.sub_ok_val rest1_ok).2
  have := Library.add_val size1_ok
  obtain ⟨capacity2, inside2⟩ := freed_inside alike.cap rfl inside1 free2
  obtain ⟨capacity2', _⟩ := freed_inside alike.cap' rfl (by rw [alike.len]; exact inside1) free2'
  obtain ⟨rfl, alike, counted, counted'⟩ := alike.free counted counted' (by omega) free2 free2'
  cases Library.ok_inj (after_ok.symm.trans after_ok')
  have within := Library.add_val after_ok
  obtain ⟨cap, places, result⟩ := written_groups alike.cap counted (by rwa [capacity2, capacity1]) count_ok (by omega)
    after_ok base_ok room_ok written
  obtain ⟨cap', places', result'⟩ := written_groups alike.cap' counted' (by rwa [capacity2', capacity1']) count_ok
    (by rw [alike.len]; omega) after_ok base_ok' room_ok' written'
  rw [alike.len] at base_ok'
  cases Library.ok_inj (base_ok.symm.trans base_ok')
  have vbase := (Library.sub_ok_val base_ok).2
  have vroom := (Library.sub_ok_val room_ok).2
  have vroom' := (Library.sub_ok_val room_ok').2
  have over_iff : count > room ↔ count > room' := by
    rcases alike.room with same | both
    · rw [show room' = room from UScalar.eq_of_val_eq (by rw [vroom, vroom', counted, counted', alike.places, alike.places', same])]
    · rw [← alike.places, ← alike.places', ← counted, ← counted'] at both
      exact ⟨fun over => absurd over (by scalar_tac), fun over => absurd over (by scalar_tac)⟩
  have roomed {len : Nat} (small : len ≤ base.val + count.val) : size' = size ∨ len + more ≤ size ∧ len + more ≤ size' :=
    alike.room.imp_right fun both => by omega
  rcases result with ⟨over, rfl⟩ | ⟨fits, arena, len, tail, rfl, len_ok, none_, groups⟩
  · obtain ⟨_, rfl⟩ | ⟨fits, _⟩ := result'
    · exact ⟨cap, cap', fun i here => absurd here (Nat.not_lt_zero i), by rw [alike.marks],
        places.trans alike.places, places'.trans alike.places', roomed (Nat.zero_le _)⟩
    · exact absurd (over_iff.mp over) fits
  · obtain ⟨over, _⟩ | ⟨_, arena', len', tail', rfl, len_ok', none_', groups'⟩ := result'
    · exact absurd (over_iff.mpr over) fits
    · cases Library.ok_inj (len_ok.symm.trans len_ok')
      rw [alike.groups, ← groups] at groups'
      refine ⟨cap, cap', runs_of_groups groups' rfl, ?_, places.trans alike.places,
        places'.trans alike.places', roomed (Library.add_val len_ok).le⟩
      suffices tails : tail' = tail by rw [alike.marks, tails]
      by_cases zero : len = 0#usize
      · rw [none_ zero, none_' zero, alike.marks]
      · have some_ : 0 < len.val := Nat.pos_of_ne_zero fun none_ => zero (UScalar.eq_of_val_eq none_)
        have last := runs_of_groups groups' rfl (len.val - 1) (by dsimp only; omega)
        simpa only [flightRunAt, show len.val - 1 + 1 = len.val by omega, ↓reduceIte] using last

end TcpLayerFlight
