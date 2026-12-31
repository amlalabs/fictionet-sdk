import TcpLayer.Lemmas.Flight.AlikeAcked
import TcpLayer.Lemmas.Flight.AlikeDrop
import TcpLayer.Lemmas.Flight.Record

/-! # A packet recorded in alike tables leaves them alike -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpEffect TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerFlight

variable {E : Type _}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
  {lw : PoolProofs.Lawful eR eM} {one two one' two' : flight.Flight E} {size size' more : Nat}

/-- Once the capacity is known the tables are as alike as before. -/
private theorem ensured {f f' : flight.Flight E} (cap : FlightCapWf lw f) (run : EnsureCapacity eR eM f f') :
    FlightCapWf lw f' ∧ Counted lw f' ∧ f' = { f with capacity := f'.capacity } ∧
      ∀ i, i < f.len.val → flightRunAt lw f' i = flightRunAt lw f i := by
  have wf := cap.cap_ok
  cases run with
  | ready not_max =>
    refine ⟨cap, ?_, rfl, fun _ _ => rfl⟩
    cases is_some : f.arena with
    | none => rw [is_some] at wf; simp only [Counted, flightPlaces, is_some, wf.1]
    | some arena =>
      rw [is_some] at wf
      simp only [Counted, flightPlaces, is_some]
      exact (wf.resolve_left fun lazy => not_max lazy.1).1
  | init is_max run =>
    cases (flight_initialize_capacity_effect eR eM f f').mp run with
    | no_arena none_ => rw [none_] at wf; rw [is_max] at wf; exact absurd wf.1 (by simp; scalar_tac)
    | @with_arena arena _ half is_some read half_ok =>
      rw [is_some] at wf
      cases Library.ok_inj ((lw.as_ref arena).symm.trans read)
      obtain ⟨_, again, halved⟩ := UScalar.div_spec (x := Slice.len (lw.view arena)) (y := 2#usize) (by decide)
      cases Library.ok_inj (again.symm.trans half_ok)
      have places : half.val = (lw.view arena).length / 2 := by simpa [Slice.len, Slice.length] using halved
      have counted : Counted lw { f with capacity := half } := by simp only [Counted, flightPlaces, is_some, places]
      rcases wf with ⟨_, head, len⟩ | ⟨known, _⟩
      · refine ⟨⟨?_⟩, counted, rfl, fun i here => by omega⟩
        simp only [is_some]
        exact .inr ⟨places, fun _ => ⟨head, len⟩, fun some_ => by omega⟩
      · obtain rfl : half = f.capacity := UScalar.eq_of_val_eq (places.trans known.symm)
        exact ⟨cap, counted, rfl, fun _ _ => rfl⟩

/-- The capacity of alike tables, once known. -/
theorem Alike.ensured (alike : Alike lw size size' more one two) (run : EnsureCapacity eR eM one one')
    (run' : EnsureCapacity eR eM two two') : Alike lw size size' more one' two' ∧ Counted lw one' ∧ Counted lw two' := by
  obtain ⟨cap, counted, same, runs⟩ := TcpLayerFlight.ensured alike.cap run
  obtain ⟨cap', counted', same', runs'⟩ := TcpLayerFlight.ensured alike.cap' run'
  have len : one'.len = one.len := by rw [same]
  have places : flightPlaces lw one' = flightPlaces lw one := by rw [same]; rfl
  have places' : flightPlaces lw two' = flightPlaces lw two := by rw [same']; rfl
  refine ⟨⟨cap, cap', fun i here => ?_, ?_, places.trans alike.places, places'.trans alike.places', len ▸ alike.room⟩, counted, counted'⟩
  · rw [len] at here
    rw [runs i here, runs' i (alike.len ▸ here), alike.runs i here]
  · rw [same, same', alike.marks]

theorem discard_counted {f f' : flight.Flight E} {una : U64} (counted : Counted lw f)
    (run : flight.Flight.discard_acked_groups eR eM f una = ok f') : Counted lw f' ∧ f'.capacity = f.capacity := by
  cases (flight_discard_acked_groups_effect eR eM f una f').mp run with
  | clear _ clear => cases Library.ok_inj ((flight_clear_groups_eq f).symm.trans clear); exact ⟨counted, rfl⟩
  | no_arena | trim => exact ⟨counted, rfl⟩

/-- One of alike tables is full when the other is. -/
private theorem Alike.full (alike : Alike lw size size' (more + 1) one two) (counted : Counted lw one) (counted' : Counted lw two)
    (full : one.len = one.capacity ∨ two.len = two.capacity) :
    two.capacity = one.capacity ∧ one.len = one.capacity ∧ two.len = two.capacity := by
  have len := alike.len
  rcases alike.room with same | both
  · have places : two.capacity = one.capacity := UScalar.eq_of_val_eq (by rw [counted, counted', alike.places, alike.places', same])
    exact ⟨places, by rcases full with full | full <;> simp_all, by rcases full with full | full <;> simp_all⟩
  · rw [← alike.places, ← alike.places', ← counted, ← counted'] at both
    rcases full with full | full
    · rw [full] at both; omega
    · rw [← full, len] at both; omega

/-- One of alike tables has no place when the other has none. -/
theorem Alike.no_place (alike : Alike lw size size' (more + 1) one two) (counted : Counted lw one)
    (counted' : Counted lw two) : one.capacity = 0#usize ↔ two.capacity = 0#usize := by
  have zero {f : flight.Flight E} (counted : Counted lw f) : f.capacity = 0#usize ↔ flightPlaces lw f = 0 := by
    rw [← counted]; exact ⟨fun h => by rw [h]; rfl, fun h => UScalar.eq_of_val_eq h⟩
  rw [zero counted, zero counted', alike.places, alike.places']
  rcases alike.room with same | both
  · rw [same]
  · omega

private theorem Alike.make_room (alike : Alike lw size size' (more + 1) one two) (counted : Counted lw one) (counted' : Counted lw two)
    {packet : flight.PacketRun} {small : U64} (run : MakeRoom eR eM one packet small one')
    (run' : MakeRoom eR eM two packet small two') :
    Alike lw size size' (more + 1) one' two' ∧ Counted lw one' ∧ Counted lw two' := by
  have full {f : flight.Flight E} (makes : makesRoom f packet small = true) : f.len = f.capacity ∧
      f.capacity ≠ 0#usize ∧ packet.packet_len > small := by
    simpa only [makesRoom, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, and_assoc] using makes
  have makes {f : flight.Flight E} (at_end : f.len = f.capacity) (some_ : f.capacity ≠ 0#usize)
      (large : packet.packet_len > small) : makesRoom f packet small = true := by
    simpa only [makesRoom, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, and_assoc] using ⟨at_end, some_, large⟩
  cases run with
  | drop drops drop_ok =>
    obtain ⟨at_end, some_, large⟩ := full drops
    obtain ⟨places, _, at_end'⟩ := alike.full counted counted' (.inl at_end)
    cases run' with
    | drop _ drop_ok' =>
      rw [alike.len] at drop_ok'
      obtain ⟨_, alike, counted, counted', _⟩ := alike.drop_small counted counted' places drop_ok drop_ok'
      exact ⟨alike, counted, counted'⟩
    | keep keeps => rw [makes at_end' (places ▸ some_) large] at keeps; cases keeps
  | keep keeps =>
    cases run' with
    | drop drops =>
      obtain ⟨at_end', some_, large⟩ := full drops
      obtain ⟨places, at_end, _⟩ := alike.full counted counted' (.inr at_end')
      rw [makes at_end (places ▸ some_) large] at keeps; cases keeps
    | keep => exact ⟨alike, counted, counted'⟩

private theorem spill_unique {f : flight.Flight E} {arena arena' : Option E} (run : SpillTail eM f arena)
    (run' : SpillTail eM f arena') : arena = arena' := by
  cases run with
  | empty none_ =>
    cases run' with
    | empty => rfl
    | no_arena some_ => exact absurd none_ some_
    | stored some_ => exact absurd none_ some_
  | no_arena some_ none_ =>
    cases run' with
    | empty zero => exact absurd zero some_
    | no_arena => rfl
    | stored _ is_some => rw [none_] at is_some; cases is_some
  | stored some_ is_some sub_ok last_ok lent store_ok =>
    cases run' with
    | empty zero => exact absurd zero some_
    | no_arena _ none_ => rw [none_] at is_some; cases is_some
    | stored _ is_some' sub_ok' last_ok' lent' store_ok' =>
      cases Option.some.inj (is_some.symm.trans is_some')
      cases Library.ok_inj (lent.symm.trans lent')
      cases Library.ok_inj (sub_ok.symm.trans sub_ok')
      cases Library.ok_inj (last_ok.symm.trans last_ok')
      cases Library.ok_inj (store_ok.symm.trans store_ok')
      rfl

/-- `packet` behind the groups of a table with a place for it. -/
private theorem appended {f : flight.Flight E} {packet : flight.PacketRun} {arena : Option E} {len : Usize}
    (cap : FlightCapWf lw f) (counted : Counted lw f) (not_full : f.len ≠ f.capacity) (spill : SpillTail eM f arena)
    (len_ok : f.len + 1#usize = ok len) : let f' := { f with arena, len, tail := packet }
    FlightCapWf lw f' ∧ flightPlaces lw f' = flightPlaces lw f ∧
      flightGroups lw f' = flightGroups lw f ++ [packet] := by
  have lt : f.len.val < f.capacity.val :=
    Nat.lt_of_le_of_ne cap.len_le_cap fun same => not_full (UScalar.eq_of_val_eq same)
  have vlen : len.val = f.len.val + 1 := by simpa using Library.add_val len_ok
  obtain ⟨arena', spill', half, hhead, groups⟩ := spill_append cap
    (fun a is_some => by simpa only [Counted, flightPlaces, is_some] using counted) lt packet vlen
  obtain rfl := spill_unique spill spill'
  exact ⟨.of_room rfl half hhead (by dsimp only; omega), half.symm.trans counted, groups⟩

theorem Alike.append (alike : Alike lw size size' (more + 1) one two) {packet : flight.PacketRun} {una : U64}
    (run : flight.Flight.append_group eR eM one packet una = ok one')
    (run' : flight.Flight.append_group eR eM two packet una = ok two') : Alike lw size size' more one' two' := by
  suffices roomed : ∀ {a a1 a2 a3 b b1 b2 b3 : flight.Flight E}, EnsureCapacity eR eM one a →
      flight.Flight.discard_acked_groups eR eM a una = ok a1 → MakeRoom eR eM a1 packet 16#u64 a2 →
      MakeRoom eR eM a2 packet 500#u64 a3 → EnsureCapacity eR eM two b →
      flight.Flight.discard_acked_groups eR eM b una = ok b1 → MakeRoom eR eM b1 packet 16#u64 b2 →
      MakeRoom eR eM b2 packet 500#u64 b3 → Alike lw size size' (more + 1) a3 b3 ∧ Counted lw a3 ∧ Counted lw b3 by
    cases (flight_append_group_effect ..).mp run with
    | full cap_step discard_ok room more_room is_full =>
      cases (flight_append_group_effect ..).mp run' with
      | full cap_step' discard_ok' room' more_room' =>
        exact (roomed cap_step discard_ok room more_room cap_step' discard_ok' room' more_room').1.weaken (by omega)
      | added cap_step' discard_ok' room' more_room' not_full =>
        obtain ⟨alike, counted, counted'⟩ := roomed cap_step discard_ok room more_room cap_step' discard_ok' room' more_room'
        exact absurd (alike.full counted counted' (.inl is_full)).2.2 not_full
    | added cap_step discard_ok room more_room not_full spill len_ok =>
      cases (flight_append_group_effect ..).mp run' with
      | full cap_step' discard_ok' room' more_room' is_full =>
        obtain ⟨alike, counted, counted'⟩ := roomed cap_step discard_ok room more_room cap_step' discard_ok' room' more_room'
        exact absurd (alike.full counted counted' (.inr is_full)).2.1 not_full
      | added cap_step' discard_ok' room' more_room' not_full' spill' len_ok' =>
        obtain ⟨alike, counted, counted'⟩ := roomed cap_step discard_ok room more_room cap_step' discard_ok' room' more_room'
        obtain ⟨cap, places, groups⟩ := appended (packet := packet) alike.cap counted not_full spill len_ok
        obtain ⟨cap', places', groups'⟩ := appended (packet := packet) alike.cap' counted' not_full' spill' len_ok'
        rw [alike.len] at len_ok'
        cases Library.ok_inj (len_ok.symm.trans len_ok')
        have := Library.add_val len_ok
        refine ⟨cap, cap', runs_of_groups (by rw [groups, groups', alike.groups]) rfl, by rw [alike.marks], places.trans alike.places,
          places'.trans alike.places', ?_⟩
        exact alike.room.imp_right fun both => by dsimp only; scalar_tac
  intro a a1 a2 a3 b b1 b2 b3 cap_step discard_ok room more_room cap_step' discard_ok' room' more_room'
  obtain ⟨alike, counted, counted'⟩ := alike.ensured cap_step cap_step'
  obtain ⟨alike, counted, counted'⟩ := (alike.discard discard_ok discard_ok').make_room (discard_counted counted discard_ok).1
    (discard_counted counted' discard_ok').1 room room'
  exact alike.make_room counted counted' more_room more_room'

theorem Alike.record (alike : Alike lw size size' (more + 1) one two) {start «end» una at_ : U64}
    (run : flight.Flight.record eR eM one start «end» una at_ = ok one')
    (run' : flight.Flight.record eR eM two start «end» una at_ = ok two') : Alike lw size size' more one' two' := by
  have tail : two.tail = one.tail := by rw [alike.marks]
  cases (flight_record_effect ..).mp run with
  | extend len_ok adjacent same_len same_time =>
    cases (flight_record_effect ..).mp run' with
    | extend =>
      refine Alike.weaken (more := more + 1) ⟨⟨alike.cap.cap_ok⟩, ⟨alike.cap'.cap_ok⟩, fun i here => ?_, ?_, alike.places, alike.places', alike.room⟩
        (Nat.le_succ _)
      · have old := alike.runs i here
        simp only [flightRunAt, alike.len, tail] at old ⊢
        by_cases last : i + 1 = one.len.val
        · simp only [last, ↓reduceIte]
        · simpa only [last, ↓reduceIte] using old
      · rw [alike.marks]
    | append len_ok' not_extend =>
      cases Library.ok_inj (len_ok.symm.trans len_ok')
      exact absurd (tail ▸ ⟨adjacent, same_len, same_time⟩) not_extend
  | append len_ok not_extend append_ok =>
    cases (flight_record_effect ..).mp run' with
    | extend len_ok' adjacent same_len same_time =>
      cases Library.ok_inj (len_ok.symm.trans len_ok')
      exact absurd (tail ▸ ⟨adjacent, same_len, same_time⟩) not_extend
    | append len_ok' _ append_ok' =>
      cases Library.ok_inj (len_ok.symm.trans len_ok')
      exact alike.append append_ok append_ok'

end TcpLayerFlight
