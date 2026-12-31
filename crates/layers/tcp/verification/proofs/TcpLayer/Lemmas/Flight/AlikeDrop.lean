import TcpLayer.Effect.Flight.DropSmall
import TcpLayer.Lemmas.Flight.Alike

/-! # `drop_small` drops the same groups of alike tables with as many places -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpEffect TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerFlight

variable {E : Type _}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
  {lw : PoolProofs.Lawful eR eM} {one two one' two' : flight.Flight E}

private theorem ring_stored {runs runs' : Slice assemble.Run} {head capacity offset place : Usize}
    {group : flight.PacketRun} (hhead : head.val < capacity.val) (room : 2 * capacity.val ≤ runs.length)
    (inside : offset.val < capacity.val) (place_ok : flight.index head capacity offset = ok place)
    (store_ok : flight.store runs place group = ok runs') : runs'.length = runs.length ∧
      ringOf runs' head.val capacity.val = (ringOf runs head.val capacity.val).set offset.val group := by
  obtain ⟨_, _, placed, stored, result⟩ := ring_store group hhead room inside
  cases Library.ok_inj (placed.symm.trans place_ok)
  cases Library.ok_inj (stored.symm.trans store_ok)
  exact result

/-- What `drop_small` counts is the same, and so are the groups kept and those from `at_` on. -/
private structure DropsAlike (len capacity head head' : Usize) (size size' at_ : Nat) (st st' : DropSmallState) : Prop where
  tail : st'.1 = st.1
  kept : st'.2.1 = st.2.1
  before : st'.2.2.1 = st.2.2.1
  le : st.2.1.val ≤ at_
  size : st.2.2.2.length = size
  size' : st'.2.2.2.length = size'
  same : ∀ i, i < len.val → i < st.2.1.val ∨ at_ ≤ i →
    (ringOf st'.2.2.2 head'.val capacity.val)[i]? = (ringOf st.2.2.2 head.val capacity.val)[i]?

private theorem drops_alike {head head' capacity len count first after_ : Usize} {small pending : U64} {size size' : Nat}
    (hhead : head.val < capacity.val) (hhead' : head'.val < capacity.val) (fits : len.val ≤ capacity.val)
    (room : 2 * capacity.val ≤ size) (room' : 2 * capacity.val ≤ size')
    {at_ : Usize} {st out : DropSmallState}
    (run : Loop.LoopFold len (DropSmallStep head capacity pending count first after_ small) at_ st out) :
    ∀ {st' out'}, Loop.LoopFold len (DropSmallStep head' capacity pending count first after_ small) at_ st' out' →
      DropsAlike len capacity head head' size size' at_.val st st' → at_.val ≤ len.val →
      DropsAlike len capacity head head' size size' len.val out out' := by
  induction run with
  | done over =>
    intro st' out' run' alike le
    cases run' with
    | step more => exact absurd more over
    | done => rwa [Nat.le_antisymm le (Nat.not_lt.mp over)] at alike
  | @step at_ _ _ _ _ more round next_ok _ ih =>
    intro st' out' run' alike le
    cases run' with
    | done over => exact absurd more over
    | step _ round' next_ok' rest =>
      cases Library.ok_inj (next_ok.symm.trans next_ok')
      have lt : at_.val < len.val := more
      have next := Library.add_val next_ok
      refine ih rest ?_ (by scalar_tac)
      obtain ⟨tail, kept, before, kept_le, long, long', same⟩ := alike
      have load_same {place place' : Usize} {groups groups' : Slice assemble.Run} {group group' : flight.PacketRun}
          (at1 : flight.index head capacity at_ = ok place) (at2 : flight.index head' capacity at_ = ok place')
          (load1 : flight.load groups place = ok group) (load2 : flight.load groups' place' = ok group')
          (room : 2 * capacity.val ≤ groups.length) (room' : 2 * capacity.val ≤ groups'.length)
          (same : (ringOf groups' head'.val capacity.val)[at_.val]? = (ringOf groups head.val capacity.val)[at_.val]?) :
          group' = group := by
        obtain ⟨_, again1, read1⟩ := ring_load hhead room (by omega : at_.val < capacity.val)
        obtain ⟨_, again2, read2⟩ := ring_load hhead' room' (by omega : at_.val < capacity.val)
        cases Library.ok_inj (again1.symm.trans at1); cases Library.ok_inj (again2.symm.trans at2)
        rw [List.getElem?_eq_getElem (by simp; omega), List.getElem?_eq_getElem (by simp; omega)] at same
        rw [← Library.ok_inj (read1.symm.trans load1), ← Library.ok_inj (read2.symm.trans load2)]
        exact Option.some.inj same
      cases round with
      | drop place_ok load_ok gone_ok drops before_ok =>
        cases round' with
        | drop place_ok' load_ok' gone_ok' drops' before_ok' =>
          dsimp only at tail kept before kept_le long long' same
          subst tail kept before
          cases Library.ok_inj (before_ok.symm.trans before_ok')
          exact ⟨rfl, rfl, rfl, by dsimp only; scalar_tac, long, long', fun i inside where_ =>
            same i inside (where_.imp_right fun later => by scalar_tac)⟩
        | keep place_ok' load_ok' gone_ok' stays' =>
          dsimp only at tail kept before kept_le long long' same
          subst tail kept before
          cases load_same place_ok place_ok' load_ok load_ok' (by omega) (by omega) (same _ lt (.inr le_rfl))
          cases Library.ok_inj (gone_ok.symm.trans gone_ok')
          exact nomatch drops.symm.trans stays'
      | keep place_ok load_ok gone_ok stays dest_ok store_ok kept_ok =>
        cases round' with
        | drop place_ok' load_ok' gone_ok' drops' before_ok' =>
          dsimp only at tail kept before kept_le long long' same
          subst tail kept before
          cases load_same place_ok place_ok' load_ok load_ok' (by omega) (by omega) (same _ lt (.inr le_rfl))
          cases Library.ok_inj (gone_ok.symm.trans gone_ok')
          exact nomatch stays.symm.trans drops'
        | keep place_ok' load_ok' gone_ok' stays' dest_ok' store_ok' kept_ok' =>
          dsimp only at tail kept before kept_le long long' same
          subst tail kept before
          cases load_same place_ok place_ok' load_ok load_ok' (by omega) (by omega) (same _ lt (.inr le_rfl))
          cases Library.ok_inj (kept_ok.symm.trans kept_ok')
          have := Library.add_val kept_ok
          obtain ⟨size, ring⟩ := ring_stored hhead (by omega) (by omega) dest_ok store_ok
          obtain ⟨size', ring'⟩ := ring_stored hhead' (by omega) (by omega) dest_ok' store_ok'
          refine ⟨rfl, rfl, rfl, by dsimp only; scalar_tac, by dsimp only; omega, by dsimp only; omega, fun i inside where_ => ?_⟩
          dsimp only at where_ ⊢
          rw [ring, ring', List.getElem?_set, List.getElem?_set, ringOf_length, ringOf_length]
          split
          · rfl
          · exact same i inside (by scalar_tac)

theorem Alike.drop_small {size size' more : Nat} (alike : Alike lw size size' more one two) (counted : Counted lw one)
    (counted' : Counted lw two) (places : two.capacity = one.capacity) {count first after_ gone gone' : Usize} {small : U64}
    (run : flight.Flight.drop_small eR eM one count first after_ small = ok (gone, one'))
    (run' : flight.Flight.drop_small eR eM two count first after_ small = ok (gone', two')) :
    gone' = gone ∧ Alike lw size size' more one' two' ∧ Counted lw one' ∧ Counted lw two' ∧
      one'.capacity = one.capacity ∧ two'.capacity = two.capacity := by
  have len := alike.len
  have tail : two.tail = one.tail := by rw [alike.marks]
  have pending : two.pending_packet_end = one.pending_packet_end := by rw [alike.marks]
  have empty {f : flight.Flight E} (cap : FlightCapWf lw f) (none_ : f.arena = none) : f.len.val = 0 := by
    have := cap.cap_ok; rw [none_] at this; exact this.2.2
  have some_ {f : flight.Flight E} {last : Usize} (sub_ok : f.len - 1#usize = ok last) : 0 < f.len.val := by
    have := Library.sub_val sub_ok; scalar_tac
  cases (flight_drop_small_effect ..).mp run with
  | no_arena none_ =>
    cases (flight_drop_small_effect ..).mp run' with
    | no_arena =>
      have none_here {f : flight.Flight E} (zero : f.len.val = 0) : { f with len := 0#usize } = f := by
        rw [show 0#usize = f.len from UScalar.eq_of_val_eq zero.symm]
      have zero := empty alike.cap none_
      rw [none_here zero, none_here (len ▸ zero)]
      exact ⟨rfl, alike, counted, counted', rfl, rfl⟩
    | dropped _ _ sub_ok => have := some_ sub_ok; rw [len, empty alike.cap none_] at this; cases this
  | @dropped arena _ runs1 runs2 back lastOff _ kept _ last found lent sub_ok last_ok spill_ok rounds =>
  cases (flight_drop_small_effect ..).mp run' with
  | no_arena none_ => have := some_ sub_ok; rw [← len, empty alike.cap' none_] at this; cases this
  | @dropped arena' _ runs1' runs2' back' _ _ kept' _ last' found' lent' sub_ok' last_ok' spill_ok' rounds' =>
  obtain ⟨_, is_some, half, _, hhead, fits⟩ := alike.cap.arena_of_pos (some_ sub_ok)
  obtain ⟨_, is_some', half', _, hhead', fits'⟩ := alike.cap'.arena_of_pos (some_ sub_ok')
  cases Option.some.inj (found.symm.trans is_some)
  cases Option.some.inj (found'.symm.trans is_some')
  obtain ⟨_, lent1, view⟩ := lw.as_mut arena
  obtain ⟨_, lent2, view'⟩ := lw.as_mut arena'
  cases Library.ok_inj (lent1.symm.trans lent)
  cases Library.ok_inj (lent2.symm.trans lent')
  rw [places] at last_ok' rounds' hhead' half' fits'
  rw [len] at sub_ok' rounds' fits'
  rw [tail] at spill_ok' rounds'
  rw [pending] at rounds'
  cases Library.ok_inj (sub_ok.symm.trans sub_ok')
  have last_at : lastOff.val + 1 = one.len.val := by have := Library.sub_val sub_ok; scalar_tac
  obtain ⟨size, ring⟩ := ring_stored hhead (by omega) (by omega) last_ok spill_ok
  obtain ⟨size', ring'⟩ := ring_stored hhead' (by omega) (by omega) last_ok' spill_ok'
  have start : DropsAlike one.len one.capacity one.head two.head (lw.view arena).length (lw.view arena').length (0#usize).val (one.tail, 0#usize, 0#usize, runs1)
      (one.tail, 0#usize, 0#usize, runs1') := by
    refine ⟨rfl, rfl, rfl, le_rfl, size, size', fun i inside _ => ?_⟩
    have groups := alike.groups
    rw [flightGroups_spilled is_some fits, flightGroups_spilled is_some' (by rw [len, places]; exact fits'), len, places,
      tail, ← last_at, Nat.add_sub_cancel, ← ring, ← ring'] at groups
    have at_i := congrArg (·[i]?) groups
    simpa only [List.getElem?_take, show i < lastOff.val + 1 by omega, ↓reduceIte] using at_i
  obtain ⟨tails, kepts, befores, kept_le, long, long', same⟩ := drops_alike hhead hhead' fits (by omega) (by omega) rounds rounds' start (Nat.zero_le _)
  dsimp only at tails kepts befores kept_le long long' same
  subst tails kepts befores
  have now : one.capacity.val = (lw.view (back runs2)).length / 2 := by rw [view _ long, long]; exact half
  have now' : two.capacity.val = (lw.view (back' runs2')).length / 2 := by rw [view' _ long', long', places]; exact half'
  refine ⟨rfl, ⟨.of_room rfl now hhead (by dsimp only; omega), .of_room rfl now' (by dsimp only; rwa [places])
      (by dsimp only; rw [places]; omega), fun i here => ?_, by rw [alike.marks],
    now.symm.trans (counted.trans alike.places), now'.symm.trans (counted'.trans alike.places'),
    .inl (by rw [← alike.places, ← alike.places', ← counted, ← counted', places])⟩, now, now', rfl, rfl⟩
  dsimp only at here
  have ring_at := same i (by omega) (.inl here)
  rw [List.getElem?_eq_getElem (by simp; omega), List.getElem?_eq_getElem (by simp; omega), ringOf_getElem,
    ringOf_getElem] at ring_at
  simp only [flightRunAt, view _ long, view' _ long', places, Option.some.inj ring_at]

end TcpLayerFlight
