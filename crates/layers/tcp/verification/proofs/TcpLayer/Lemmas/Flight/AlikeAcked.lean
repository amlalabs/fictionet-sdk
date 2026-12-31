import TcpLayer.Effect.Flight.DiscardAckedGroups
import TcpLayer.Lemmas.Flight.Alike
import TcpLayer.Lemmas.Flight.Mutate

/-! # Acknowledged groups leave alike tables alike -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpEffect TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerFlight

variable {E : Type _}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
  {lw : PoolProofs.Lawful eR eM} {one two one' two' : flight.Flight E}

/-- `left` groups stay of those of `f`: the first that `una` does not acknowledge, and all after it, but always one. -/
private structure Trims (lw : PoolProofs.Lawful eR eM) (f : flight.Flight E) (una : U64) (left : Nat) : Prop where
  some_ : 0 < left
  le : left ≤ f.len.val
  acked : ∀ i, i < f.len.val - left → (flightRunAt lw f i).end ≤ una
  live : 1 < left → ¬ (flightRunAt lw f (f.len.val - left)).end ≤ una

private theorem Trims.least {f : flight.Flight E} {una : U64} {left left' : Nat} (first : Trims lw f una left)
    (second : Trims lw f una left') : left ≤ left' := by
  by_contra more
  have := first.some_; have := second.some_; have := first.le
  exact first.live (by omega) (second.acked _ (by omega))

/-- What `discard_acked_groups` leaves is told by the groups. -/
private theorem discard_trims {f f' : flight.Flight E} {una : U64} (cap : FlightCapWf lw f) (some_ : 0 < f.len.val)
    (live : ¬ f.tail.end ≤ una) (run : flight.Flight.discard_acked_groups eR eM f una = ok f') :
    ∃ head len, f' = { f with head, len } ∧ FlightCapWf lw f' ∧ Trims lw f una len.val ∧
      ∀ i, i < len.val → flightRunAt lw f' i = flightRunAt lw f (f.len.val - len.val + i) := by
  obtain ⟨arena, is_some, half, _, hhead, fits⟩ := cap.arena_of_pos some_
  cases (flight_discard_acked_groups_effect eR eM f una f').mp run with
  | clear acked => exact absurd acked live
  | no_arena _ none_ => rw [none_] at is_some; cases is_some
  | @trim _ groups head len _ found read loop_run =>
    cases Option.some.inj (is_some.symm.trans found)
    cases Library.ok_inj ((lw.as_ref arena).symm.trans read)
    suffices trims : Trims lw f una len.val ∧ head.val = (f.head.val + (f.len.val - len.val)) % f.capacity.val by
      have := trims.1.le
      refine ⟨head, len, rfl, .of_room is_some half (trims.2 ▸ Nat.mod_lt _ (by omega)) (by dsimp only; omega), trims.1,
        fun i here => ?_⟩
      by_cases last : i + 1 = len.val
      · simp only [flightRunAt, last, ↓reduceIte, show f.len.val - len.val + i + 1 = f.len.val by omega]
      · simp only [flightRunAt, last, ↓reduceIte, show ¬ f.len.val - len.val + (i + 1) = f.len.val by omega, is_some,
          trims.2, Nat.mod_add_mod, Nat.add_assoc]
    suffices go : ∀ p q, Loop.LoopWhile (DiscardAckedStep f.capacity una (lw.view arena))
        (DiscardAckedDone una (lw.view arena)) p q → 0 < p.2.val → p.2.val ≤ f.len.val →
        p.1.val = (f.head.val + (f.len.val - p.2.val)) % f.capacity.val →
        (∀ i, i < f.len.val - p.2.val → (flightRunAt lw f i).end ≤ una) →
        Trims lw f una q.2.val ∧ q.1.val = (f.head.val + (f.len.val - q.2.val)) % f.capacity.val from
      go _ _ loop_run some_ le_rfl (by simp [Nat.mod_eq_of_lt hhead]) (fun i none_ => by simp at none_)
    clear loop_run
    intro p q run
    have here {at_ left : Usize} {group : flight.PacketRun} (more : left > 1#usize) (le : left.val ≤ f.len.val)
        (place : at_.val = (f.head.val + (f.len.val - left.val)) % f.capacity.val)
        (load_ok : flight.load (lw.view arena) at_ = ok group) :
        flightRunAt lw f (f.len.val - left.val) = group := by
      have : 1 < left.val := more
      rw [((flight_load_effect _ _ _).mp load_ok).2, flightRunAt, ite_eq_right (by omega), is_some, place]
    induction run with
    | done ended =>
      intro some_ le place acked
      cases ended with
      | le_one le_one => exact ⟨⟨some_, le, acked, fun more => absurd more le_one⟩, place⟩
      | unacked more load_ok live => exact ⟨⟨some_, le, acked, fun _ => by rwa [here more le place load_ok]⟩, place⟩
    | step round _ ih =>
      intro some_ le place acked
      cases round with
      | @pop at_ left at' left' _ more load_ok gone next_head_ok next_len_ok =>
        have two : 1 < left.val := more
        have less : left'.val + 1 = left.val := by have := Library.sub_val next_len_ok; scalar_tac
        have : at_.val < f.capacity.val := place ▸ Nat.mod_lt _ (by omega)
        obtain ⟨_, again, next, _⟩ := flight_index_total at_ f.capacity 1#usize this (by scalar_tac)
        cases Library.ok_inj (again.symm.trans next_head_ok)
        refine ih (by dsimp only; omega) (by dsimp only at le ⊢; omega) ?_ fun i below => ?_
        · dsimp only at place ⊢
          rw [next, place, Nat.mod_add_mod]
          congr 1; scalar_tac
        · by_cases last : i = f.len.val - left.val
          · rw [last, here more le place load_ok]; exact gone
          · exact acked i (by dsimp only at below ⊢; omega)

private theorem discard_none {f f' : flight.Flight E} {una : U64} (none_ : f.len.val = 0)
    (live : ¬ f.tail.end ≤ una) (run : flight.Flight.discard_acked_groups eR eM f una = ok f') : f' = f := by
  cases (flight_discard_acked_groups_effect eR eM f una f').mp run with
  | clear acked => exact absurd acked live
  | no_arena => rfl
  | trim _ _ _ loop_run =>
    cases loop_run with
    | done ended => cases ended <;> rfl
    | step round _ => cases round with | pop more => exact absurd more (by scalar_tac)

theorem Alike.clear_groups {size size' more : Nat} (alike : Alike lw size size' more one two)
    (run : flight.Flight.clear_groups one = ok one') (run' : flight.Flight.clear_groups two = ok two') :
    Alike lw size size' more one' two' := by
  rw [flight_clear_groups_eq] at run run'
  obtain rfl := Library.ok_inj run
  obtain rfl := Library.ok_inj run'
  exact ⟨alike.cap.of_clear_groups, alike.cap'.of_clear_groups, fun i here => absurd here (Nat.not_lt_zero i),
    by rw [alike.marks], alike.places, alike.places', alike.room.imp_right fun both =>
      ⟨(Nat.add_le_add_right (Nat.zero_le _) _).trans both.1, (Nat.add_le_add_right (Nat.zero_le _) _).trans both.2⟩⟩

theorem Alike.discard {size size' more : Nat} (alike : Alike lw size size' more one two) {una : U64}
    (run : flight.Flight.discard_acked_groups eR eM one una = ok one')
    (run' : flight.Flight.discard_acked_groups eR eM two una = ok two') : Alike lw size size' more one' two' := by
  have tail : two.tail = one.tail := by rw [alike.marks]
  have len : two.len.val = one.len.val := by rw [alike.len]
  by_cases acked : one.tail.end ≤ una
  · rw [(flight_discard_acked_groups_effect ..).mpr (.clear acked (flight_clear_groups_eq _))] at run
    rw [(flight_discard_acked_groups_effect ..).mpr (.clear (tail ▸ acked) (flight_clear_groups_eq _))] at run'
    exact alike.clear_groups ((flight_clear_groups_eq _).trans run) ((flight_clear_groups_eq _).trans run')
  · by_cases none_ : one.len.val = 0
    · rw [discard_none none_ acked run, discard_none (len.trans none_) (tail ▸ acked) run']
      exact alike
    · obtain ⟨_, left, rfl, cap, trims, runs⟩ := discard_trims alike.cap (Nat.pos_of_ne_zero none_) acked run
      obtain ⟨_, left', rfl, cap', trims', runs'⟩ := discard_trims alike.cap' (by omega) (tail ▸ acked) run'
      have back : Trims lw one una left'.val := by
        have := trims'.some_; have := trims'.le
        refine ⟨trims'.some_, by omega, fun i below => ?_, fun more => ?_⟩
        · rw [← alike.runs i (by omega)]; exact trims'.acked i (by omega)
        · rw [← alike.runs _ (by omega), ← len]; exact trims'.live more
      obtain rfl := UScalar.eq_of_val_eq (Nat.le_antisymm (back.least trims) (trims.least back))
      have := trims.le
      refine ⟨cap, cap', fun i here => ?_, by rw [alike.marks], alike.places, alike.places',
        alike.room.imp_right fun both => ?_⟩
      · rw [runs i here, runs' i here, len, alike.runs _ (by dsimp only at here; omega)]
      · dsimp only; omega

end TcpLayerFlight
