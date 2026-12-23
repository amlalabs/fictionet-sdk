import LinkLayer.Effect.PopOwed
import LinkLayer.Effect.MarkFree.Base

/-! # A pass over the frames owed that takes some of them off

`drop_owed_na`, `drop_owed_na_to` and `expire_anycast_owed` go over the ring of
frames owed from its first place. A frame that fails the function's test `gone` is
taken off (`Link::pop_owed`), and the one behind it is looked at in the same place;
any other stays. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link

set_option autoImplicit false

namespace LinkEffect

open LinkMarkFree (Row rowOf bind_congr')

variable {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
  (gone : Link M A N O N6 R6 D6 Ow OU → Owed → Result Bool) (size : Usize)

/-- `item` is owed `k` places behind the first frame. -/
structure OwedAt (s : Link M A N O N6 R6 D6 Ow OU) (k : Usize) (item : Owed) : Prop where
  here : k < s.owed_len
  read : ∃ place ring, ring_at s.owed_start k size = ok place ∧
    mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref s.owed = ok ring ∧ Slice.index_usize ring place = ok item

/-- `SweepOwed mem gone size s k s'`: the pass on `s` from place `k` leaves `s'`. -/
inductive SweepOwed : Link M A N O N6 R6 D6 Ow OU → Usize → Link M A N O N6 R6 D6 Ow OU → Prop
  /-- Every place was looked at. -/
  | past {s : Link M A N O N6 R6 D6 Ow OU} {k : Usize} (last : ¬ k < s.owed_len) : SweepOwed s k s
  /-- The frame stays. -/
  | keep {s s' : Link M A N O N6 R6 D6 Ow OU} {k next : Usize} {item : Owed} (at_ : OwedAt mem size s k item)
      (stays : gone s item = ok false) (step : k + 1#usize = ok next) (rest : SweepOwed s next s') :
      SweepOwed s k s'
  /-- The frame is taken off. -/
  | drop {s popped s' : Link M A N O N6 R6 D6 Ow OU} {k : Usize} {item taken : Owed} (at_ : OwedAt mem size s k item)
      (goes : gone s item = ok true) (pop : Link.pop_owed mem s k = ok (taken, popped))
      (rest : SweepOwed popped k s') : SweepOwed s k s'

/-- One round of the pass, with `loop` for the rounds after it. -/
def sweepRound (loop : Link M A N O N6 R6 D6 Ow OU → Usize → Result (Row M A N O N6 R6 D6 Ow OU))
    (s : Link M A N O N6 R6 D6 Ow OU) (k : Usize) : Result (Row M A N O N6 R6 D6 Ow OU) :=
  if k < s.owed_len then do
    let place ← ring_at s.owed_start k size
    let ring ← mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref s.owed
    let item ← Slice.index_usize ring place
    let goes ← gone s item
    if goes then do
      let (_, popped) ← Link.pop_owed mem s k
      loop popped k
    else do
      let next ← k + 1#usize
      loop s next
  else ok (rowOf s)

variable {mem gone size} {loop : Link M A N O N6 R6 D6 Ow OU → Usize → Result (Row M A N O N6 R6 D6 Ow OU)}

private theorem sweep_of_run (round : ∀ s k, loop s k = sweepRound mem gone size loop s k) :
    ∀ (n : Nat) (s : Link M A N O N6 R6 D6 Ow OU) (k : Usize) (row : Row M A N O N6 R6 D6 Ow OU),
      s.owed_len.val + (Usize.max - k.val) ≤ n → loop s k = ok row →
      ∃ s', row = rowOf s' ∧ SweepOwed mem gone size s k s' := by
  intro n
  induction n with
  | zero =>
    intro s k row room run
    have last : ¬ k < s.owed_len := by scalar_tac
    rw [round, sweepRound, ite_eq_right last] at run
    exact ⟨s, (Library.ok_inj run).symm, .past last⟩
  | succ n ih =>
    intro s k row room run
    by_cases more : k < s.owed_len
    · rw [round, sweepRound, ite_eq_left more] at run
      obtain ⟨place, ringAt, run⟩ := Library.bind_ok_inv run
      obtain ⟨ring, read, run⟩ := Library.bind_ok_inv run
      obtain ⟨item, found, run⟩ := Library.bind_ok_inv run
      have at_ : OwedAt mem size s k item := ⟨more, place, ring, ringAt, read, found⟩
      obtain ⟨goes, test, run⟩ := Library.bind_ok_inv run
      cases goes with
      | true =>
        simp only [↓reduceIte] at run
        obtain ⟨⟨taken, popped⟩, pop, run⟩ := Library.bind_ok_inv run
        have fewer := pop_owed_len mem pop
        obtain ⟨s', same, rest⟩ := ih popped k row (by omega) run
        exact ⟨s', same, .drop at_ test pop rest⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at run
        obtain ⟨next, step, run⟩ := Library.bind_ok_inv run
        have nextVal := Library.add_val step
        have one : (1#usize).val = 1 := rfl
        obtain ⟨s', same, rest⟩ := ih s next row (by scalar_tac) run
        exact ⟨s', same, .keep at_ test step rest⟩
    · rw [round, sweepRound, ite_eq_right more] at run
      exact ⟨s, (Library.ok_inj run).symm, .past more⟩

private theorem run_of_sweep (round : ∀ s k, loop s k = sweepRound mem gone size loop s k)
    {s s' : Link M A N O N6 R6 D6 Ow OU} {k : Usize} (sweep : SweepOwed mem gone size s k s') :
    loop s k = ok (rowOf s') := by
  induction sweep with
  | past last => rw [round, sweepRound, ite_eq_right last]
  | keep at_ stays step _ ih =>
    obtain ⟨more, place, ring, ringAt, read, found⟩ := at_
    rw [round, sweepRound, ite_eq_left more]
    simp only [ringAt, read, found, stays, step, Std.bind_ok, Bool.false_eq_true, ↓reduceIte, ih]
  | drop at_ goes pop _ ih =>
    obtain ⟨more, place, ring, ringAt, read, found⟩ := at_
    rw [round, sweepRound, ite_eq_left more]
    simp only [ringAt, read, found, goes, pop, Std.bind_ok, Std.uncurry_apply_pair, ↓reduceIte, ih]

/-- A translated loop whose rounds are `sweepRound` runs as `SweepOwed` says. -/
theorem sweep_effect (round : ∀ s k, loop s k = sweepRound mem gone size loop s k)
    (s s' : Link M A N O N6 R6 D6 Ow OU) (k : Usize) :
    loop s k = ok (rowOf s') ↔ SweepOwed mem gone size s k s' := by
  refine ⟨fun run => ?_, run_of_sweep round⟩
  obtain ⟨final, same, sweep⟩ := sweep_of_run round _ s k _ (le_refl _) run
  have : s' = final := by
    simp only [rowOf, Prod.mk.injEq] at same
    cases s'; cases final; simpa using same
  exact this ▸ sweep

/-- The pass changes the ring of frames owed, its start and its length alone. -/
theorem sweep_keeps_parts {s s' : Link M A N O N6 R6 D6 Ow OU} {k : Usize} (sweep : SweepOwed mem gone size s k s') :
    LinkRecord.Keeps [.owed, .owedStart, .owedLen] s s' := by
  induction sweep with
  | past _ => exact .refl _ _
  | keep _ _ _ _ ih => exact ih
  | drop _ _ pop _ ih => exact ((pop_owed_keeps_parts mem pop).trans ih).mono (by decide)

theorem sweep_frame {s s' : Link M A N O N6 R6 D6 Ow OU} {k : Usize} (sweep : SweepOwed mem gone size s k s') :
    s' = { s with owed := s'.owed, owed_start := s'.owed_start, owed_len := s'.owed_len } := by
  induction sweep with
  | past _ => rfl
  | keep _ _ _ _ ih => exact ih
  | drop _ _ pop _ ih => cases (pop_owed_effect mem _ _ _ _).mp pop <;> exact ih

/-- The pass leaves no more frames owed than there were. -/
theorem sweep_no_more {s s' : Link M A N O N6 R6 D6 Ow OU} {k : Usize} (sweep : SweepOwed mem gone size s k s') :
    s'.owed_len.val ≤ s.owed_len.val := by
  induction sweep with
  | past _ => exact le_refl _
  | keep _ _ _ _ ih => exact ih
  | drop _ _ pop _ ih =>
    cases (pop_owed_effect mem _ _ _ _).mp pop with
    | first _ _ _ _ _ count => exact ih.trans (by dsimp only; omega)
    | later _ _ _ _ _ _ count => exact ih.trans (by dsimp only; omega)

/-- The link `t` with the ring of frames owed of `s`. -/
abbrev withRing (t s : Link M A N O N6 R6 D6 Ow OU) : Link M A N O N6 R6 D6 Ow OU :=
  { t with owed := s.owed, owed_start := s.owed_start, owed_len := s.owed_len }

/-- The link `t` with the ring of frames owed in `row`. -/
def ringRow (t : Link M A N O N6 R6 D6 Ow OU) (row : Row M A N O N6 R6 D6 Ow OU) : Row M A N O N6 R6 D6 Ow OU :=
  let (_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, owed, start, len, _) := row
  rowOf { t with owed := owed, owed_start := start, owed_len := len }

/-- The pass reads the ring of frames owed alone: on two links whose rings and tests agree it does the same. -/
theorem sweep_ring (round : ∀ s k, loop s k = sweepRound mem gone size loop s k)
    (t s : Link M A N O N6 R6 D6 Ow OU) (blind : ∀ r item, gone (withRing t r) item = gone (withRing s r) item) :
    ∀ (n : Nat) (r : Link M A N O N6 R6 D6 Ow OU) (k : Usize), r.owed_len.val + (Usize.max - k.val) ≤ n →
      loop (withRing t r) k = loop (withRing s r) k >>= fun row => ok (ringRow t row) := by
  intro n
  induction n with
  | zero =>
    intro r k room
    have last : ¬ k < r.owed_len := by scalar_tac
    rw [round, round (withRing s r), sweepRound, sweepRound, ite_eq_right last, ite_eq_right last, bind_tc_eq,
      Std.bind_ok]
    rfl
  | succ n ih =>
    intro r k room
    by_cases more : k < r.owed_len
    · obtain ⟨next, step, nextVal⟩ := Library.usize_add_ok k 1#usize (by scalar_tac)
      obtain ⟨len, less, lenVal⟩ := Library.sub_ok r.owed_len 1#usize (by scalar_tac)
      have one : (1#usize).val = 1 := rfl
      have inRing : k.val < r.owed_len.val := more
      rw [round, round (withRing s r), sweepRound, sweepRound, ite_eq_left more, ite_eq_left more]
      simp only [bind_tc_eq, Std.bind_assoc]
      refine bind_congr' fun place => bind_congr' fun ring => bind_congr' fun item => ?_
      rw [blind]
      refine bind_congr' fun goes => ?_
      cases goes with
      | true =>
        simp only [↓reduceIte]
        rw [pop_owed_split mem (withRing t r) k len less, pop_owed_split mem (withRing s r) k len less]
        simp only [bind_tc_eq, Std.bind_assoc, Std.bind_ok, Std.uncurry_apply_pair]
        exact bind_congr' fun p => ih { r with owed := p.2.1, owed_start := p.2.2, owed_len := len } k
          (by dsimp only; omega)
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, step, Std.bind_ok]
        exact ih r next (by scalar_tac)
    · rw [round, round (withRing s r), sweepRound, sweepRound, ite_eq_right more, ite_eq_right more, bind_tc_eq,
        Std.bind_ok]
      rfl

end LinkEffect
