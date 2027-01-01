import CoreProofs.Lemmas.CountedBound

/-! # Work for the octets that a call takes

The reader's calls answer how many octets they took. Such a call may take `each` steps for an octet, and `base` steps more. -/

open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace Counted

theorem saturating_add_ok {a b c : Usize} (run : Std.lift (core.num.Usize.saturating_add a b) = ok c) : c.val = min Usize.max (a.val + b.val) := by
  simp only [Std.lift, ok.injEq] at run
  rw [← run, core.num.Usize.saturating_add_val_eq, UScalar.max_USize_eq]

theorem min_ok {a b c : Usize} (run : Std.lift (core.cmp.impls.OrdUsize.min a b) = ok c) : c.val = min a.val b.val := by
  simp only [Std.lift, ok.injEq, core.cmp.impls.OrdUsize.min] at run
  subst run
  split <;> scalar_tac

theorem get_ok {bytes : Slice U8} {i : Usize} {byte : U8}
    (run : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice U8) bytes i = ok (some byte)) : i.val < bytes.len.val := by
  simp only [core.slice.Slice.get, Slice.getElem?_Usize_eq, ok.injEq] at run
  simpa using (List.getElem?_eq_some_iff.mp run).1

theorem get_to_ok {bytes part : Slice U8} {stop : Usize}
    (run : core.slice.Slice.get (core.slice.index.SliceIndexRangeToUsizeSlice U8) bytes { «end» := stop } = ok (some part)) :
    stop.val ≤ bytes.len.val ∧ part.len.val = stop.val := by
  simp only [core.slice.Slice.get, core.slice.index.SliceIndexRangeToUsizeSlice.get] at run
  split at run <;> simp only [ok.injEq, Option.some.injEq, reduceCtorEq] at run
  subst run
  simp_all

theorem get_from_ok {bytes rest : Slice U8} {start : Usize}
    (run : core.slice.Slice.get (core.slice.index.SliceIndexRangeFromUsizeSlice U8) bytes { start } = ok (some rest)) :
    start.val ≤ bytes.len.val ∧ rest.len.val = bytes.len.val - start.val := by
  simp only [core.slice.Slice.get, core.slice.index.SliceIndexRangeFromUsizeSlice.get] at run
  split at run <;> simp only [ok.injEq, Option.some.injEq, reduceCtorEq] at run
  subst run
  simp_all

variable {α β : Type} {each base more start stop : Nat}

/-- `t` starts with `start` octets taken and ends with at most `stop`. -/
def Takes (each base start stop : Nat) (t : C (Usize × β)) : Prop :=
  ∀ taken rest c, t.run = ok ((taken, rest), c) → start ≤ taken.val ∧ taken.val ≤ stop ∧ c ≤ each * (taken.val - start) + base

theorem Takes.pure {taken : Usize} {rest : β} (from' : start ≤ taken.val) (to' : taken.val ≤ stop) :
    Takes each base start stop (C.pure (taken, rest)) := by
  intro _ _ _ run
  obtain ⟨same, rfl⟩ := run_pure_value_ok run
  cases same
  exact ⟨from', to', Nat.zero_le _⟩

/-- A part that takes no octets. -/
theorem Takes.after {t : C α} {k : α → C (Usize × β)} (work : Bounded t more) (le : more ≤ base)
    (rest : ∀ a c, t.run = ok (a, c) → Takes each (base - more) start stop (k a)) : Takes each base start stop (C.bind t k) := by
  intro taken _ _ run
  obtain ⟨_, _, _, first, then', rfl⟩ := run_bind_inv_explicit run
  rw [Bounded] at work
  have := work _ _ first
  have := rest _ _ first _ _ _ then'
  omega

theorem Takes.lift {x : Result α} {k : α → C (Usize × β)} (rest : ∀ a, x = ok a → Takes each base start stop (k a)) :
    Takes each base start stop (C.bind (Counted.lift x) k) :=
  .after (.lift x) (Nat.zero_le _) fun _ _ run => rest _ (run_lift_ok run)

/-- Where there is an octet left, what comes next has that octet's steps too, as long as it takes it. -/
theorem Takes.octet {bytes : Slice U8} {at' : Usize} {k : Option U8 → C (Usize × β)} (none' : Takes each base at'.val stop (k none))
    (some' : ∀ byte, at'.val < bytes.len.val → Takes each (base + each) (at'.val + 1) stop (k (some byte))) :
    Takes each base at'.val stop (C.bind (Counted.lift (core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice U8) bytes at')) k) := by
  refine .lift fun found run => ?_
  cases found with
  | none => exact none'
  | some byte =>
    intro _ _ _ run'
    obtain ⟨from', to', work⟩ := some' byte (get_ok run) _ _ _ run'
    refine ⟨by omega, to', work.trans ?_⟩
    rw [← Nat.sub_add_sub_cancel from' (Nat.le_succ _), Nat.mul_add, Nat.add_sub_cancel_left, Nat.mul_one]
    omega

theorem Takes.mono {t : C (Usize × β)} {before base' : Nat} (takes : Takes each base start stop t) (le : before ≤ start) (more : base ≤ base') :
    Takes each base' before stop t := by
  intro taken _ _ run
  obtain ⟨from', to', work⟩ := takes _ _ _ run
  exact ⟨le.trans from', to', work.trans (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left le _)) more)⟩

/-- A part that takes octets, and then the rest. -/
theorem Takes.bind {t : C (Usize × α)} {k : Usize × α → C (Usize × β)} {middle : Nat} (first : Takes each more start middle t) (le : more ≤ base)
    (rest : ∀ taken a, taken.val ≤ middle → Takes each (base - more) taken.val stop (k (taken, a))) : Takes each base start stop (C.bind t k) := by
  intro _ _ _ run
  obtain ⟨⟨taken, a⟩, _, _, ran, then', rfl⟩ := run_bind_inv_explicit run
  obtain ⟨from', to', work⟩ := first _ _ _ ran
  obtain ⟨from'', to'', work'⟩ := rest _ _ to' _ _ _ then'
  refine ⟨from'.trans from'', to'', ?_⟩
  rw [← Nat.sub_add_sub_cancel from'' from', Nat.mul_add]
  omega

theorem Takes.ite {c : Prop} [Decidable c] {a b : C (Usize × β)} (yes : c → Takes each base start stop a) (no : ¬c → Takes each base start stop b) :
    Takes each base start stop (if c then a else b) := by
  split <;> [exact yes ‹_›; exact no ‹_›]

/-- The octets that a call takes, in a caller that bounds its own steps. -/
theorem Takes.within {t : C (Usize × α)} {k : Usize × α → C β} {K : Nat} (takes : Takes each base 0 stop t) (most : each * stop + base ≤ K)
    (rest : ∀ taken a, taken.val ≤ stop → Bounded (k (taken, a)) (K - (each * taken.val + base))) : Bounded (C.bind t k) K := by
  simp only [Bounded] at *
  intro _ _ run
  obtain ⟨⟨taken, a⟩, _, _, ran, then', rfl⟩ := run_bind_inv_explicit run
  obtain ⟨-, to', work⟩ := takes _ _ _ ran
  rw [Nat.sub_zero] at work
  have := rest _ _ to' _ _ then'
  have := Nat.mul_le_mul_left each to'
  omega

/-- One step through a call that answers how many octets it took. -/
macro "takes_step" : tactic => `(tactic| first
  | (simp only [Counted.c_bind_std, Counted.c_bind_assoc, Counted.c_pure_bind_explicit, Counted.c_pure_bind_value, Counted.c_bind_ite])
  | (refine Takes.pure ?_ ?_)
  | (refine Takes.octet ?_ (fun _ _ => ?_))
  | (refine Takes.lift fun _ _ => ?_)
  | (refine Takes.ite (fun _ => ?_) (fun _ => ?_))
  | (refine Takes.bind (by apply_assumption) ?_ (fun _ _ _ => ?_))
  | (refine Takes.after (by bound_leaf) ?_ (fun _ _ _ => ?_))
  | split)

macro "takes_walk" : tactic => `(tactic| bound_walk_by takes_step)

end Counted
