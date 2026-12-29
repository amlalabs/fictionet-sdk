import FictionetStack
import StackProofs.Lemmas.StackMemory

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open fictionet_stack

set_option autoImplicit false

namespace StackDifftest

/-- A bound on `max now clock` bounds the clock a call at `now` runs at: `call_time` reads `now` as at most
`u64::MAX - 1`. -/
theorem callTime_max_lt {now clock bound : Nat} (h : max now clock < bound) :
    max (min now (U64.max - 1)) clock < bound := by
  omega

abbrev StackIp (im : IpMemory) := StackEffect.StackIp im

theorem ok_of_spec {α : Type} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ v, m = ok v ∧ P v := by
  cases m <;> simp_all

theorem do_eq_ok_iff {α β : Type} (m : Result α) (f : α → Result β) (b : β) :
    (do let y ← m; f y) = ok b ↔ ∃ a, m = ok a ∧ f a = ok b := by
  cases m with
  | ret a =>
    change (do let y ← Result.ok a; f y) = ok b ↔ ∃ a', Result.ok a = ok a' ∧ f a' = ok b
    simp
  | vis e k =>
    change (do let y ← Result.vis e k; f y) = ok b ↔ ∃ a', Result.vis e k = ok a' ∧ f a' = ok b
    simp
  | div =>
    change (do let y ← Result.div; f y) = ok b ↔ ∃ a', Result.div = ok a' ∧ f a' = ok b
    simp

theorem bind_pair_ok {α β γ : Type} {m : Result (α × β)} {a : α} {b : β}
    {f : α → β → Result γ} (hm : m = ok (a, b)) :
    (do let (x, y) ← m; f x y) = f a b := by
  rw [hm, Std.bind_ok]; rfl

theorem bind_triple_ok {α β γ δ : Type} {m : Result (α × β × γ)} {a : α} {b : β} {c : γ}
    {f : α → β → γ → Result δ} (hm : m = ok (a, b, c)) :
    (do let (x, y, z) ← m; f x y z) = f a b c := by
  rw [hm, Std.bind_ok]; rfl

theorem usize_add_eq (a b c : Usize) (h : a.val + b.val = c.val) :
    a + b = ok c := by
  obtain ⟨s, hs, hsv⟩ := ok_of_spec (Usize.add_spec (x := a) (y := b) (by scalar_tac))
  rw [hs]; congr 1; scalar_tac


end StackDifftest
