module

public import ByteStreamProofs.Lemmas.Buffers
public import FictionetCore
public import FictionetInterfaceByteStream

/-! Small facts the socket effect lemmas share: taking apart a `bind` whose
result is `ok` (for one value and for tuples), `if` on a known condition, and
`Usize` subtraction by one. -/

@[expose] public section

open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace SocketEffect

theorem bind_eq_ok_elim {α β : Type} {m : Result α} {f : α → Result β} {b : β}
    (h : (m >>= f) = ok b) : ∃ a, m = ok a ∧ f a = ok b := by
  cases m
  · rename_i a; exact ⟨a, rfl, by simpa only [bind_tc_ok] using h⟩
  · simp_all
  · simp_all

theorem bind_prod_eq_ok_elim {α₁ α₂ β : Type} {m : Result (α₁ × α₂)}
    {f : α₁ → α₂ → Result β} {b : β}
    (h : (do let (a, c) ← m; f a c) = ok b) :
    ∃ p, m = ok p ∧ f p.1 p.2 = ok b := by
  obtain ⟨⟨a, c⟩, hm, hf⟩ := bind_eq_ok_elim h
  exact ⟨(a, c), hm, hf⟩

theorem bind_prod3_eq_ok_elim {α₁ α₂ α₃ β : Type} {m : Result (α₁ × α₂ × α₃)}
    {f : α₁ → α₂ → α₃ → Result β} {b : β}
    (h : (do let (a, c, d) ← m; f a c d) = ok b) :
    ∃ p, m = ok p ∧ f p.1 p.2.1 p.2.2 = ok b := by
  obtain ⟨⟨a, c, d⟩, hm, hf⟩ := bind_eq_ok_elim h
  exact ⟨(a, c, d), hm, hf⟩

theorem bind_prod4_eq_ok_elim {α₁ α₂ α₃ α₄ β : Type} {m : Result (α₁ × α₂ × α₃ × α₄)}
    {f : α₁ → α₂ → α₃ → α₄ → Result β} {b : β}
    (h : (do let (a, c, d, e) ← m; f a c d e) = ok b) :
    ∃ p, m = ok p ∧ f p.1 p.2.1 p.2.2.1 p.2.2.2 = ok b := by
  obtain ⟨⟨a, c, d, e⟩, hm, hf⟩ := bind_eq_ok_elim h
  exact ⟨(a, c, d, e), hm, hf⟩

theorem bind_ok_prod {α₁ α₂ β : Type} {a : α₁} {c : α₂} {f : α₁ → α₂ → Result β} :
    (do let (x, y) ← (ok (a, c) : Result (α₁ × α₂)); f x y) = f a c := by
  rw [bind_ok]
  rfl

theorem bind_ok_prod3 {α₁ α₂ α₃ β : Type} {a : α₁} {c : α₂} {d : α₃}
    {f : α₁ → α₂ → α₃ → Result β} :
    (do let (x, y, z) ← (ok (a, c, d) : Result (α₁ × α₂ × α₃)); f x y z) = f a c d := by
  rw [bind_ok]
  rfl

theorem bind_ok_prod4 {α₁ α₂ α₃ α₄ β : Type} {a : α₁} {c : α₂} {d : α₃} {e : α₄}
    {f : α₁ → α₂ → α₃ → α₄ → Result β} :
    (do let (x, y, z, w) ← (ok (a, c, d, e) : Result (α₁ × α₂ × α₃ × α₄)); f x y z w) =
      f a c d e := by
  rw [bind_ok]
  rfl

theorem ite_t {p : Prop} [Decidable p] {α : Type} {a b : α} (h : p) :
    (if p then a else b) = a := by
  split
  · rfl
  · exact absurd h ‹_›

theorem ite_f {p : Prop} [Decidable p] {α : Type} {a b : α} (h : ¬ p) :
    (if p then a else b) = b := by
  split
  · exact absurd ‹_› h
  · rfl

theorem decide_not_bool (b : Bool) : decide (¬ b = true) = !b := by
  cases b <;> rfl

theorem ok_of_spec {α : Type} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ v, m = ok v ∧ P v := by
  cases m <;> simp_all

theorem usize_sub_one_val {rem rem1 : Usize} {k : Nat}
    (hrem : rem.val = k + 1) (hsub : rem - 1#usize = ok rem1) : rem1.val = k := by
  have h1 : (1#usize).val = 1 := rfl
  obtain ⟨r0, hr0, hrv⟩ := ok_of_spec (Usize.sub_spec (x := rem) (y := 1#usize) (by omega))
  rw [hsub] at hr0
  have heq := ok.injEq.mp hr0
  subst heq
  have := hrv.1
  omega

end SocketEffect
