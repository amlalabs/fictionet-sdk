import FictionetEngineDns

/-! # `responder::udp::own`, the one place proofs read it

`own local addresses` walks the server's addresses from the first and
answers whether one of them is `local`'s address (`Address::is_of`). `Own`
is that walk from a position; `own_effect` is the only proof that reads the
loop. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace DnsEffect.Responder.Udp

private theorem bind_eq_ok {α β : Type} {m : Result α} {f : α → Result β} {y : β} :
    Aeneas.Std.bind m f = ok y ↔ ∃ x, m = ok x ∧ f x = ok y := by
  constructor
  · intro h
    cases hm : m with
    | ret x => rw [hm, bind_ok] at h; exact ⟨x, rfl, h⟩
    | vis e k =>
      rw [hm, bind_vis] at h
      have h1 : (ok y : Result β) ⦃ fun _ => True ⦄ := by simp
      rw [← h] at h1; simp at h1
    | div =>
      rw [hm, bind_div] at h
      have h1 : (ok y : Result β) ⦃ fun _ => True ⦄ := by simp
      rw [← h] at h1; simp at h1
  · rintro ⟨x, hm, hf⟩
    rw [hm, bind_ok, hf]
private theorem ok_of_spec {α : Type _} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ v, m = ok v ∧ P v := by
  cases m <;> simp_all
private theorem add_iff (a b r : Std.Usize) : a + b = ok r ↔ r.val = a.val + b.val := by
  constructor
  · intro e
    have h := UScalar.add_equiv a b
    rw [e] at h
    simp at h
    exact h.2.1
  · intro e
    obtain ⟨z, hz, hzv⟩ := ok_of_spec (UScalar.add_spec (x := a) (y := b) (by scalar_tac))
    rw [hz, UScalar.eq_of_val_eq (show z.val = r.val by omega)]
private theorem index_iff {α : Type} (x : Slice α) (here : Std.Usize) (t : α) :
    Slice.index_usize x here = ok t ↔ x.val[here.val]? = some t := by
  unfold Slice.index_usize
  simp only [Slice.getElem?_Usize_eq]
  cases x.val[here.val]? with
  | none =>
    simp only [reduceCtorEq, iff_false]
    intro h
    have h1 : (ok t : Result α) ⦃ fun _ => True ⦄ := by simp
    rw [← h] at h1; simp at h1
  | some v => simp only [ok.injEq, Option.some.injEq]

/-- The walk of `own` from `at_` to its answer. -/
inductive Own (local_ : Endpoint) (addresses : Slice Address) : Std.Usize → Bool → Prop
  /-- Past the last address: not one of the server's. -/
  | none {at_ : Std.Usize} (out : addresses.length ≤ at_.val) : Own local_ addresses at_ false
  /-- The address at `at_` is `local`'s. -/
  | found {at_ : Std.Usize} {a : Address} (read : addresses.val[at_.val]? = some a)
      (holds : Address.is_of a local_ = ok true) : Own local_ addresses at_ true
  /-- The address at `at_` is not `local`'s: the walk goes on at the next. -/
  | next {at_ next : Std.Usize} {a : Address} {r : Bool} (read : addresses.val[at_.val]? = some a)
      (other : Address.is_of a local_ = ok false) (step : next.val = at_.val + 1)
      (rest : Own local_ addresses next r) : Own local_ addresses at_ r

private theorem loop_iff (local_ : Endpoint) (addresses : Slice Address) :
    ∀ (n : Nat) (at_ : Std.Usize), addresses.length - at_.val = n →
      ∀ r, responder.udp.own_loop local_ addresses at_ = ok r ↔ Own local_ addresses at_ r := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro at_ hn r
  unfold responder.udp.own_loop
  by_cases hlt : at_ < Slice.len addresses
  · have hl : at_.val < addresses.val.length := by scalar_tac
    have hidx : Slice.index_usize addresses at_ = ok (addresses.val[at_.val]'hl) :=
      (index_iff addresses at_ _).mpr (List.getElem?_eq_getElem hl)
    simp only [hlt, ↓reduceIte, hidx, bind_ok]
    constructor
    · intro e
      obtain ⟨b, hb, e⟩ := bind_eq_ok.mp e
      cases b with
      | true =>
        simp only [↓reduceIte, ok.injEq] at e
        subst e
        exact .found (List.getElem?_eq_getElem hl) hb
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at e
        obtain ⟨next, hnext, e⟩ := bind_eq_ok.mp e
        have hv : next.val = at_.val + 1 := by
          have := (add_iff _ _ _).mp hnext; simpa using this
        exact .next (List.getElem?_eq_getElem hl) hb hv
          ((ih (addresses.length - next.val) (by scalar_tac) next rfl r).mp e)
    · intro w
      cases w with
      | none out => exact absurd out (by scalar_tac)
      | found read holds =>
        rw [List.getElem?_eq_getElem hl, Option.some.injEq] at read
        subst read
        rw [holds, bind_ok]
        rfl
      | @next _ next a _ read other step rest =>
        rw [List.getElem?_eq_getElem hl, Option.some.injEq] at read
        subst read
        rw [other, bind_ok]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [(add_iff _ _ _).mpr (by rw [step]; rfl), bind_ok]
        exact (ih (addresses.length - next.val) (by scalar_tac) next rfl r).mpr rest
  · simp only [hlt, ↓reduceIte, ok.injEq]
    have hout : addresses.length ≤ at_.val := by scalar_tac
    constructor
    · intro e; subst e; exact .none hout
    · intro w
      cases w with
      | none _ => rfl
      | found read _ =>
        have := (List.getElem?_eq_some_iff.mp read).1; scalar_tac
      | next read _ _ _ =>
        have := (List.getElem?_eq_some_iff.mp read).1; scalar_tac

/-- The effect lemma of `udp::own`: its answer is the walk's from the first address. -/
theorem own_effect (local_ : Endpoint) (addresses : Slice Address) (b : Bool) :
    responder.udp.own local_ addresses = ok b ↔ Own local_ addresses 0#usize b :=
  loop_iff local_ addresses _ 0#usize rfl b

end DnsEffect.Responder.Udp
