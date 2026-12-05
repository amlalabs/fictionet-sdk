import FictionetEngineDns

/-! # `responder::udp::same_family`, the one place proofs read it

`same_family local addresses` walks the server's addresses from the first
and answers the first of `local`'s family (`wide`), if any. `SameFamily` is
that walk from a position; `same_family_effect` is the only proof that reads
the loop. -/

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

/-- The walk of `same_family` from `at_` to its answer. -/
inductive SameFamily (addresses : Slice Address) (wide : Bool) :
    Std.Usize → Option Address → Prop
  /-- Past the last address: none of the family. -/
  | none {at_ : Std.Usize} (out : addresses.length ≤ at_.val) : SameFamily addresses wide at_ none
  /-- The address at `at_` is of the family. -/
  | found {at_ : Std.Usize} {a : Address} (read : addresses.val[at_.val]? = some a)
      (same : a.wide = wide) : SameFamily addresses wide at_ (some a)
  /-- The address at `at_` is not: the walk goes on at the next. -/
  | next {at_ next : Std.Usize} {a : Address} {r : Option Address}
      (read : addresses.val[at_.val]? = some a) (other : a.wide ≠ wide)
      (step : next.val = at_.val + 1) (rest : SameFamily addresses wide next r) :
      SameFamily addresses wide at_ r

private theorem loop_iff (addresses : Slice Address) (wide : Bool) :
    ∀ (n : Nat) (at_ : Std.Usize), addresses.length - at_.val = n →
      ∀ r, responder.udp.same_family_loop addresses wide at_ = ok r ↔
        SameFamily addresses wide at_ r := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro at_ hn r
  unfold responder.udp.same_family_loop
  by_cases hlt : at_ < Slice.len addresses
  · have hl : at_.val < addresses.val.length := by scalar_tac
    have hidx : Slice.index_usize addresses at_ = ok (addresses.val[at_.val]'hl) :=
      (index_iff addresses at_ _).mpr (List.getElem?_eq_getElem hl)
    simp only [hlt, ↓reduceIte, hidx, bind_ok]
    by_cases hw : (addresses.val[at_.val]'hl).wide = wide
    · simp only [hw, ↓reduceIte, ok.injEq]
      constructor
      · intro e; subst e; exact .found (List.getElem?_eq_getElem hl) hw
      · intro w
        cases w with
        | none out => exact absurd out (by scalar_tac)
        | found read _ =>
          rw [List.getElem?_eq_getElem hl, Option.some.injEq] at read
          rw [read]
        | next read other _ _ =>
          rw [List.getElem?_eq_getElem hl, Option.some.injEq] at read
          subst read
          exact absurd hw other
    · simp only [hw, ↓reduceIte]
      constructor
      · intro e
        obtain ⟨next, hnext, e⟩ := bind_eq_ok.mp e
        have hv : next.val = at_.val + 1 := by
          have := (add_iff _ _ _).mp hnext; simpa using this
        exact .next (List.getElem?_eq_getElem hl) hw hv
          ((ih (addresses.length - next.val) (by scalar_tac) next rfl r).mp e)
      · intro w
        cases w with
        | none out => exact absurd out (by scalar_tac)
        | found read same =>
          rw [List.getElem?_eq_getElem hl, Option.some.injEq] at read
          subst read
          exact absurd same hw
        | @next _ next a _ read other step rest =>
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

/-- The effect lemma of `udp::same_family`: its answer is the walk's from the
first address, for `local`'s family. -/
theorem same_family_effect (local_ : Endpoint) (addresses : Slice Address) (o : Option Address) :
    responder.udp.same_family local_ addresses = ok o ↔
      SameFamily addresses local_.wide 0#usize o :=
  loop_iff addresses local_.wide _ 0#usize rfl o

end DnsEffect.Responder.Udp
