import FictionetEngineDns

/-! # `zones::skip`, the one place proofs read it

`skip x a n` steps over the first `n` labels of the name at `a`: each step
reads the length octet with `message::octet` (`0` past the end) and moves
past the label. `Skip x n here k r` is that walk from `here` with `k` labels
skipped; `skip_effect` is the only proof that reads the loop. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false

namespace DnsEffect.Zones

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

private theorem index_iff (x : Slice Std.U8) (here : Std.Usize) (t : Std.U8) :
    Slice.index_usize x here = ok t ↔ x.val[here.val]? = some t := by
  unfold Slice.index_usize
  simp only [Slice.getElem?_Usize_eq]
  cases x.val[here.val]? with
  | none =>
    simp only [reduceCtorEq, iff_false]
    intro h
    have h1 : (ok t : Result Std.U8) ⦃ fun _ => True ⦄ := by simp
    rw [← h] at h1; simp at h1
  | some v => simp only [ok.injEq, Option.some.injEq]


/-- The walk of `skip` over `n` labels from `here`, `k` already skipped. -/
inductive Skip (x : Slice Std.U8) (n : Std.Usize) : Std.Usize → Std.Usize → Std.Usize → Prop
  /-- All `n` labels skipped: the walk answers where it is. -/
  | done {here k : Std.Usize} (enough : n.val ≤ k.val) : Skip x n here k here
  /-- One more label: its length octet `tag`, and the walk goes on after it. -/
  | label {here next k k' r : Std.Usize} {tag : Std.U8} (fewer : k.val < n.val)
      (read : message.octet x here = ok tag) (skip : next.val = here.val + tag.val + 1)
      (counted : k'.val = k.val + 1) (rest : Skip x n next k' r) : Skip x n here k r

private theorem loop_iff (x : Slice Std.U8) (n : Std.Usize) :
    ∀ (m : Nat) (k : Std.Usize), n.val - k.val = m →
      ∀ here r, zones.skip_loop x n here k = ok r ↔ Skip x n here k r := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro k hm here r
  unfold zones.skip_loop
  by_cases hlt : k < n
  · simp only [hlt, ↓reduceIte]
    constructor
    · intro e
      obtain ⟨tag, htag, e⟩ := bind_eq_ok.mp e
      simp only [lift, bind_ok] at e
      obtain ⟨i2, hi2, e⟩ := bind_eq_ok.mp e
      obtain ⟨next, hnext, e⟩ := bind_eq_ok.mp e
      obtain ⟨k', hk, e⟩ := bind_eq_ok.mp e
      have hi2v := (add_iff _ _ _).mp hi2
      have hnv := (add_iff _ _ _).mp hnext
      have hkv := (add_iff _ _ _).mp hk
      have hcast : (UScalar.cast .Usize tag).val = tag.val := by scalar_tac
      exact .label (by scalar_tac) htag (by simp at hi2v; omega) (by simpa using hkv)
        ((ih (n.val - k'.val) (by simp at hkv; scalar_tac) k' rfl next r).mp e)
    · intro w
      cases w with
      | done enough => exact absurd enough (by scalar_tac)
      | @label _ next _ k' _ tag _ read skip counted rest =>
        rw [read, bind_ok]
        simp only [lift, bind_ok]
        have hcast : (UScalar.cast .Usize tag).val = tag.val := by scalar_tac
        obtain ⟨i2, hi2, hi2v⟩ := ok_of_spec (UScalar.add_spec
          (x := UScalar.cast .Usize tag) (y := 1#usize) (by scalar_tac))
        rw [bind_eq_ok]
        refine ⟨i2, hi2, ?_⟩
        rw [bind_eq_ok]
        refine ⟨next, (add_iff _ _ _).mpr (by simp at hi2v; omega), ?_⟩
        rw [bind_eq_ok]
        refine ⟨k', (add_iff _ _ _).mpr (by simpa using counted), ?_⟩
        exact (ih (n.val - k'.val) (by scalar_tac) k' rfl next r).mpr rest
  · simp only [hlt, ↓reduceIte, ok.injEq]
    have hout : n.val ≤ k.val := by scalar_tac
    constructor
    · intro e; subst e; exact .done hout
    · intro w
      cases w with
      | done _ => rfl
      | label fewer _ _ _ _ => exact absurd fewer (by omega)

/-- The effect lemma of `zones::skip`: it answers `r` exactly when the walk
over `n` labels from `a`, none skipped yet, does. -/
theorem skip_effect (x : Slice Std.U8) (a n r : Std.Usize) :
    zones.skip x a n = ok r ↔ Skip x n a 0#usize r :=
  loop_iff x n _ 0#usize rfl a r

end DnsEffect.Zones
