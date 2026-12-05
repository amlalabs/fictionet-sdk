import DnsEngine.Effect.Responder.Store.Scan

/-! # `store::same_octets`, the one place proofs read it

`same_octets` is false for two lengths that differ; else it walks the
`alen` octets at `a` in `x` and at `b` in `y` in order and answers false at
the first pair that differs, true past the last. `same_octets_effect` states
it as `SameOctets.Run`, the walk as a `Scan` whose index steps are
`SameOctets.Differ` and `SameOctets.Same`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsEffect.Responder.Store

/-- The octets at `a + i` in `x` and `b + i` in `y` differ. -/
inductive SameOctets.Differ (x : Slice U8) (a : Usize) (y : Slice U8) (b : Usize) (i : Usize) :
    Prop
  | mk {ai bi : Usize} {p q : U8} (posA : a + i = ok ai) (atA : responder.names.octet x ai = ok p)
      (posB : b + i = ok bi) (atB : responder.names.octet y bi = ok q) (differ : (p != q) = true)

/-- The octets at `a + i` in `x` and `b + i` in `y` are the same. -/
inductive SameOctets.Same (x : Slice U8) (a : Usize) (y : Slice U8) (b : Usize) (i : Usize) : Prop
  | mk {ai bi : Usize} {p q : U8} (posA : a + i = ok ai) (atA : responder.names.octet x ai = ok p)
      (posB : b + i = ok bi) (atB : responder.names.octet y bi = ok q) (same : (p != q) ≠ true)

/-- The walk of `same_octets`'s loop over the first `alen` octets from `i`. -/
def SameOctets (x : Slice U8) (a alen : Usize) (y : Slice U8) (b : Usize) : Usize → Bool → Prop :=
  Scan alen.val (SameOctets.Same x a y b) (fun i v => v = false ∧ SameOctets.Differ x a y b i) true

/-- What `same_octets` answers: false for two lengths, else its walk. -/
inductive SameOctets.Run (x : Slice U8) (a alen : Usize) (y : Slice U8) (b blen : Usize) :
    Bool → Prop
  | lengths (differ : (alen != blen) = true) : SameOctets.Run x a alen y b blen false
  | walk {v : Bool} (same : (alen != blen) ≠ true) (walk : SameOctets x a alen y b 0#usize v) :
      SameOctets.Run x a alen y b blen v

private theorem same_octets_step (x : Slice U8) (a alen : Usize) (y : Slice U8) (b : Usize)
    (i : Usize) (v : Bool) (hi : i.val < alen.val) :
    responder.store.same_octets_loop x a alen y b i = ok v ↔
      (v = false ∧ SameOctets.Differ x a y b i) ∨
        (∃ i1 : Usize, ScanPast (SameOctets.Same x a y b) i i1 (
          responder.store.same_octets_loop x a alen y b i1 = ok v)) := by
  obtain ⟨i1, hi1, hi1v⟩ := usize_succ_lt i alen hi
  have hlt : i < alen := by scalar_tac
  rw [responder.store.same_octets_loop]
  simp only [hlt, ↓reduceIte]
  constructor
  · intro h
    obtain ⟨ai, hai, h⟩ := bind_ok_iff.mp h
    obtain ⟨p, hp, h⟩ := bind_ok_iff.mp h
    obtain ⟨bi, hbi, h⟩ := bind_ok_iff.mp h
    obtain ⟨q, hq, h⟩ := bind_ok_iff.mp h
    by_cases hd : (p != q) = true
    · rw [ite_yes hd] at h
      exact Or.inl ⟨(DnsEffect.Lib.ok_inj h).symm, SameOctets.Differ.mk hai hp hbi hq hd⟩
    · rw [ite_no hd] at h
      obtain ⟨j, hj, h⟩ := bind_ok_iff.mp h
      rw [hi1] at hj
      have hj' := DnsEffect.Lib.ok_inj hj
      subst hj'
      exact Or.inr ⟨i1, { pass := SameOctets.Same.mk hai hp hbi hq hd, succ := hi1v, rest := h }⟩
  · rintro (⟨rfl, hit⟩ | ⟨j, hpast⟩)
    · cases hit with
      | mk hai hp hbi hq hd =>
        simp only [hai, bind_ok, hp, hbi, hq, ite_yes hd]
    · have pass := hpast.pass; have hj := hpast.succ; have hf := hpast.rest
      have he : j = i1 := usize_eq (hj.trans hi1v.symm)
      subst he
      cases pass with
      | mk hai hp hbi hq hd =>
        simp only [hai, bind_ok, hp, hbi, hq, ite_no hd, hi1, hf]

private theorem same_octets_stop (x : Slice U8) (a alen : Usize) (y : Slice U8) (b : Usize)
    (i : Usize) (hi : alen.val ≤ i.val) : responder.store.same_octets_loop x a alen y b i = ok true := by
  rw [responder.store.same_octets_loop]
  have : ¬ i < alen := by simp only [UScalar.lt_equiv]; omega
  simp [this]

/-- The walk of `same_octets`'s loop from octet 0. -/
theorem same_octets_loop_effect (x : Slice U8) (a alen : Usize) (y : Slice U8) (b : Usize)
    (v : Bool) :
    responder.store.same_octets_loop x a alen y b 0#usize = ok v ↔ SameOctets x a alen y b 0#usize v :=
  scan_effect _ _ _ _ (fun i => responder.store.same_octets_loop x a alen y b i)
    (fun i v hi => same_octets_step x a alen y b i v hi)
    (fun i hi => same_octets_stop x a alen y b i hi) 0#usize v

/-- The effect of `store::same_octets`. -/
theorem same_octets_effect (x : Slice U8) (a alen : Usize) (y : Slice U8) (b blen : Usize)
    (v : Bool) :
    responder.store.same_octets x a alen y b blen = ok v ↔ SameOctets.Run x a alen y b blen v := by
  unfold responder.store.same_octets
  constructor
  · intro h
    by_cases hl : (alen != blen) = true
    · rw [ite_yes hl] at h
      rw [← DnsEffect.Lib.ok_inj h]
      exact SameOctets.Run.lengths hl
    · rw [ite_no hl] at h
      exact SameOctets.Run.walk hl ((same_octets_loop_effect x a alen y b v).mp h)
  · intro hr
    cases hr with
    | lengths hl => rw [ite_yes hl]
    | walk hl hw =>
      rw [ite_no hl]
      exact (same_octets_loop_effect x a alen y b v).mpr hw

end DnsEffect.Responder.Store
