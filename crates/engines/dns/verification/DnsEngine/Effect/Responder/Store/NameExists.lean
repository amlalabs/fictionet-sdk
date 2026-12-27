import DnsEngine.Effect.Responder.Store.Scan

/-! # `Server::name_exists`, the one place proofs read it

`name_exists` walks the record rows in order and answers true at the first
row of zone `z` owned by the name at `a` in `x` or by a name below it
(`zones::below`); false past the last row. `name_exists_effect` states the walk as a `Scan` whose index steps are
`NameExists.Hit` (the row answers) and `NameExists.Pass` (the walk goes on). -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsEffect.Responder.Store

variable {M Z R B O S X : Type} (MI : responder.Memory M Z R B O S X)

/-- Row `i` is of zone `z` and at or below the name. -/
inductive NameExists.Hit (s : responder.Server M Z R B O S X) (z : Usize) (x : Slice U8) (a : Usize) (i : Usize) : Prop
  | mk {row : responder.RecordRow} {o : Slice U8}
      (read : responder.store.Server.record MI s i = ok row) (cond : row.zone = z)
      (octets : responder.store.Server.octets MI s = ok o) (test : zones.below o row.owner x a = ok true)

/-- Row `i` is of another zone, or of zone `z` and not at or below the name. -/
inductive NameExists.Pass (s : responder.Server M Z R B O S X) (z : Usize) (x : Slice U8) (a : Usize) (i : Usize) : Prop
  | other {row : responder.RecordRow} (read : responder.store.Server.record MI s i = ok row)
      (cond : ¬ (row.zone = z))
  | miss {row : responder.RecordRow} {o : Slice U8}
      (read : responder.store.Server.record MI s i = ok row) (cond : row.zone = z)
      (octets : responder.store.Server.octets MI s = ok o) (test : zones.below o row.owner x a = ok false)

/-- The walk of `name_exists` from row `i`. -/
def NameExists (s : responder.Server M Z R B O S X) (z : Usize) (x : Slice U8) (a : Usize) : Usize → Bool → Prop :=
  Scan s.records_len.val (NameExists.Pass MI s z x a)
    (fun i v => v = true ∧ NameExists.Hit MI s z x a i) false

private theorem name_exists_step (s : responder.Server M Z R B O S X) (z : Usize) (x : Slice U8) (a : Usize) (i : Usize) (v : Bool)
    (hi : i.val < s.records_len.val) :
    responder.store.Server.name_exists_loop MI s z x a i = ok v ↔
      (v = true ∧ NameExists.Hit MI s z x a i) ∨
        (∃ i1 : Usize, ScanPast (NameExists.Pass MI s z x a) i i1 (
          responder.store.Server.name_exists_loop MI s z x a i1 = ok v)) := by
  obtain ⟨i1, hi1, hi1v⟩ := usize_succ_lt i s.records_len hi
  have hlt : i < s.records_len := by scalar_tac
  rw [responder.store.Server.name_exists_loop]
  simp only [hlt, ↓reduceIte]
  constructor
  · intro h
    obtain ⟨row, hrow, h⟩ := bind_ok_iff.mp h
    by_cases hc : row.zone = z
    · rw [ite_yes hc] at h
      obtain ⟨o, ho, h⟩ := bind_ok_iff.mp h
      obtain ⟨b, hb, h⟩ := bind_ok_iff.mp h
      cases b
      · rw [ite_no Bool.false_ne_true] at h
        obtain ⟨j, hj, h⟩ := bind_ok_iff.mp h
        rw [hi1] at hj
        have hj' := DnsEffect.Lib.ok_inj hj
        subst hj'
        exact Or.inr ⟨i1, { pass := NameExists.Pass.miss hrow hc ho hb, succ := hi1v, rest := h }⟩
      · rw [ite_yes rfl] at h
        exact Or.inl ⟨(DnsEffect.Lib.ok_inj h).symm, NameExists.Hit.mk hrow hc ho hb⟩
    · rw [ite_no hc] at h
      obtain ⟨j, hj, h⟩ := bind_ok_iff.mp h
      rw [hi1] at hj
      have hj' := DnsEffect.Lib.ok_inj hj
      subst hj'
      exact Or.inr ⟨i1, { pass := NameExists.Pass.other hrow hc, succ := hi1v, rest := h }⟩
  · rintro (⟨rfl, hit⟩ | ⟨j, hpast⟩)
    · cases hit with
      | mk hrow hc ho hb =>
        simp only [hrow, bind_ok, ite_yes hc, ho, hb, ↓reduceIte]
    · have pass := hpast.pass; have hj := hpast.succ; have hf := hpast.rest
      have he : j = i1 := usize_eq (hj.trans hi1v.symm)
      subst he
      cases pass with
      | other hrow hc =>
        simp only [hrow, bind_ok, ite_no hc, hi1, hf]
      | miss hrow hc ho hb =>
        simp only [hrow, bind_ok, ite_yes hc, ho, hb, Bool.false_eq_true, ↓reduceIte, hi1, hf]

private theorem name_exists_stop (s : responder.Server M Z R B O S X) (z : Usize) (x : Slice U8) (a : Usize) (i : Usize)
    (hi : s.records_len.val ≤ i.val) : responder.store.Server.name_exists_loop MI s z x a i = ok false := by
  rw [responder.store.Server.name_exists_loop]
  have : ¬ i < s.records_len := by simp only [UScalar.lt_equiv]; omega
  simp [this]

/-- The effect of `Server::name_exists`: its walk from row 0. -/
theorem name_exists_effect (s : responder.Server M Z R B O S X) (z : Usize) (x : Slice U8) (a : Usize) (v : Bool) :
    responder.store.Server.name_exists MI s z x a = ok v ↔ NameExists MI s z x a 0#usize v :=
  scan_effect _ _ _ _ (fun i => responder.store.Server.name_exists_loop MI s z x a i)
    (fun i v hi => name_exists_step MI s z x a i v hi)
    (fun i hi => name_exists_stop MI s z x a i hi) 0#usize v

end DnsEffect.Responder.Store
