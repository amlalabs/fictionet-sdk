import DnsEngine.Effect.Responder.Store.Scan

/-! # `Server::dname_above`, the one place proofs read it

`dname_above` walks the record rows in order and answers the first DNAME
row of zone `z` whose owner the name at `a` in `x` is strictly below
(`names::strictly_below`); none past the last row. `dname_above_effect` states the walk as a `Scan` whose index steps are
`DnameAbove.Hit` (the row answers) and `DnameAbove.Pass` (the walk goes on). -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsEffect.Responder.Store

variable {M Z R B O S X : Type} (MI : responder.Memory M Z R B O S X)

/-- Row `i` is a DNAME row of zone `z` the name is strictly below. -/
inductive DnameAbove.Hit (s : responder.Server M Z R B O S X) (z : Usize) (x : Slice U8) (a : Usize) (i : Usize) : Prop
  | mk {row : responder.RecordRow} {o : Slice U8}
      (read : responder.store.Server.record MI s i = ok row) (cond : ((row.zone = z) && (row.kind = responder.store.DNAME)) = true)
      (octets : responder.store.Server.octets MI s = ok o) (test : responder.names.strictly_below x a o row.owner = ok true)

/-- Row `i` is not a DNAME row of zone `z`, or the name is not strictly below its owner. -/
inductive DnameAbove.Pass (s : responder.Server M Z R B O S X) (z : Usize) (x : Slice U8) (a : Usize) (i : Usize) : Prop
  | other {row : responder.RecordRow} (read : responder.store.Server.record MI s i = ok row)
      (cond : ((row.zone = z) && (row.kind = responder.store.DNAME)) ≠ true)
  | miss {row : responder.RecordRow} {o : Slice U8}
      (read : responder.store.Server.record MI s i = ok row) (cond : ((row.zone = z) && (row.kind = responder.store.DNAME)) = true)
      (octets : responder.store.Server.octets MI s = ok o) (test : responder.names.strictly_below x a o row.owner = ok false)

/-- The walk of `dname_above` from row `i`. -/
def DnameAbove (s : responder.Server M Z R B O S X) (z : Usize) (x : Slice U8) (a : Usize) : Usize → Option Usize → Prop :=
  Scan s.records_len.val (DnameAbove.Pass MI s z x a)
    (fun i v => v = some i ∧ DnameAbove.Hit MI s z x a i) none

private theorem dname_above_step (s : responder.Server M Z R B O S X) (z : Usize) (x : Slice U8) (a : Usize) (i : Usize) (v : Option Usize)
    (hi : i.val < s.records_len.val) :
    responder.store.Server.dname_above_loop MI s z x a i = ok v ↔
      (v = some i ∧ DnameAbove.Hit MI s z x a i) ∨
        (∃ i1 : Usize, ScanPast (DnameAbove.Pass MI s z x a) i i1 (
          responder.store.Server.dname_above_loop MI s z x a i1 = ok v)) := by
  obtain ⟨i1, hi1, hi1v⟩ := usize_succ_lt i s.records_len hi
  have hlt : i < s.records_len := by scalar_tac
  rw [responder.store.Server.dname_above_loop]
  simp only [hlt, ↓reduceIte]
  constructor
  · intro h
    obtain ⟨row, hrow, h⟩ := bind_ok_iff.mp h
    by_cases hc : ((row.zone = z) && (row.kind = responder.store.DNAME)) = true
    · rw [ite_yes hc] at h
      obtain ⟨o, ho, h⟩ := bind_ok_iff.mp h
      obtain ⟨b, hb, h⟩ := bind_ok_iff.mp h
      cases b
      · rw [ite_no Bool.false_ne_true] at h
        obtain ⟨j, hj, h⟩ := bind_ok_iff.mp h
        rw [hi1] at hj
        have hj' := DnsEffect.Lib.ok_inj hj
        subst hj'
        exact Or.inr ⟨i1, { pass := DnameAbove.Pass.miss hrow hc ho hb, succ := hi1v, rest := h }⟩
      · rw [ite_yes rfl] at h
        exact Or.inl ⟨(DnsEffect.Lib.ok_inj h).symm, DnameAbove.Hit.mk hrow hc ho hb⟩
    · rw [ite_no hc] at h
      obtain ⟨j, hj, h⟩ := bind_ok_iff.mp h
      rw [hi1] at hj
      have hj' := DnsEffect.Lib.ok_inj hj
      subst hj'
      exact Or.inr ⟨i1, { pass := DnameAbove.Pass.other hrow hc, succ := hi1v, rest := h }⟩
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

private theorem dname_above_stop (s : responder.Server M Z R B O S X) (z : Usize) (x : Slice U8) (a : Usize) (i : Usize)
    (hi : s.records_len.val ≤ i.val) : responder.store.Server.dname_above_loop MI s z x a i = ok none := by
  rw [responder.store.Server.dname_above_loop]
  have : ¬ i < s.records_len := by simp only [UScalar.lt_equiv]; omega
  simp [this]

/-- The effect of `Server::dname_above`: its walk from row 0. -/
theorem dname_above_effect (s : responder.Server M Z R B O S X) (z : Usize) (x : Slice U8) (a : Usize) (v : Option Usize) :
    responder.store.Server.dname_above MI s z x a = ok v ↔ DnameAbove MI s z x a 0#usize v :=
  scan_effect _ _ _ _ (fun i => responder.store.Server.dname_above_loop MI s z x a i)
    (fun i v hi => dname_above_step MI s z x a i v hi)
    (fun i hi => dname_above_stop MI s z x a i hi) 0#usize v

end DnsEffect.Responder.Store
