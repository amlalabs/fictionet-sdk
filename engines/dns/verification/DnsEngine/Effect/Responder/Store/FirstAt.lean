import DnsEngine.Effect.Responder.Store.Scan

/-! # `Server::first_at`, the one place proofs read it

`first_at` walks the record rows in order and answers the first row of zone
`z`, of TYPE `kind` when one is given, owned by the name at `a` in `x`; or
none. `first_at_effect` states the walk as a `Scan` whose index steps are
`FirstAt.Hit` (the row answers) and `FirstAt.Pass` (the walk goes on). -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsEffect.Responder.Store

variable {M Z R B O S X : Type} (MI : responder.Memory M Z R B O S X)

/-- Whether a row of TYPE `k` is of the TYPE asked for: any, when none is. -/
def kindMatch (kind : Option U16) (k : U16) : Bool :=
  match kind with
  | none => true
  | some k' => decide (k = k')

/-- Row `i` is of zone `z`, of the TYPE asked for, and owned by the name. -/
inductive FirstAt.Hit (s : responder.Server M Z R B O S X) (z : Usize) (x : Slice U8) (a : Usize)
    (kind : Option U16) (i : Usize) : Prop
  | mk {row : responder.RecordRow} (read : responder.store.Server.record MI s i = ok row)
      (zone : row.zone = z) (type : kindMatch kind row.kind = true)
      (owned : responder.store.Server.owned_by MI s i x a = ok true)

/-- Row `i` is of another zone, or of zone `z` but of another TYPE or owner. -/
inductive FirstAt.Pass (s : responder.Server M Z R B O S X) (z : Usize) (x : Slice U8) (a : Usize)
    (kind : Option U16) (i : Usize) : Prop
  | otherZone {row : responder.RecordRow} (read : responder.store.Server.record MI s i = ok row)
      (zone : row.zone ≠ z)
  | miss {row : responder.RecordRow} {b : Bool}
      (read : responder.store.Server.record MI s i = ok row) (zone : row.zone = z)
      (owned : responder.store.Server.owned_by MI s i x a = ok b)
      (miss : (kindMatch kind row.kind && b) ≠ true)

/-- The walk of `first_at` from row `i`: the first row from `i` that is a
`FirstAt.Hit`, every row before it a `FirstAt.Pass`; or none. -/
def FirstAt (s : responder.Server M Z R B O S X) (z : Usize) (x : Slice U8) (a : Usize)
    (kind : Option U16) : Usize → Option Usize → Prop :=
  Scan s.records_len.val (FirstAt.Pass MI s z x a kind)
    (fun i v => v = some i ∧ FirstAt.Hit MI s z x a kind i) none

private theorem first_at_step (s : responder.Server M Z R B O S X) (z : Usize) (x : Slice U8)
    (a : Usize) (kind : Option U16) (i : Usize) (v : Option Usize)
    (hi : i.val < s.records_len.val) :
    responder.store.Server.first_at_loop MI s z x a kind i = ok v ↔
      (v = some i ∧ FirstAt.Hit MI s z x a kind i) ∨
        (∃ i1 : Usize, ScanPast (FirstAt.Pass MI s z x a kind) i i1 (
          responder.store.Server.first_at_loop MI s z x a kind i1 = ok v)) := by
  obtain ⟨i1, hi1, hi1v⟩ := usize_succ_lt i s.records_len hi
  have hlt : i < s.records_len := by scalar_tac
  rw [responder.store.Server.first_at_loop]
  simp only [hlt, ↓reduceIte]
  constructor
  · intro h
    obtain ⟨row, hrow, h⟩ := bind_ok_iff.mp h
    by_cases hz : row.zone = z
    · rw [ite_yes hz] at h
      obtain ⟨ko, hko, h⟩ := bind_ok_iff.mp h
      have hko' : ko = kindMatch kind row.kind := by
        cases kind <;> exact (DnsEffect.Lib.ok_inj hko).symm
      subst hko'
      obtain ⟨b, hb, h⟩ := bind_ok_iff.mp h
      by_cases hm : (kindMatch kind row.kind && b) = true
      · rw [ite_yes hm] at h
        have hm' := hm
        simp only [Bool.and_eq_true] at hm'
        obtain ⟨hk, hbt⟩ := hm'
        subst hbt
        exact Or.inl ⟨(DnsEffect.Lib.ok_inj h).symm, FirstAt.Hit.mk hrow hz hk hb⟩
      · rw [ite_no hm] at h
        obtain ⟨j, hj, h⟩ := bind_ok_iff.mp h
        rw [hi1] at hj
        have hj' := DnsEffect.Lib.ok_inj hj
        subst hj'
        exact Or.inr ⟨i1, { pass := FirstAt.Pass.miss hrow hz hb hm, succ := hi1v, rest := h }⟩
    · rw [ite_no hz] at h
      obtain ⟨j, hj, h⟩ := bind_ok_iff.mp h
      rw [hi1] at hj
      have hj' := DnsEffect.Lib.ok_inj hj
      subst hj'
      exact Or.inr ⟨i1, { pass := FirstAt.Pass.otherZone hrow hz, succ := hi1v, rest := h }⟩
  · rintro (⟨rfl, hit⟩ | ⟨j, hpast⟩)
    · cases hit with
      | mk hrow hz hk hown =>
        cases kind <;> simp_all [kindMatch]
    · have pass := hpast.pass; have hj := hpast.succ; have hf := hpast.rest
      have he : j = i1 := usize_eq (hj.trans hi1v.symm)
      subst he
      cases pass with
      | otherZone hrow hz =>
        simp only [hrow, bind_ok, ite_no hz, hi1]
        exact hf
      | miss hrow hz hown hm =>
        cases kind <;> simp_all [kindMatch]

private theorem first_at_stop (s : responder.Server M Z R B O S X) (z : Usize) (x : Slice U8)
    (a : Usize) (kind : Option U16) (i : Usize) (hi : s.records_len.val ≤ i.val) :
    responder.store.Server.first_at_loop MI s z x a kind i = ok none := by
  rw [responder.store.Server.first_at_loop]
  have : ¬ i < s.records_len := by simp only [UScalar.lt_equiv]; omega
  simp [this]

/-- The effect of `Server::first_at`: its walk from row 0. -/
theorem first_at_effect (s : responder.Server M Z R B O S X) (z : Usize) (x : Slice U8)
    (a : Usize) (kind : Option U16) (o : Option Usize) :
    responder.store.Server.first_at MI s z x a kind = ok o ↔ FirstAt MI s z x a kind 0#usize o :=
  scan_effect _ _ _ _ (fun i => responder.store.Server.first_at_loop MI s z x a kind i)
    (fun i v hi => first_at_step MI s z x a kind i v hi)
    (fun i hi => first_at_stop MI s z x a kind i hi) 0#usize o

end DnsEffect.Responder.Store
