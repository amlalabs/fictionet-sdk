import DnsEngine.Effect.Responder.Store.Scan

/-! # `Server::other_than_cname`, the one place proofs read it

`other_than_cname` walks the record rows in order and answers true at the
first row of zone `zone` owned by the name `x` whose TYPE is neither CNAME
nor one that may be beside a CNAME (`beside_cname`); false past the last
row. `other_than_cname_effect` states the walk as a `Scan` whose index steps
are `OtherThanCname.Hit` and `OtherThanCname.Pass`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsEffect.Responder.Store

variable {M Z R B O S X : Type} (MI : responder.Memory M Z R B O S X)

/-- Row `i` is of zone `zone`, of a TYPE that may not be beside a CNAME, and
owned by `x`. -/
inductive OtherThanCname.Hit (s : responder.Server M Z R B O S X) (zone : Usize) (x : Slice U8)
    (i : Usize) : Prop
  | mk {row : responder.RecordRow} {b : Bool}
      (read : responder.store.Server.record MI s i = ok row)
      (beside : responder.store.beside_cname row.kind = ok b)
      (cond : (((row.zone = zone) && (¬ b)) && (row.kind != responder.store.CNAME)) = true)
      (owned : responder.store.Server.owned_by MI s i x 0#usize = ok true)

/-- Row `i` is of another zone, of CNAME or a TYPE beside it, or not owned by `x`. -/
inductive OtherThanCname.Pass (s : responder.Server M Z R B O S X) (zone : Usize) (x : Slice U8)
    (i : Usize) : Prop
  | other {row : responder.RecordRow} {b : Bool}
      (read : responder.store.Server.record MI s i = ok row)
      (beside : responder.store.beside_cname row.kind = ok b)
      (cond : (((row.zone = zone) && (¬ b)) && (row.kind != responder.store.CNAME)) ≠ true)
  | miss {row : responder.RecordRow} {b : Bool}
      (read : responder.store.Server.record MI s i = ok row)
      (beside : responder.store.beside_cname row.kind = ok b)
      (cond : (((row.zone = zone) && (¬ b)) && (row.kind != responder.store.CNAME)) = true)
      (owned : responder.store.Server.owned_by MI s i x 0#usize = ok false)

/-- The walk of `other_than_cname` from row `i`. -/
def OtherThanCname (s : responder.Server M Z R B O S X) (zone : Usize) (x : Slice U8) :
    Usize → Bool → Prop :=
  Scan s.records_len.val (OtherThanCname.Pass MI s zone x)
    (fun i v => v = true ∧ OtherThanCname.Hit MI s zone x i) false

private theorem other_than_cname_step (s : responder.Server M Z R B O S X) (zone : Usize)
    (x : Slice U8) (i : Usize) (v : Bool) (hi : i.val < s.records_len.val) :
    responder.store.Server.other_than_cname_loop MI s zone x i = ok v ↔
      (v = true ∧ OtherThanCname.Hit MI s zone x i) ∨
        (∃ i1 : Usize, ScanPast (OtherThanCname.Pass MI s zone x) i i1 (
          responder.store.Server.other_than_cname_loop MI s zone x i1 = ok v)) := by
  obtain ⟨i1, hi1, hi1v⟩ := usize_succ_lt i s.records_len hi
  have hlt : i < s.records_len := by scalar_tac
  rw [responder.store.Server.other_than_cname_loop]
  simp only [hlt, ↓reduceIte]
  constructor
  · intro h
    obtain ⟨row, hrow, h⟩ := bind_ok_iff.mp h
    obtain ⟨b, hbe, h⟩ := bind_ok_iff.mp h
    by_cases hc : (((row.zone = zone) && (¬ b)) && (row.kind != responder.store.CNAME)) = true
    · rw [ite_yes hc] at h
      obtain ⟨b1, hb, h⟩ := bind_ok_iff.mp h
      cases b1
      · rw [ite_no Bool.false_ne_true] at h
        obtain ⟨j, hj, h⟩ := bind_ok_iff.mp h
        rw [hi1] at hj
        have hj' := DnsEffect.Lib.ok_inj hj
        subst hj'
        exact Or.inr ⟨i1, { pass := OtherThanCname.Pass.miss hrow hbe hc hb, succ := hi1v, rest := h }⟩
      · rw [ite_yes rfl] at h
        exact Or.inl ⟨(DnsEffect.Lib.ok_inj h).symm, OtherThanCname.Hit.mk hrow hbe hc hb⟩
    · rw [ite_no hc] at h
      obtain ⟨j, hj, h⟩ := bind_ok_iff.mp h
      rw [hi1] at hj
      have hj' := DnsEffect.Lib.ok_inj hj
      subst hj'
      exact Or.inr ⟨i1, { pass := OtherThanCname.Pass.other hrow hbe hc, succ := hi1v, rest := h }⟩
  · rintro (⟨rfl, hit⟩ | ⟨j, hpast⟩)
    · cases hit with
      | mk hrow hbe hc hb =>
        simp only [hrow, bind_ok, hbe, ite_yes hc, hb, ↓reduceIte]
    · have pass := hpast.pass; have hj := hpast.succ; have hf := hpast.rest
      have he : j = i1 := usize_eq (hj.trans hi1v.symm)
      subst he
      cases pass with
      | other hrow hbe hc =>
        simp only [hrow, bind_ok, hbe, ite_no hc, hi1, hf]
      | miss hrow hbe hc hb =>
        simp only [hrow, bind_ok, hbe, ite_yes hc, hb, Bool.false_eq_true, ↓reduceIte, hi1, hf]

private theorem other_than_cname_stop (s : responder.Server M Z R B O S X) (zone : Usize)
    (x : Slice U8) (i : Usize) (hi : s.records_len.val ≤ i.val) :
    responder.store.Server.other_than_cname_loop MI s zone x i = ok false := by
  rw [responder.store.Server.other_than_cname_loop]
  have : ¬ i < s.records_len := by simp only [UScalar.lt_equiv]; omega
  simp [this]

/-- The effect of `Server::other_than_cname`: its walk from row 0. -/
theorem other_than_cname_effect (s : responder.Server M Z R B O S X) (zone : Usize) (x : Slice U8)
    (v : Bool) :
    responder.store.Server.other_than_cname MI s zone x = ok v ↔
      OtherThanCname MI s zone x 0#usize v :=
  scan_effect _ _ _ _ (fun i => responder.store.Server.other_than_cname_loop MI s zone x i)
    (fun i v hi => other_than_cname_step MI s zone x i v hi)
    (fun i hi => other_than_cname_stop MI s zone x i hi) 0#usize v

end DnsEffect.Responder.Store
