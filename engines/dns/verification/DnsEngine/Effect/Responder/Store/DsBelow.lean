import DnsEngine.Effect.Responder.Store.Scan

/-! # `Server::ds_below`, the one place proofs read it

`ds_below` walks the record rows in order and answers true at the first DS
row of zone `zone` whose owner is strictly below the name `x`; false past
the last row. `ds_below_effect` states the walk as a `Scan` whose index steps are
`DsBelow.Hit` (the row answers) and `DsBelow.Pass` (the walk goes on). -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsEffect.Responder.Store

variable {M Z R B O S X : Type} (MI : responder.Memory M Z R B O S X)

/-- Row `i` is a DS row of zone `zone` with its owner strictly below `x`. -/
inductive DsBelow.Hit (s : responder.Server M Z R B O S X) (zone : Usize) (x : Slice U8) (i : Usize) : Prop
  | mk {row : responder.RecordRow} {o : Slice U8}
      (read : responder.store.Server.record MI s i = ok row) (cond : ((row.zone = zone) && (row.kind = responder.store.DS)) = true)
      (octets : responder.store.Server.octets MI s = ok o) (test : responder.names.strictly_below o row.owner x 0#usize = ok true)

/-- Row `i` is not a DS row of zone `zone`, or its owner is not strictly below `x`. -/
inductive DsBelow.Pass (s : responder.Server M Z R B O S X) (zone : Usize) (x : Slice U8) (i : Usize) : Prop
  | other {row : responder.RecordRow} (read : responder.store.Server.record MI s i = ok row)
      (cond : ((row.zone = zone) && (row.kind = responder.store.DS)) ≠ true)
  | miss {row : responder.RecordRow} {o : Slice U8}
      (read : responder.store.Server.record MI s i = ok row) (cond : ((row.zone = zone) && (row.kind = responder.store.DS)) = true)
      (octets : responder.store.Server.octets MI s = ok o) (test : responder.names.strictly_below o row.owner x 0#usize = ok false)

/-- The walk of `ds_below` from row `i`. -/
def DsBelow (s : responder.Server M Z R B O S X) (zone : Usize) (x : Slice U8) : Usize → Bool → Prop :=
  Scan s.records_len.val (DsBelow.Pass MI s zone x)
    (fun i v => v = true ∧ DsBelow.Hit MI s zone x i) false

private theorem ds_below_step (s : responder.Server M Z R B O S X) (zone : Usize) (x : Slice U8) (i : Usize) (v : Bool)
    (hi : i.val < s.records_len.val) :
    responder.store.Server.ds_below_loop MI s zone x i = ok v ↔
      (v = true ∧ DsBelow.Hit MI s zone x i) ∨
        (∃ i1 : Usize, ScanPast (DsBelow.Pass MI s zone x) i i1 (
          responder.store.Server.ds_below_loop MI s zone x i1 = ok v)) := by
  obtain ⟨i1, hi1, hi1v⟩ := usize_succ_lt i s.records_len hi
  have hlt : i < s.records_len := by scalar_tac
  rw [responder.store.Server.ds_below_loop]
  simp only [hlt, ↓reduceIte]
  constructor
  · intro h
    obtain ⟨row, hrow, h⟩ := bind_ok_iff.mp h
    by_cases hc : ((row.zone = zone) && (row.kind = responder.store.DS)) = true
    · rw [ite_yes hc] at h
      obtain ⟨o, ho, h⟩ := bind_ok_iff.mp h
      obtain ⟨b, hb, h⟩ := bind_ok_iff.mp h
      cases b
      · rw [ite_no Bool.false_ne_true] at h
        obtain ⟨j, hj, h⟩ := bind_ok_iff.mp h
        rw [hi1] at hj
        have hj' := DnsEffect.Lib.ok_inj hj
        subst hj'
        exact Or.inr ⟨i1, { pass := DsBelow.Pass.miss hrow hc ho hb, succ := hi1v, rest := h }⟩
      · rw [ite_yes rfl] at h
        exact Or.inl ⟨(DnsEffect.Lib.ok_inj h).symm, DsBelow.Hit.mk hrow hc ho hb⟩
    · rw [ite_no hc] at h
      obtain ⟨j, hj, h⟩ := bind_ok_iff.mp h
      rw [hi1] at hj
      have hj' := DnsEffect.Lib.ok_inj hj
      subst hj'
      exact Or.inr ⟨i1, { pass := DsBelow.Pass.other hrow hc, succ := hi1v, rest := h }⟩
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

private theorem ds_below_stop (s : responder.Server M Z R B O S X) (zone : Usize) (x : Slice U8) (i : Usize)
    (hi : s.records_len.val ≤ i.val) : responder.store.Server.ds_below_loop MI s zone x i = ok false := by
  rw [responder.store.Server.ds_below_loop]
  have : ¬ i < s.records_len := by simp only [UScalar.lt_equiv]; omega
  simp [this]

/-- The effect of `Server::ds_below`: its walk from row 0. -/
theorem ds_below_effect (s : responder.Server M Z R B O S X) (zone : Usize) (x : Slice U8) (v : Bool) :
    responder.store.Server.ds_below MI s zone x = ok v ↔ DsBelow MI s zone x 0#usize v :=
  scan_effect _ _ _ _ (fun i => responder.store.Server.ds_below_loop MI s zone x i)
    (fun i v hi => ds_below_step MI s zone x i v hi)
    (fun i hi => ds_below_stop MI s zone x i hi) 0#usize v

end DnsEffect.Responder.Store
