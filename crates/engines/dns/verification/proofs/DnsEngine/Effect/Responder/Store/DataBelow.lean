import DnsEngine.Effect.Responder.Store.Scan

/-! # `Server::data_below`, the one place proofs read it

`data_below` walks the record rows in order and answers true at the first
row of CLASS `class` owned by the name `x` or a name below it
(`zones::below`), of a zone whose origin is not itself there, unless it is an
NS row or a DS row owned by `x` (`owned_by`). False past the last row.
`data_below_effect` states the walk as a `Scan` whose index steps are
`DataBelow.Hit` and `DataBelow.Pass`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsEffect.Responder.Store

variable {M Z R B O S X : Type} (MI : responder.Memory M Z R B O S X)

/-- Row `i` is of the CLASS, and whether it is at or below `x` in a zone whose
origin is not. -/
inductive DataBelow.Outer (s : responder.Server M Z R B O S X) (x : Slice U8) («class» : U16)
    (i : Usize) (row : responder.RecordRow) : Bool → Prop
  | mk {o : Slice U8} {zr : responder.ZoneRow} {inner b v : Bool}
      (read : responder.store.Server.record MI s i = ok row) (cls : row.class = «class»)
      (octets : responder.store.Server.octets MI s = ok o)
      (zone : responder.store.Server.zone MI s row.zone = ok zr)
      (origin : zones.below o zr.origin x 0#usize = ok inner)
      (below : zones.below o row.owner x 0#usize = ok b)
      (verdict : (b && (¬ inner)) = v) :
      DataBelow.Outer s x «class» i row v

/-- Row `i` counts. -/
inductive DataBelow.Hit (s : responder.Server M Z R B O S X) (x : Slice U8) («class» : U16)
    (i : Usize) : Prop
  | mk {row : responder.RecordRow} {b1 : Bool} (outer : DataBelow.Outer MI s x «class» i row true)
      (owned : responder.store.Server.owned_by MI s i x 0#usize = ok b1)
      (counts : ((row.kind = responder.store.NS) || ((row.kind = responder.store.DS) && b1)) ≠ true)

/-- Row `i` does not count. -/
inductive DataBelow.Pass (s : responder.Server M Z R B O S X) (x : Slice U8) («class» : U16)
    (i : Usize) : Prop
  | other {row : responder.RecordRow} (read : responder.store.Server.record MI s i = ok row)
      (cls : ¬ row.class = «class»)
  | notOuter {row : responder.RecordRow} (outer : DataBelow.Outer MI s x «class» i row false)
  | cut {row : responder.RecordRow} {b1 : Bool} (outer : DataBelow.Outer MI s x «class» i row true)
      (owned : responder.store.Server.owned_by MI s i x 0#usize = ok b1)
      (cutRow : ((row.kind = responder.store.NS) || ((row.kind = responder.store.DS) && b1)) = true)

/-- The walk of `data_below` from row `i`. -/
def DataBelow (s : responder.Server M Z R B O S X) (x : Slice U8) («class» : U16) :
    Usize → Bool → Prop :=
  Scan s.records_len.val (DataBelow.Pass MI s x «class»)
    (fun i v => v = true ∧ DataBelow.Hit MI s x «class» i) false

private theorem data_below_step (s : responder.Server M Z R B O S X) (x : Slice U8) («class» : U16)
    (i : Usize) (v : Bool) (hi : i.val < s.records_len.val) :
    responder.store.Server.data_below_loop MI s x «class» i = ok v ↔
      (v = true ∧ DataBelow.Hit MI s x «class» i) ∨
        (∃ i1 : Usize, ScanPast (DataBelow.Pass MI s x «class») i i1 (
          responder.store.Server.data_below_loop MI s x «class» i1 = ok v)) := by
  obtain ⟨i1, hi1, hi1v⟩ := usize_succ_lt i s.records_len hi
  have hlt : i < s.records_len := by scalar_tac
  rw [responder.store.Server.data_below_loop]
  simp only [hlt, ↓reduceIte]
  constructor
  · intro h
    obtain ⟨row, hrow, h⟩ := bind_ok_iff.mp h
    by_cases hc : row.class = «class»
    · rw [ite_yes hc] at h
      obtain ⟨o, ho, h⟩ := bind_ok_iff.mp h
      obtain ⟨zr, hz, h⟩ := bind_ok_iff.mp h
      obtain ⟨inner, hin, h⟩ := bind_ok_iff.mp h
      obtain ⟨b, hb, h⟩ := bind_ok_iff.mp h
      by_cases hm : (b && (¬ inner)) = true
      · have outer := DataBelow.Outer.mk hrow hc ho hz hin hb hm
        rw [ite_yes hm] at h
        obtain ⟨b1, hb1, h⟩ := bind_ok_iff.mp h
        by_cases hk : ((row.kind = responder.store.NS) || ((row.kind = responder.store.DS) && b1)) =
            true
        · rw [ite_yes hk, hi1, bind_ok] at h
          exact Or.inr ⟨i1, { pass := .cut outer hb1 hk, succ := hi1v, rest := h }⟩
        · rw [ite_no hk] at h
          exact Or.inl ⟨(DnsEffect.Lib.ok_inj h).symm, .mk outer hb1 hk⟩
      · have outer := DataBelow.Outer.mk hrow hc ho hz hin hb (Bool.eq_false_iff.mpr hm)
        rw [ite_no hm, hi1, bind_ok] at h
        exact Or.inr ⟨i1, { pass := .notOuter outer, succ := hi1v, rest := h }⟩
    · rw [ite_no hc, hi1, bind_ok] at h
      exact Or.inr ⟨i1, { pass := .other hrow hc, succ := hi1v, rest := h }⟩
  · rintro (⟨rfl, hit⟩ | ⟨j, hpast⟩)
    · cases hit with
      | mk outer hb1 hk =>
        cases outer with
        | mk hrow hc ho hz hin hb hm =>
          simp only [hrow, bind_ok, ite_yes hc, ho, hz, hin, hb, ite_yes hm, hb1, ite_no hk]
    · have he : j = i1 := usize_eq (hpast.succ.trans hi1v.symm)
      subst he
      cases hpast.pass with
      | other hrow hc => simp only [hrow, bind_ok, ite_no hc, hi1, hpast.rest]
      | notOuter outer =>
        cases outer with
        | mk hrow hc ho hz hin hb hm =>
          simp only [hrow, bind_ok, ite_yes hc, ho, hz, hin, hb,
            ite_no (Bool.eq_false_iff.mp hm), hi1, hpast.rest]
      | cut outer hb1 hk =>
        cases outer with
        | mk hrow hc ho hz hin hb hm =>
          simp only [hrow, bind_ok, ite_yes hc, ho, hz, hin, hb, ite_yes hm, hb1, ite_yes hk,
            hi1, hpast.rest]

private theorem data_below_stop (s : responder.Server M Z R B O S X) (x : Slice U8)
    («class» : U16) (i : Usize) (hi : s.records_len.val ≤ i.val) :
    responder.store.Server.data_below_loop MI s x «class» i = ok false := by
  rw [responder.store.Server.data_below_loop]
  have : ¬ i < s.records_len := by simp only [UScalar.lt_equiv]; omega
  simp [this]

/-- The effect of `Server::data_below`: its walk from row 0. -/
theorem data_below_effect (s : responder.Server M Z R B O S X) (x : Slice U8) («class» : U16)
    (v : Bool) :
    responder.store.Server.data_below MI s x «class» = ok v ↔ DataBelow MI s x «class» 0#usize v :=
  scan_effect _ _ _ _ (fun i => responder.store.Server.data_below_loop MI s x «class» i)
    (fun i v hi => data_below_step MI s x «class» i v hi)
    (fun i hi => data_below_stop MI s x «class» i hi) 0#usize v

end DnsEffect.Responder.Store
