import DnsEngine.Effect.Responder.Store.Scan

/-! # `Server::data_below`, the one place proofs read it

`data_below` walks the record rows in order and answers true at the first
row of CLASS `class`, of any zone but `skip`, owned by the name at `a` in `x`
or a name below it (`zones::below`); with `ns_at` set, an NS or DS row owned
by the name itself (`zones::same_name`) does not count. False past the last
row. `data_below_effect` states the walk as a `Scan` whose index steps are
`DataBelow.Hit` and `DataBelow.Pass`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsEffect.Responder.Store

variable {M Z R B O S X : Type} (MI : responder.Memory M Z R B O S X)

/-- Whether a row is of another zone than `skip` (any, when none is given). -/
def otherZone (skip : Option Usize) (row : responder.RecordRow) : Bool :=
  match skip with
  | none => true
  | some z => row.zone != z

/-- Row `i` counts: of another zone and the CLASS, at or below the name, and
not a cut's NS or DS row at the name when `ns_at` is set. -/
inductive DataBelow.Hit (s : responder.Server M Z R B O S X) (x : Slice U8) (a : Usize)
    («class» : U16) (skip : Option Usize) (ns_at : Bool) (i : Usize) : Prop
  | mk {row : responder.RecordRow} {o : Slice U8} {b1 : Bool}
      (read : responder.store.Server.record MI s i = ok row)
      (cond : (otherZone skip row && (row.class = «class»)) = true)
      (octets : responder.store.Server.octets MI s = ok o)
      (below : zones.below o row.owner x a = ok true)
      (same : zones.same_name o row.owner x a = ok b1)
      (counts : (ns_at && (((row.kind = responder.store.NS) || (row.kind = responder.store.DS)) &&
        b1)) ≠ true)

/-- Row `i` does not count. -/
inductive DataBelow.Pass (s : responder.Server M Z R B O S X) (x : Slice U8) (a : Usize)
    («class» : U16) (skip : Option Usize) (ns_at : Bool) (i : Usize) : Prop
  | other {row : responder.RecordRow} (read : responder.store.Server.record MI s i = ok row)
      (cond : (otherZone skip row && (row.class = «class»)) ≠ true)
  | notBelow {row : responder.RecordRow} {o : Slice U8}
      (read : responder.store.Server.record MI s i = ok row)
      (cond : (otherZone skip row && (row.class = «class»)) = true)
      (octets : responder.store.Server.octets MI s = ok o)
      (below : zones.below o row.owner x a = ok false)
  | cut {row : responder.RecordRow} {o : Slice U8} {b1 : Bool}
      (read : responder.store.Server.record MI s i = ok row)
      (cond : (otherZone skip row && (row.class = «class»)) = true)
      (octets : responder.store.Server.octets MI s = ok o)
      (below : zones.below o row.owner x a = ok true)
      (same : zones.same_name o row.owner x a = ok b1)
      (cutRow : (ns_at && (((row.kind = responder.store.NS) || (row.kind = responder.store.DS)) &&
        b1)) = true)

/-- The walk of `data_below` from row `i`. -/
def DataBelow (s : responder.Server M Z R B O S X) (x : Slice U8) (a : Usize) («class» : U16)
    (skip : Option Usize) (ns_at : Bool) : Usize → Bool → Prop :=
  Scan s.records_len.val (DataBelow.Pass MI s x a «class» skip ns_at)
    (fun i v => v = true ∧ DataBelow.Hit MI s x a «class» skip ns_at i) false

private theorem data_below_step (s : responder.Server M Z R B O S X) (x : Slice U8) (a : Usize)
    («class» : U16) (skip : Option Usize) (ns_at : Bool) (i : Usize) (v : Bool)
    (hi : i.val < s.records_len.val) :
    responder.store.Server.data_below_loop MI s x a «class» skip ns_at i = ok v ↔
      (v = true ∧ DataBelow.Hit MI s x a «class» skip ns_at i) ∨
        (∃ i1 : Usize, ScanPast (DataBelow.Pass MI s x a «class» skip ns_at) i i1 (
          responder.store.Server.data_below_loop MI s x a «class» skip ns_at i1 = ok v)) := by
  obtain ⟨i1, hi1, hi1v⟩ := usize_succ_lt i s.records_len hi
  have hlt : i < s.records_len := by scalar_tac
  rw [responder.store.Server.data_below_loop]
  simp only [hlt, ↓reduceIte]
  constructor
  · intro h
    obtain ⟨row, hrow, h⟩ := bind_ok_iff.mp h
    obtain ⟨p, hp, h⟩ := bind_ok_iff.mp h
    have hp' : p = (row, otherZone skip row) := by
      cases skip <;> exact (DnsEffect.Lib.ok_inj hp).symm
    subst hp'
    change (if _ then _ else _) = _ at h
    by_cases hc : (otherZone skip row && (row.class = «class»)) = true
    · rw [ite_yes hc] at h
      obtain ⟨o, ho, h⟩ := bind_ok_iff.mp h
      obtain ⟨b, hb, h⟩ := bind_ok_iff.mp h
      cases b
      · rw [ite_no Bool.false_ne_true] at h
        obtain ⟨j, hj, h⟩ := bind_ok_iff.mp h
        rw [hi1] at hj
        have hj' := DnsEffect.Lib.ok_inj hj
        subst hj'
        exact Or.inr ⟨i1, { pass := DataBelow.Pass.notBelow hrow hc ho hb, succ := hi1v, rest := h }⟩
      · rw [ite_yes rfl] at h
        obtain ⟨b1, hb1, h⟩ := bind_ok_iff.mp h
        by_cases hm : (ns_at && (((row.kind = responder.store.NS) ||
            (row.kind = responder.store.DS)) && b1)) = true
        · rw [ite_yes hm] at h
          obtain ⟨j, hj, h⟩ := bind_ok_iff.mp h
          rw [hi1] at hj
          have hj' := DnsEffect.Lib.ok_inj hj
          subst hj'
          exact Or.inr ⟨i1, { pass := DataBelow.Pass.cut hrow hc ho hb hb1 hm, succ := hi1v, rest := h }⟩
        · rw [ite_no hm] at h
          exact Or.inl ⟨(DnsEffect.Lib.ok_inj h).symm, DataBelow.Hit.mk hrow hc ho hb hb1 hm⟩
    · rw [ite_no hc] at h
      obtain ⟨j, hj, h⟩ := bind_ok_iff.mp h
      rw [hi1] at hj
      have hj' := DnsEffect.Lib.ok_inj hj
      subst hj'
      exact Or.inr ⟨i1, { pass := DataBelow.Pass.other hrow hc, succ := hi1v, rest := h }⟩
  · rintro (⟨rfl, hit⟩ | ⟨j, hpast⟩)
    · cases hit with
      | mk hrow hc ho hb hb1 hm =>
        cases skip <;> simp only [otherZone] at hc <;> simp only [hrow, bind_ok] <;>
          show (if _ then _ else _) = _ <;>
          simp only [ite_yes hc, ho, hb, hb1, bind_ok, ite_no hm, ↓reduceIte]
    · have pass := hpast.pass; have hj := hpast.succ; have hf := hpast.rest
      have he : j = i1 := usize_eq (hj.trans hi1v.symm)
      subst he
      cases pass with
      | other hrow hc =>
        cases skip <;> simp only [otherZone] at hc <;> simp only [hrow, bind_ok] <;>
          show (if _ then _ else _) = _ <;>
          simp only [ite_no hc, hi1, bind_ok, hf]
      | notBelow hrow hc ho hb =>
        cases skip <;> simp only [otherZone] at hc <;> simp only [hrow, bind_ok] <;>
          show (if _ then _ else _) = _ <;>
          simp only [ite_yes hc, ho, hb, bind_ok, Bool.false_eq_true, ↓reduceIte, hi1, hf]
      | cut hrow hc ho hb hb1 hm =>
        cases skip <;> simp only [otherZone] at hc <;> simp only [hrow, bind_ok] <;>
          show (if _ then _ else _) = _ <;>
          simp only [ite_yes hc, ho, hb, hb1, bind_ok, ite_yes hm, ↓reduceIte, hi1, hf]

private theorem data_below_stop (s : responder.Server M Z R B O S X) (x : Slice U8) (a : Usize)
    («class» : U16) (skip : Option Usize) (ns_at : Bool) (i : Usize)
    (hi : s.records_len.val ≤ i.val) :
    responder.store.Server.data_below_loop MI s x a «class» skip ns_at i = ok false := by
  rw [responder.store.Server.data_below_loop]
  have : ¬ i < s.records_len := by simp only [UScalar.lt_equiv]; omega
  simp [this]

/-- The effect of `Server::data_below`: its walk from row 0. -/
theorem data_below_effect (s : responder.Server M Z R B O S X) (x : Slice U8) (a : Usize)
    («class» : U16) (skip : Option Usize) (ns_at : Bool) (v : Bool) :
    responder.store.Server.data_below MI s x a «class» skip ns_at = ok v ↔
      DataBelow MI s x a «class» skip ns_at 0#usize v :=
  scan_effect _ _ _ _ (fun i => responder.store.Server.data_below_loop MI s x a «class» skip ns_at i)
    (fun i v hi => data_below_step MI s x a «class» skip ns_at i v hi)
    (fun i hi => data_below_stop MI s x a «class» skip ns_at i hi) 0#usize v

end DnsEffect.Responder.Store
