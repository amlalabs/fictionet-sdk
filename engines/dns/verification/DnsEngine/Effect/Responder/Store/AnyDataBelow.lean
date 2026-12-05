import DnsEngine.Effect.Responder.Store.Scan

/-! # `Server::any_data_below`, the one place proofs read it

`any_data_below` walks the record rows in order and answers true at the
first row, of any zone, owned by the name `x` or a name below it
(`zones::below`); false past the last row. `any_data_below_effect` states
the walk as a `Scan` whose index steps are `AnyDataBelow.Hit` and
`AnyDataBelow.Pass`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsEffect.Responder.Store

variable {M Z R B O S X : Type} (MI : responder.Memory M Z R B O S X)

/-- Row `i` is at or below the name. -/
inductive AnyDataBelow.Hit (s : responder.Server M Z R B O S X) (x : Slice U8) (i : Usize) : Prop
  | mk {row : responder.RecordRow} {o : Slice U8}
      (read : responder.store.Server.record MI s i = ok row)
      (octets : responder.store.Server.octets MI s = ok o)
      (test : zones.below o row.owner x 0#usize = ok true)

/-- Row `i` is not at or below the name. -/
inductive AnyDataBelow.Pass (s : responder.Server M Z R B O S X) (x : Slice U8) (i : Usize) : Prop
  | miss {row : responder.RecordRow} {o : Slice U8}
      (read : responder.store.Server.record MI s i = ok row)
      (octets : responder.store.Server.octets MI s = ok o)
      (test : zones.below o row.owner x 0#usize = ok false)

/-- The walk of `any_data_below` from row `i`. -/
def AnyDataBelow (s : responder.Server M Z R B O S X) (x : Slice U8) : Usize → Bool → Prop :=
  Scan s.records_len.val (AnyDataBelow.Pass MI s x) (fun i v => v = true ∧ AnyDataBelow.Hit MI s x i)
    false

private theorem any_data_below_step (s : responder.Server M Z R B O S X) (x : Slice U8) (i : Usize)
    (v : Bool) (hi : i.val < s.records_len.val) :
    responder.store.Server.any_data_below_loop MI s x i = ok v ↔
      (v = true ∧ AnyDataBelow.Hit MI s x i) ∨
        (∃ i1 : Usize, ScanPast (AnyDataBelow.Pass MI s x) i i1 (
          responder.store.Server.any_data_below_loop MI s x i1 = ok v)) := by
  obtain ⟨i1, hi1, hi1v⟩ := usize_succ_lt i s.records_len hi
  have hlt : i < s.records_len := by scalar_tac
  rw [responder.store.Server.any_data_below_loop]
  simp only [hlt, ↓reduceIte]
  constructor
  · intro h
    obtain ⟨row, hrow, h⟩ := bind_ok_iff.mp h
    obtain ⟨o, ho, h⟩ := bind_ok_iff.mp h
    obtain ⟨b, hb, h⟩ := bind_ok_iff.mp h
    cases b
    · rw [ite_no Bool.false_ne_true] at h
      obtain ⟨j, hj, h⟩ := bind_ok_iff.mp h
      rw [hi1] at hj
      have hj' := DnsEffect.Lib.ok_inj hj
      subst hj'
      exact Or.inr ⟨i1, { pass := AnyDataBelow.Pass.miss hrow ho hb, succ := hi1v, rest := h }⟩
    · rw [ite_yes rfl] at h
      exact Or.inl ⟨(DnsEffect.Lib.ok_inj h).symm, AnyDataBelow.Hit.mk hrow ho hb⟩
  · rintro (⟨rfl, hit⟩ | ⟨j, hpast⟩)
    · cases hit with
      | mk hrow ho hb =>
        simp only [hrow, bind_ok, ho, hb, ↓reduceIte]
    · have pass := hpast.pass; have hj := hpast.succ; have hf := hpast.rest
      have he : j = i1 := usize_eq (hj.trans hi1v.symm)
      subst he
      cases pass with
      | miss hrow ho hb =>
        simp only [hrow, bind_ok, ho, hb, Bool.false_eq_true, ↓reduceIte, hi1, hf]

private theorem any_data_below_stop (s : responder.Server M Z R B O S X) (x : Slice U8) (i : Usize)
    (hi : s.records_len.val ≤ i.val) :
    responder.store.Server.any_data_below_loop MI s x i = ok false := by
  rw [responder.store.Server.any_data_below_loop]
  have : ¬ i < s.records_len := by simp only [UScalar.lt_equiv]; omega
  simp [this]

/-- The effect of `Server::any_data_below`: its walk from row 0. -/
theorem any_data_below_effect (s : responder.Server M Z R B O S X) (x : Slice U8) (v : Bool) :
    responder.store.Server.any_data_below MI s x = ok v ↔ AnyDataBelow MI s x 0#usize v :=
  scan_effect _ _ _ _ (fun i => responder.store.Server.any_data_below_loop MI s x i)
    (fun i v hi => any_data_below_step MI s x i v hi)
    (fun i hi => any_data_below_stop MI s x i hi) 0#usize v

end DnsEffect.Responder.Store
