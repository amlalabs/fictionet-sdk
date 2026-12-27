import DnsEngine.Effect.Responder.Store.Scan

/-! # `Server::held`, the one place proofs read it

`held` walks the record rows in order and answers true at the first row of
zone `zone` and TYPE `kind` owned by `owner` whose RDATA is the same data as
`data` (`same_data`); false past the last row. `held_effect` states the walk
as a `Scan` whose index steps are `Held.Hit` and `Held.Pass`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsEffect.Responder.Store

variable {M Z R B O S X : Type} (MI : responder.Memory M Z R B O S X)

/-- Row `i` is of zone `zone` and TYPE `kind`, owned by `owner`, with the same data. -/
inductive Held.Hit (s : responder.Server M Z R B O S X) (zone : Usize) (owner : Slice U8)
    (kind : U16) (data : Slice U8) (i : Usize) : Prop
  | mk {row : responder.RecordRow} {o : Slice U8}
      (read : responder.store.Server.record MI s i = ok row)
      (cond : ((row.zone = zone) && (row.kind = kind)) = true)
      (octets : responder.store.Server.octets MI s = ok o)
      (owned : responder.store.Server.owned_by MI s i owner 0#usize = ok true)
      (same : responder.store.same_data row.kind o row.data row.data_len data 0#usize
        (Slice.len data) = ok true)

/-- Row `i` is of another zone or TYPE, or not owned by `owner` with the same data. -/
inductive Held.Pass (s : responder.Server M Z R B O S X) (zone : Usize) (owner : Slice U8)
    (kind : U16) (data : Slice U8) (i : Usize) : Prop
  | other {row : responder.RecordRow} (read : responder.store.Server.record MI s i = ok row)
      (cond : ((row.zone = zone) && (row.kind = kind)) ≠ true)
  | miss {row : responder.RecordRow} {o : Slice U8} {b b1 : Bool}
      (read : responder.store.Server.record MI s i = ok row)
      (cond : ((row.zone = zone) && (row.kind = kind)) = true)
      (octets : responder.store.Server.octets MI s = ok o)
      (owned : responder.store.Server.owned_by MI s i owner 0#usize = ok b)
      (same : responder.store.same_data row.kind o row.data row.data_len data 0#usize
        (Slice.len data) = ok b1)
      (miss : (b && b1) ≠ true)

/-- The walk of `held` from row `i`. -/
def Held (s : responder.Server M Z R B O S X) (zone : Usize) (owner : Slice U8) (kind : U16)
    (data : Slice U8) : Usize → Bool → Prop :=
  Scan s.records_len.val (Held.Pass MI s zone owner kind data)
    (fun i v => v = true ∧ Held.Hit MI s zone owner kind data i) false

private theorem held_step (s : responder.Server M Z R B O S X) (zone : Usize) (owner : Slice U8)
    (kind : U16) (data : Slice U8) (i : Usize) (v : Bool) (hi : i.val < s.records_len.val) :
    responder.store.Server.held_loop MI s zone owner kind data i = ok v ↔
      (v = true ∧ Held.Hit MI s zone owner kind data i) ∨
        (∃ i1 : Usize, ScanPast (Held.Pass MI s zone owner kind data) i i1 (
          responder.store.Server.held_loop MI s zone owner kind data i1 = ok v)) := by
  obtain ⟨i1, hi1, hi1v⟩ := usize_succ_lt i s.records_len hi
  have hlt : i < s.records_len := by scalar_tac
  rw [responder.store.Server.held_loop]
  simp only [hlt, ↓reduceIte]
  constructor
  · intro h
    obtain ⟨row, hrow, h⟩ := bind_ok_iff.mp h
    by_cases hc : ((row.zone = zone) && (row.kind = kind)) = true
    · rw [ite_yes hc] at h
      obtain ⟨o, ho, h⟩ := bind_ok_iff.mp h
      obtain ⟨b, hb, h⟩ := bind_ok_iff.mp h
      obtain ⟨b1, hb1, h⟩ := bind_ok_iff.mp h
      by_cases hm : (b && b1) = true
      · rw [ite_yes hm] at h
        have hm' := hm
        simp only [Bool.and_eq_true] at hm'
        obtain ⟨hbt, hb1t⟩ := hm'
        rw [hbt] at hb
        rw [hb1t] at hb1
        exact Or.inl ⟨(DnsEffect.Lib.ok_inj h).symm, Held.Hit.mk hrow hc ho hb hb1⟩
      · rw [ite_no hm] at h
        obtain ⟨j, hj, h⟩ := bind_ok_iff.mp h
        rw [hi1] at hj
        have hj' := DnsEffect.Lib.ok_inj hj
        subst hj'
        exact Or.inr ⟨i1, { pass := Held.Pass.miss hrow hc ho hb hb1 hm, succ := hi1v, rest := h }⟩
    · rw [ite_no hc] at h
      obtain ⟨j, hj, h⟩ := bind_ok_iff.mp h
      rw [hi1] at hj
      have hj' := DnsEffect.Lib.ok_inj hj
      subst hj'
      exact Or.inr ⟨i1, { pass := Held.Pass.other hrow hc, succ := hi1v, rest := h }⟩
  · rintro (⟨rfl, hit⟩ | ⟨j, hpast⟩)
    · cases hit with
      | mk hrow hc ho hb hb1 =>
        simp only [hrow, bind_ok, ite_yes hc, ho, hb, hb1, Bool.and_self, ↓reduceIte]
    · have pass := hpast.pass; have hj := hpast.succ; have hf := hpast.rest
      have he : j = i1 := usize_eq (hj.trans hi1v.symm)
      subst he
      cases pass with
      | other hrow hc =>
        simp only [hrow, bind_ok, ite_no hc, hi1, hf]
      | miss hrow hc ho hb hb1 hm =>
        simp only [hrow, bind_ok, ite_yes hc, ho, hb, hb1, ite_no hm, hi1, hf]

private theorem held_stop (s : responder.Server M Z R B O S X) (zone : Usize) (owner : Slice U8)
    (kind : U16) (data : Slice U8) (i : Usize) (hi : s.records_len.val ≤ i.val) :
    responder.store.Server.held_loop MI s zone owner kind data i = ok false := by
  rw [responder.store.Server.held_loop]
  have : ¬ i < s.records_len := by simp only [UScalar.lt_equiv]; omega
  simp [this]

/-- The effect of `Server::held`: its walk from row 0. -/
theorem held_effect (s : responder.Server M Z R B O S X) (zone : Usize) (owner : Slice U8)
    (kind : U16) (data : Slice U8) (v : Bool) :
    responder.store.Server.held MI s zone owner kind data = ok v ↔
      Held MI s zone owner kind data 0#usize v :=
  scan_effect _ _ _ _ (fun i => responder.store.Server.held_loop MI s zone owner kind data i)
    (fun i v hi => held_step MI s zone owner kind data i v hi)
    (fun i hi => held_stop MI s zone owner kind data i hi) 0#usize v

end DnsEffect.Responder.Store
