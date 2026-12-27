import DnsEngine.Effect.Responder.Store.Scan

/-! # `Server::delegating`, the one place proofs read it

The walk of `delegating` over the record rows: it answers the zone of the
first NS row of another zone than `zone`, of the zone row `z`'s CLASS, owned
by `z`'s origin; none past the last row. `delegating_walk_effect` states the walk as a `Scan` whose index steps are
`Delegating.Hit` (the row answers) and `Delegating.Pass` (the walk goes on). -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsEffect.Responder.Store

variable {M Z R B O S X : Type} (MI : responder.Memory M Z R B O S X)

/-- Row `i` is an NS row of another zone in `z`'s CLASS owned by `z`'s origin. -/
inductive Delegating.Hit (s : responder.Server M Z R B O S X) (zone : Usize) (z : responder.ZoneRow) (i : Usize) :
    Option Usize → Prop
  | mk {row : responder.RecordRow} {o : Slice U8}
      (read : responder.store.Server.record MI s i = ok row) (cond : (((row.zone != zone) && (row.kind = responder.store.NS)) && (row.class = z.class)) = true)
      (octets : responder.store.Server.octets MI s = ok o) (test : zones.same_name o row.owner o z.origin = ok true) :
      Delegating.Hit s zone z i (some row.zone)

/-- Row `i` is not an NS row of another zone in `z`'s CLASS, or not owned by its origin. -/
inductive Delegating.Pass (s : responder.Server M Z R B O S X) (zone : Usize) (z : responder.ZoneRow) (i : Usize) : Prop
  | other {row : responder.RecordRow} (read : responder.store.Server.record MI s i = ok row)
      (cond : (((row.zone != zone) && (row.kind = responder.store.NS)) && (row.class = z.class)) ≠ true)
  | miss {row : responder.RecordRow} {o : Slice U8}
      (read : responder.store.Server.record MI s i = ok row) (cond : (((row.zone != zone) && (row.kind = responder.store.NS)) && (row.class = z.class)) = true)
      (octets : responder.store.Server.octets MI s = ok o) (test : zones.same_name o row.owner o z.origin = ok false)

/-- The walk of `delegating` from row `i`. -/
def Delegating (s : responder.Server M Z R B O S X) (zone : Usize) (z : responder.ZoneRow) : Usize → Option Usize → Prop :=
  Scan s.records_len.val (Delegating.Pass MI s zone z)
    (fun i v => Delegating.Hit MI s zone z i v) none

private theorem delegating_walk_step (s : responder.Server M Z R B O S X) (zone : Usize) (z : responder.ZoneRow) (i : Usize) (v : Option Usize)
    (hi : i.val < s.records_len.val) :
    responder.store.Server.delegating_loop MI s zone z i = ok v ↔
      Delegating.Hit MI s zone z i v ∨
        (∃ i1 : Usize, ScanPast (Delegating.Pass MI s zone z) i i1 (
          responder.store.Server.delegating_loop MI s zone z i1 = ok v)) := by
  obtain ⟨i1, hi1, hi1v⟩ := usize_succ_lt i s.records_len hi
  have hlt : i < s.records_len := by scalar_tac
  rw [responder.store.Server.delegating_loop]
  simp only [hlt, ↓reduceIte]
  constructor
  · intro h
    obtain ⟨row, hrow, h⟩ := bind_ok_iff.mp h
    by_cases hc : (((row.zone != zone) && (row.kind = responder.store.NS)) && (row.class = z.class)) = true
    · rw [ite_yes hc] at h
      obtain ⟨o, ho, h⟩ := bind_ok_iff.mp h
      obtain ⟨b, hb, h⟩ := bind_ok_iff.mp h
      cases b
      · rw [ite_no Bool.false_ne_true] at h
        obtain ⟨j, hj, h⟩ := bind_ok_iff.mp h
        rw [hi1] at hj
        have hj' := DnsEffect.Lib.ok_inj hj
        subst hj'
        exact Or.inr ⟨i1, { pass := Delegating.Pass.miss hrow hc ho hb, succ := hi1v, rest := h }⟩
      · rw [ite_yes rfl] at h
        rw [← DnsEffect.Lib.ok_inj h]; exact Or.inl (Delegating.Hit.mk hrow hc ho hb)
    · rw [ite_no hc] at h
      obtain ⟨j, hj, h⟩ := bind_ok_iff.mp h
      rw [hi1] at hj
      have hj' := DnsEffect.Lib.ok_inj hj
      subst hj'
      exact Or.inr ⟨i1, { pass := Delegating.Pass.other hrow hc, succ := hi1v, rest := h }⟩
  · rintro (hit | ⟨j, hpast⟩)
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

private theorem delegating_walk_stop (s : responder.Server M Z R B O S X) (zone : Usize) (z : responder.ZoneRow) (i : Usize)
    (hi : s.records_len.val ≤ i.val) : responder.store.Server.delegating_loop MI s zone z i = ok none := by
  rw [responder.store.Server.delegating_loop]
  have : ¬ i < s.records_len := by simp only [UScalar.lt_equiv]; omega
  simp [this]

/-- The walk of `delegating`'s loop from row 0, for the zone row `z` it read. -/
theorem delegating_loop_effect (s : responder.Server M Z R B O S X) (zone : Usize)
    (z : responder.ZoneRow) (v : Option Usize) :
    responder.store.Server.delegating_loop MI s zone z 0#usize = ok v ↔ Delegating MI s zone z 0#usize v :=
  scan_effect _ _ _ _ (fun i => responder.store.Server.delegating_loop MI s zone z i)
    (fun i v hi => delegating_walk_step MI s zone z i v hi)
    (fun i hi => delegating_walk_stop MI s zone z i hi) 0#usize v

/-- The effect of `Server::delegating`: it reads zone row `zone` and walks the
rows for an NS row of another zone at that origin. -/
theorem delegating_effect (s : responder.Server M Z R B O S X) (zone : Usize) (v : Option Usize) :
    responder.store.Server.delegating MI s zone = ok v ↔
      ∃ z, responder.store.Server.zone MI s zone = ok z ∧ Delegating MI s zone z 0#usize v := by
  unfold responder.store.Server.delegating
  constructor
  · intro h
    obtain ⟨z, hz, h⟩ := bind_ok_iff.mp h
    exact ⟨z, hz, (delegating_loop_effect MI s zone z v).mp h⟩
  · rintro ⟨z, hz, h⟩
    rw [hz, bind_ok]
    exact (delegating_loop_effect MI s zone z v).mpr h

end DnsEffect.Responder.Store
