import DnsEngine.Effect.Responder.Store.Scan

/-! # `Server::directly_inside`, the one place proofs read it

`directly_inside` is false when zone `k`'s origin is not strictly below the
name `x` (`names::strictly_below`). Else it walks the zone rows in order and
answers false at the first zone of CLASS `class` whose origin is strictly
below `x` and strictly above `k`'s; true past the last row.
`directly_inside_effect` states it as `DirectlyInside.Run`, its walk as a
`Scan` whose index steps are `DirectlyInside.Between` and
`DirectlyInside.Pass`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsEffect.Responder.Store

variable {M Z R B O S X : Type} (MI : responder.Memory M Z R B O S X)

/-- Zone `i` is of the CLASS, its origin strictly below `x` and strictly above
the name at `inner` in `o`. -/
inductive DirectlyInside.Between (s : responder.Server M Z R B O S X) (x : Slice U8) («class» : U16)
    (o : Slice U8) (inner : Usize) (i : Usize) : Prop
  | mk {z : responder.ZoneRow} (read : responder.store.Server.zone MI s i = ok z)
      (cls : z.class = «class»)
      (below : responder.names.strictly_below o z.origin x 0#usize = ok true)
      (above : responder.names.strictly_below o inner o z.origin = ok true)

/-- Zone `i` is not. -/
inductive DirectlyInside.Pass (s : responder.Server M Z R B O S X) (x : Slice U8) («class» : U16)
    (o : Slice U8) (inner : Usize) (i : Usize) : Prop
  | other {z : responder.ZoneRow} (read : responder.store.Server.zone MI s i = ok z)
      (cls : ¬ z.class = «class»)
  | apart {z : responder.ZoneRow} {b b1 : Bool} (read : responder.store.Server.zone MI s i = ok z)
      (cls : z.class = «class»)
      (below : responder.names.strictly_below o z.origin x 0#usize = ok b)
      (above : responder.names.strictly_below o inner o z.origin = ok b1)
      (no : (b && b1) ≠ true)

/-- The walk of `directly_inside` from zone row `i`. -/
def DirectlyInside.Walk (s : responder.Server M Z R B O S X) (x : Slice U8) («class» : U16)
    (o : Slice U8) (inner : Usize) : Usize → Bool → Prop :=
  Scan s.zones_len.val (DirectlyInside.Pass MI s x «class» o inner)
    (fun i v => v = false ∧ DirectlyInside.Between MI s x «class» o inner i) true

/-- What `directly_inside` answers. -/
inductive DirectlyInside.Run (s : responder.Server M Z R B O S X) (k : Usize) (x : Slice U8)
    («class» : U16) : Bool → Prop
  | outside {o : Slice U8} {zr : responder.ZoneRow}
      (octets : responder.store.Server.octets MI s = ok o)
      (read : responder.store.Server.zone MI s k = ok zr)
      (below : responder.names.strictly_below o zr.origin x 0#usize = ok false) :
      DirectlyInside.Run s k x «class» false
  | inside {o : Slice U8} {zr : responder.ZoneRow} {v : Bool}
      (octets : responder.store.Server.octets MI s = ok o)
      (read : responder.store.Server.zone MI s k = ok zr)
      (below : responder.names.strictly_below o zr.origin x 0#usize = ok true)
      (walk : DirectlyInside.Walk MI s x «class» o zr.origin 0#usize v) :
      DirectlyInside.Run s k x «class» v

private theorem directly_inside_step (s : responder.Server M Z R B O S X) (x : Slice U8)
    («class» : U16) (o : Slice U8) (inner : Usize) (i : Usize) (v : Bool)
    (hi : i.val < s.zones_len.val) :
    responder.store.Server.directly_inside_loop MI s x «class» o inner i = ok v ↔
      (v = false ∧ DirectlyInside.Between MI s x «class» o inner i) ∨
        (∃ i1 : Usize, ScanPast (DirectlyInside.Pass MI s x «class» o inner) i i1 (
          responder.store.Server.directly_inside_loop MI s x «class» o inner i1 = ok v)) := by
  obtain ⟨i1, hi1, hi1v⟩ := usize_succ_lt i s.zones_len hi
  have hlt : i < s.zones_len := by scalar_tac
  rw [responder.store.Server.directly_inside_loop]
  simp only [hlt, ↓reduceIte]
  constructor
  · intro h
    obtain ⟨z, hz, h⟩ := bind_ok_iff.mp h
    by_cases hc : z.class = «class»
    · rw [ite_yes hc] at h
      obtain ⟨b, hb, h⟩ := bind_ok_iff.mp h
      obtain ⟨b1, hb1, h⟩ := bind_ok_iff.mp h
      by_cases hm : (b && b1) = true
      · rw [ite_yes hm] at h
        rw [Bool.and_eq_true] at hm
        rw [hm.1] at hb
        rw [hm.2] at hb1
        exact Or.inl ⟨(DnsEffect.Lib.ok_inj h).symm, .mk hz hc hb hb1⟩
      · rw [ite_no hm, hi1, bind_ok] at h
        exact Or.inr ⟨i1, { pass := .apart hz hc hb hb1 hm, succ := hi1v, rest := h }⟩
    · rw [ite_no hc, hi1, bind_ok] at h
      exact Or.inr ⟨i1, { pass := .other hz hc, succ := hi1v, rest := h }⟩
  · rintro (⟨rfl, hit⟩ | ⟨j, hpast⟩)
    · cases hit with
      | mk hz hc hb hb1 => simp only [hz, bind_ok, ite_yes hc, hb, hb1, Bool.and_self, ↓reduceIte]
    · have he : j = i1 := usize_eq (hpast.succ.trans hi1v.symm)
      subst he
      cases hpast.pass with
      | other hz hc => simp only [hz, bind_ok, ite_no hc, hi1, hpast.rest]
      | apart hz hc hb hb1 hm =>
        simp only [hz, bind_ok, ite_yes hc, hb, hb1, ite_no hm, hi1, hpast.rest]

private theorem directly_inside_stop (s : responder.Server M Z R B O S X) (x : Slice U8)
    («class» : U16) (o : Slice U8) (inner : Usize) (i : Usize) (hi : s.zones_len.val ≤ i.val) :
    responder.store.Server.directly_inside_loop MI s x «class» o inner i = ok true := by
  rw [responder.store.Server.directly_inside_loop]
  have : ¬ i < s.zones_len := by simp only [UScalar.lt_equiv]; omega
  simp [this]

/-- The effect of `Server::directly_inside`. -/
theorem directly_inside_effect (s : responder.Server M Z R B O S X) (k : Usize) (x : Slice U8)
    («class» : U16) (v : Bool) :
    responder.store.Server.directly_inside MI s k x «class» = ok v ↔
      DirectlyInside.Run MI s k x «class» v := by
  have walk := fun (o : Slice U8) (inner : Usize) =>
    scan_effect _ _ _ _ (fun i => responder.store.Server.directly_inside_loop MI s x «class» o inner i)
      (fun i v hi => directly_inside_step MI s x «class» o inner i v hi)
      (fun i hi => directly_inside_stop MI s x «class» o inner i hi) 0#usize v
  unfold responder.store.Server.directly_inside
  constructor
  · intro h
    obtain ⟨o, ho, h⟩ := bind_ok_iff.mp h
    obtain ⟨zr, hz, h⟩ := bind_ok_iff.mp h
    obtain ⟨b, hb, h⟩ := bind_ok_iff.mp h
    cases b
    · rw [ite_no Bool.false_ne_true] at h
      rw [← DnsEffect.Lib.ok_inj h]
      exact .outside ho hz hb
    · rw [ite_yes rfl] at h
      exact .inside ho hz hb ((walk o zr.origin).mp h)
  · intro hr
    cases hr with
    | outside ho hz hb => simp only [ho, hz, hb, bind_ok, Bool.false_eq_true, ↓reduceIte]
    | inside ho hz hb hw =>
      simp only [ho, hz, hb, bind_ok, ↓reduceIte]
      exact (walk _ _).mpr hw

end DnsEffect.Responder.Store
