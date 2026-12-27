import DnsEngine.Effect.Responder.Store.Scan

/-! # `Server::shares_cut`, the one place proofs read it

`shares_cut` reads record row `i`: false when it is not an NS row of CLASS
`class`; true when the name `x` owns it (`owned_by`); false when the origin of
its own zone does not (`zones::same_name`) or that zone is not directly inside `x`
(`directly_inside`); and else whether zone `outer`, if any, holds no NS row of
that owner (`first_at`). `shares_cut_effect` states it as `SharesCut.Run`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsEffect.Responder.Store

variable {M Z R B O S X : Type} (MI : responder.Memory M Z R B O S X)

/-- An NS row of the CLASS that `x` does not own, and whether its zone's
origin owns it. -/
inductive SharesCut.Apex (s : responder.Server M Z R B O S X) (i : Usize) (x : Slice U8)
    («class» : U16) (row : responder.RecordRow) : Bool → Prop
  | mk {o : Slice U8} {zr : responder.ZoneRow} {apex : Bool}
      (read : responder.store.Server.record MI s i = ok row)
      (cond : ((row.kind != responder.store.NS) || (row.class != «class»)) ≠ true)
      (notOwned : responder.store.Server.owned_by MI s i x 0#usize = ok false)
      (octets : responder.store.Server.octets MI s = ok o)
      (zone : responder.store.Server.zone MI s row.zone = ok zr)
      (same : zones.same_name o row.owner o zr.origin = ok apex) :
      SharesCut.Apex s i x «class» row apex

/-- Whether zone `outer`, if any, holds no NS row owned as `row` is. -/
inductive SharesCut.Free (s : responder.Server M Z R B O S X) (row : responder.RecordRow) :
    Option Usize → Bool → Prop
  | noOuter : SharesCut.Free s row none true
  | outer {p : Usize} {o : Slice U8} {r : Option Usize}
      (octets : responder.store.Server.octets MI s = ok o)
      (first : responder.store.Server.first_at MI s p o row.owner (some responder.store.NS) = ok r) :
      SharesCut.Free s row (some p) (core.option.Option.is_none r)

/-- What `shares_cut` answers. -/
inductive SharesCut.Run (s : responder.Server M Z R B O S X) (i : Usize) (x : Slice U8)
    («class» : U16) (outer : Option Usize) : Bool → Prop
  | other {row : responder.RecordRow} (read : responder.store.Server.record MI s i = ok row)
      (cond : ((row.kind != responder.store.NS) || (row.class != «class»)) = true) :
      SharesCut.Run s i x «class» outer false
  | owned {row : responder.RecordRow} (read : responder.store.Server.record MI s i = ok row)
      (cond : ((row.kind != responder.store.NS) || (row.class != «class»)) ≠ true)
      (owned : responder.store.Server.owned_by MI s i x 0#usize = ok true) :
      SharesCut.Run s i x «class» outer true
  | elsewhere {row : responder.RecordRow} (apex : SharesCut.Apex MI s i x «class» row false) :
      SharesCut.Run s i x «class» outer false
  | notInside {row : responder.RecordRow} (apex : SharesCut.Apex MI s i x «class» row true)
      (inside : responder.store.Server.directly_inside MI s row.zone x «class» = ok false) :
      SharesCut.Run s i x «class» outer false
  | inner {row : responder.RecordRow} {v : Bool} (apex : SharesCut.Apex MI s i x «class» row true)
      (inside : responder.store.Server.directly_inside MI s row.zone x «class» = ok true)
      (free : SharesCut.Free MI s row outer v) : SharesCut.Run s i x «class» outer v

/-- The effect of `Server::shares_cut`. -/
theorem shares_cut_effect (s : responder.Server M Z R B O S X) (i : Usize) (x : Slice U8)
    («class» : U16) (outer : Option Usize) (v : Bool) :
    responder.store.Server.shares_cut MI s i x «class» outer = ok v ↔
      SharesCut.Run MI s i x «class» outer v := by
  unfold responder.store.Server.shares_cut
  constructor
  · intro h
    obtain ⟨row, hrow, h⟩ := bind_ok_iff.mp h
    by_cases hc : ((row.kind != responder.store.NS) || (row.class != «class»)) = true
    · rw [ite_yes hc] at h
      rw [← DnsEffect.Lib.ok_inj h]
      exact .other hrow hc
    rw [ite_no hc] at h
    obtain ⟨b, hb, h⟩ := bind_ok_iff.mp h
    cases b
    · rw [ite_no Bool.false_ne_true] at h
      obtain ⟨o, ho, h⟩ := bind_ok_iff.mp h
      obtain ⟨zr, hz, h⟩ := bind_ok_iff.mp h
      obtain ⟨b1, hb1, h⟩ := bind_ok_iff.mp h
      have apex := SharesCut.Apex.mk hrow hc hb ho hz hb1
      cases b1
      · rw [ite_no Bool.false_ne_true] at h
        rw [← DnsEffect.Lib.ok_inj h]
        exact .elsewhere apex
      · rw [ite_yes rfl] at h
        obtain ⟨b2, hb2, h⟩ := bind_ok_iff.mp h
        cases b2
        · rw [ite_no Bool.false_ne_true] at h
          rw [← DnsEffect.Lib.ok_inj h]
          exact .notInside apex hb2
        · rw [ite_yes rfl] at h
          cases outer with
          | none => rw [← DnsEffect.Lib.ok_inj h]; exact .inner apex hb2 .noOuter
          | some p =>
            obtain ⟨r, hr, h⟩ := bind_ok_iff.mp h
            rw [← DnsEffect.Lib.ok_inj h]
            exact .inner apex hb2 (.outer ho hr)
    · rw [ite_yes rfl] at h
      rw [← DnsEffect.Lib.ok_inj h]
      exact .owned hrow hc hb
  · intro hr
    cases hr with
    | other hrow hc => simp only [hrow, bind_ok, ite_yes hc]
    | owned hrow hc hb => simp only [hrow, bind_ok, ite_no hc, hb, ↓reduceIte]
    | elsewhere apex =>
      cases apex with
      | mk hrow hc hb ho hz hb1 =>
        simp only [hrow, bind_ok, ite_no hc, hb, ho, hz, hb1, Bool.false_eq_true, ↓reduceIte]
    | notInside apex h =>
      cases apex with
      | mk hrow hc hb ho hz hb1 =>
        simp only [hrow, bind_ok, ite_no hc, hb, ho, hz, hb1, Bool.false_eq_true, ↓reduceIte, h]
    | inner apex h free =>
      cases apex with
      | mk hrow hc hb ho hz hb1 =>
        cases free with
        | noOuter =>
          simp only [hrow, bind_ok, ite_no hc, hb, ho, hz, hb1, Bool.false_eq_true, ↓reduceIte, h]
        | outer ho' hr =>
          rw [ho, ok.injEq] at ho'
          subst ho'
          simp only [hrow, bind_ok, ite_no hc, hb, ho, hz, hb1, Bool.false_eq_true, ↓reduceIte, h, hr]

end DnsEffect.Responder.Store
