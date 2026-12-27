import DnsEngine.Effect.Responder.Store.Scan

/-! # `Server::shares_cut`, the one place proofs read it

`shares_cut` reads record row `i`: false when it is not an NS row of CLASS
`class`; true when the name `x` owns it (`owned_by`); false when the origin of
its own zone does not (`zones::same_name`); and else whether that zone is
directly inside `x` (`directly_inside`). `shares_cut_effect` states it as
`SharesCut.Run`. -/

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

/-- What `shares_cut` answers. -/
inductive SharesCut.Run (s : responder.Server M Z R B O S X) (i : Usize) (x : Slice U8)
    («class» : U16) : Bool → Prop
  | other {row : responder.RecordRow} (read : responder.store.Server.record MI s i = ok row)
      (cond : ((row.kind != responder.store.NS) || (row.class != «class»)) = true) :
      SharesCut.Run s i x «class» false
  | owned {row : responder.RecordRow} (read : responder.store.Server.record MI s i = ok row)
      (cond : ((row.kind != responder.store.NS) || (row.class != «class»)) ≠ true)
      (owned : responder.store.Server.owned_by MI s i x 0#usize = ok true) :
      SharesCut.Run s i x «class» true
  | elsewhere {row : responder.RecordRow} (apex : SharesCut.Apex MI s i x «class» row false) :
      SharesCut.Run s i x «class» false
  | inner {row : responder.RecordRow} {v : Bool} (apex : SharesCut.Apex MI s i x «class» row true)
      (inside : responder.store.Server.directly_inside MI s row.zone x «class» = ok v) :
      SharesCut.Run s i x «class» v

/-- The effect of `Server::shares_cut`. -/
theorem shares_cut_effect (s : responder.Server M Z R B O S X) (i : Usize) (x : Slice U8)
    («class» : U16) (v : Bool) :
    responder.store.Server.shares_cut MI s i x «class» = ok v ↔ SharesCut.Run MI s i x «class» v := by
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
        exact .inner apex h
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
    | inner apex h =>
      cases apex with
      | mk hrow hc hb ho hz hb1 =>
        simp only [hrow, bind_ok, ite_no hc, hb, ho, hz, hb1, Bool.false_eq_true, ↓reduceIte, h]

end DnsEffect.Responder.Store
