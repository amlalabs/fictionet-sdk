import DnsEngine.Effect.Responder.Store.Scan

/-! # `Server::zone_place_ok`, the one place proofs read it

`zone_place_ok` is whether `origin` may become a zone of CLASS `class`. With
no zone of the class above it (`best_zone`), it is refused as `Outside` when
another zone holds data at or below it other than a cut's NS and DS records
(`data_below`). Under a zone `p`, it is refused as `Conflict` when it is
`p`'s origin (`zones::same_name`), as `Outside` when `p` has no cut above it
(`cut_of`), and else as `data_below` says. `zone_place_ok_effect` states it
as `ZonePlaceOk.Run`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsEffect.Responder.Store

variable {M Z R B O S X : Type} (MI : responder.Memory M Z R B O S X)

/-- Zone `p` (the closest above `origin`) read, and whether `origin` is its origin. -/
inductive ZonePlaceOk.Outer (s : responder.Server M Z R B O S X) (origin : Slice U8) (p : Usize) :
    Bool → Prop
  | mk {o : Slice U8} {zr : responder.ZoneRow} {same : Bool}
      (octets : responder.store.Server.octets MI s = ok o)
      (read : responder.store.Server.zone MI s p = ok zr)
      (apex : zones.same_name o zr.origin origin 0#usize = ok same) :
      ZonePlaceOk.Outer s origin p same

/-- What `zone_place_ok` answers. -/
inductive ZonePlaceOk.Run (s : responder.Server M Z R B O S X) (origin : Slice U8) («class» : U16) :
    core.result.Result Unit responder.Refusal → Prop
  | topData (best : responder.store.Server.best_zone MI s origin 0#usize «class» = ok none)
      (data : responder.store.Server.data_below MI s origin 0#usize «class» none true = ok true) :
      ZonePlaceOk.Run s origin «class» (core.result.Result.Err responder.Refusal.Outside)
  | topClear (best : responder.store.Server.best_zone MI s origin 0#usize «class» = ok none)
      (data : responder.store.Server.data_below MI s origin 0#usize «class» none true = ok false) :
      ZonePlaceOk.Run s origin «class» (core.result.Result.Ok ())
  | apex {p : Usize} (best : responder.store.Server.best_zone MI s origin 0#usize «class» = ok (some p))
      (outer : ZonePlaceOk.Outer MI s origin p true) :
      ZonePlaceOk.Run s origin «class» (core.result.Result.Err responder.Refusal.Conflict)
  | notDelegated {p : Usize}
      (best : responder.store.Server.best_zone MI s origin 0#usize «class» = ok (some p))
      (outer : ZonePlaceOk.Outer MI s origin p false)
      (cut : responder.store.Server.cut_of MI s p origin 0#usize = ok none) :
      ZonePlaceOk.Run s origin «class» (core.result.Result.Err responder.Refusal.Outside)
  | delegatedData {p c : Usize}
      (best : responder.store.Server.best_zone MI s origin 0#usize «class» = ok (some p))
      (outer : ZonePlaceOk.Outer MI s origin p false)
      (cut : responder.store.Server.cut_of MI s p origin 0#usize = ok (some c))
      (data : responder.store.Server.data_below MI s origin 0#usize «class» none true = ok true) :
      ZonePlaceOk.Run s origin «class» (core.result.Result.Err responder.Refusal.Outside)
  | delegatedClear {p c : Usize}
      (best : responder.store.Server.best_zone MI s origin 0#usize «class» = ok (some p))
      (outer : ZonePlaceOk.Outer MI s origin p false)
      (cut : responder.store.Server.cut_of MI s p origin 0#usize = ok (some c))
      (data : responder.store.Server.data_below MI s origin 0#usize «class» none true = ok false) :
      ZonePlaceOk.Run s origin «class» (core.result.Result.Ok ())

/-- The effect of `Server::zone_place_ok`. -/
theorem zone_place_ok_effect (s : responder.Server M Z R B O S X) (origin : Slice U8) («class» : U16)
    (r : core.result.Result Unit responder.Refusal) :
    responder.store.Server.zone_place_ok MI s origin «class» = ok r ↔
      ZonePlaceOk.Run MI s origin «class» r := by
  unfold responder.store.Server.zone_place_ok
  constructor
  · intro h
    obtain ⟨best, hbest, h⟩ := bind_ok_iff.mp h
    cases best with
    | none =>
      obtain ⟨b, hb, h⟩ := bind_ok_iff.mp h
      cases b
      · rw [ite_no Bool.false_ne_true] at h
        rw [← DnsEffect.Lib.ok_inj h]
        exact ZonePlaceOk.Run.topClear hbest hb
      · rw [ite_yes rfl] at h
        rw [← DnsEffect.Lib.ok_inj h]
        exact ZonePlaceOk.Run.topData hbest hb
    | some p =>
      obtain ⟨o, ho, h⟩ := bind_ok_iff.mp h
      obtain ⟨zr, hzr, h⟩ := bind_ok_iff.mp h
      obtain ⟨same, hsame, h⟩ := bind_ok_iff.mp h
      have outer := ZonePlaceOk.Outer.mk ho hzr hsame
      cases same
      · rw [ite_no Bool.false_ne_true] at h
        obtain ⟨c, hc, h⟩ := bind_ok_iff.mp h
        obtain ⟨d, hd, h⟩ := bind_ok_iff.mp h
        cases c with
        | none =>
          have e : d = false := (DnsEffect.Lib.ok_inj hd).symm
          subst e
          rw [ite_no Bool.false_ne_true] at h
          rw [← DnsEffect.Lib.ok_inj h]
          exact ZonePlaceOk.Run.notDelegated hbest outer hc
        | some c =>
          have e : d = true := (DnsEffect.Lib.ok_inj hd).symm
          subst e
          rw [ite_yes rfl] at h
          obtain ⟨b1, hb1, h⟩ := bind_ok_iff.mp h
          cases b1
          · rw [ite_no Bool.false_ne_true] at h
            rw [← DnsEffect.Lib.ok_inj h]
            exact ZonePlaceOk.Run.delegatedClear hbest outer hc hb1
          · rw [ite_yes rfl] at h
            rw [← DnsEffect.Lib.ok_inj h]
            exact ZonePlaceOk.Run.delegatedData hbest outer hc hb1
      · rw [ite_yes rfl] at h
        rw [← DnsEffect.Lib.ok_inj h]
        exact ZonePlaceOk.Run.apex hbest outer
  · intro hr
    cases hr with
    | topData hbest hb => simp only [hbest, bind_ok, hb, ↓reduceIte]
    | topClear hbest hb => simp only [hbest, bind_ok, hb, Bool.false_eq_true, ↓reduceIte]
    | apex hbest outer =>
      cases outer with
      | mk ho hzr hsame => simp only [hbest, bind_ok, ho, hzr, hsame, ↓reduceIte]
    | notDelegated hbest outer hc =>
      cases outer with
      | mk ho hzr hsame =>
        simp only [hbest, bind_ok, ho, hzr, hsame, Bool.false_eq_true, ↓reduceIte, hc]
    | delegatedData hbest outer hc hb1 =>
      cases outer with
      | mk ho hzr hsame =>
        simp only [hbest, bind_ok, ho, hzr, hsame, Bool.false_eq_true, ↓reduceIte, hc, hb1]
    | delegatedClear hbest outer hc hb1 =>
      cases outer with
      | mk ho hzr hsame =>
        simp only [hbest, bind_ok, ho, hzr, hsame, Bool.false_eq_true, ↓reduceIte, hc, hb1]

end DnsEffect.Responder.Store
