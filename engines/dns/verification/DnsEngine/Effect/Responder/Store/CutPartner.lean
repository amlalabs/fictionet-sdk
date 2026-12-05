import DnsEngine.Effect.Responder.Store.Scan

/-! # `Server::cut_partner`, the one place proofs read it

`cut_partner` places a record of TYPE `kind` owned by `owner`, added to zone
`zone`, by the zone of `zone`'s CLASS closest above the owner (`best_zone`):

* none: `Outside`;
* another zone, whose origin is the owner (`zones::same_name`) and which
  `zone` delegates (`delegating`): as `delegation_data` says; else `Outside`;
* `zone` itself: for an NS record at its origin, the zone that delegates it
  (`Ok (delegating zone)`); else `Ok none`.

`cut_partner_effect` states it as `CutPartner.Run`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsEffect.Responder.Store

variable {M Z R B O S X : Type} (MI : responder.Memory M Z R B O S X)

/-- Zone row `zone` read (`zr`), the closest zone above the owner (`best`) and the octets (`o`). -/
inductive CutPartner.Found (s : responder.Server M Z R B O S X) (zone : Usize) (owner : Slice U8) :
    responder.ZoneRow → Usize → Slice U8 → Prop
  | mk {zr : responder.ZoneRow} {best : Usize} {o : Slice U8}
      (read : responder.store.Server.zone MI s zone = ok zr)
      (closest : responder.store.Server.best_zone MI s owner 0#usize zr.class = ok (some best))
      (octets : responder.store.Server.octets MI s = ok o) :
      CutPartner.Found s zone owner zr best o

/-- Zone row `best` read, and whether its origin is the owner. -/
inductive CutPartner.Inner (s : responder.Server M Z R B O S X) (owner : Slice U8) (best : Usize)
    (o : Slice U8) : Bool → Prop
  | mk {zr1 : responder.ZoneRow} {apex : Bool}
      (read : responder.store.Server.zone MI s best = ok zr1)
      (test : zones.same_name o zr1.origin owner 0#usize = ok apex) :
      CutPartner.Inner s owner best o apex

/-- What `cut_partner` answers. -/
inductive CutPartner.Run (s : responder.Server M Z R B O S X) (zone : Usize) (owner : Slice U8)
    (kind : U16) : core.result.Result (Option Usize) responder.Refusal → Prop
  | noZone {zr : responder.ZoneRow} (read : responder.store.Server.zone MI s zone = ok zr)
      (closest : responder.store.Server.best_zone MI s owner 0#usize zr.class = ok none) :
      CutPartner.Run s zone owner kind (core.result.Result.Err responder.Refusal.Outside)
  | notApex {zr : responder.ZoneRow} {best : Usize} {o : Slice U8}
      (found : CutPartner.Found MI s zone owner zr best o) (other : (best != zone) = true)
      (inner : CutPartner.Inner MI s owner best o false) :
      CutPartner.Run s zone owner kind (core.result.Result.Err responder.Refusal.Outside)
  | notDelegated {zr : responder.ZoneRow} {best : Usize} {o : Slice U8}
      (found : CutPartner.Found MI s zone owner zr best o) (other : (best != zone) = true)
      (inner : CutPartner.Inner MI s owner best o true)
      (outer : responder.store.Server.delegating MI s best = ok none) :
      CutPartner.Run s zone owner kind (core.result.Result.Err responder.Refusal.Outside)
  | otherOuter {zr : responder.ZoneRow} {best outer : Usize} {o : Slice U8}
      (found : CutPartner.Found MI s zone owner zr best o) (other : (best != zone) = true)
      (inner : CutPartner.Inner MI s owner best o true)
      (delegates : responder.store.Server.delegating MI s best = ok (some outer))
      (notZone : ¬ outer = zone) :
      CutPartner.Run s zone owner kind (core.result.Result.Err responder.Refusal.Outside)
  | delegated {zr : responder.ZoneRow} {best outer : Usize} {o : Slice U8}
      {v : core.result.Result (Option Usize) responder.Refusal}
      (found : CutPartner.Found MI s zone owner zr best o) (other : (best != zone) = true)
      (inner : CutPartner.Inner MI s owner best o true)
      (delegates : responder.store.Server.delegating MI s best = ok (some outer))
      (isZone : outer = zone) (place : responder.store.delegation_data kind best = ok v) :
      CutPartner.Run s zone owner kind v
  | apexNs {zr : responder.ZoneRow} {best : Usize} {o : Slice U8} {apex : Bool} {d : Option Usize}
      (found : CutPartner.Found MI s zone owner zr best o) (own : (best != zone) ≠ true)
      (test : zones.same_name o zr.origin owner 0#usize = ok apex)
      (ns : ((kind = responder.store.NS) && apex) = true)
      (delegates : responder.store.Server.delegating MI s zone = ok d) :
      CutPartner.Run s zone owner kind (core.result.Result.Ok d)
  | own {zr : responder.ZoneRow} {best : Usize} {o : Slice U8} {apex : Bool}
      (found : CutPartner.Found MI s zone owner zr best o) (own : (best != zone) ≠ true)
      (test : zones.same_name o zr.origin owner 0#usize = ok apex)
      (notNs : ((kind = responder.store.NS) && apex) ≠ true) :
      CutPartner.Run s zone owner kind (core.result.Result.Ok none)

/-- The effect of `Server::cut_partner`. -/
theorem cut_partner_effect (s : responder.Server M Z R B O S X) (zone : Usize) (owner : Slice U8)
    (kind : U16) (r : core.result.Result (Option Usize) responder.Refusal) :
    responder.store.Server.cut_partner MI s zone owner kind = ok r ↔
      CutPartner.Run MI s zone owner kind r := by
  unfold responder.store.Server.cut_partner
  constructor
  · intro h
    obtain ⟨zr, hzr, h⟩ := bind_ok_iff.mp h
    obtain ⟨ob, hob, h⟩ := bind_ok_iff.mp h
    cases ob with
    | none =>
      rw [← DnsEffect.Lib.ok_inj h]
      exact CutPartner.Run.noZone hzr hob
    | some best =>
      obtain ⟨o, ho, h⟩ := bind_ok_iff.mp h
      have found := CutPartner.Found.mk hzr hob ho
      by_cases hne : (best != zone) = true
      · rw [ite_yes hne] at h
        obtain ⟨zr1, hzr1, h⟩ := bind_ok_iff.mp h
        obtain ⟨ap, hap, h⟩ := bind_ok_iff.mp h
        have inner := CutPartner.Inner.mk hzr1 hap
        cases ap
        · rw [ite_no Bool.false_ne_true] at h
          rw [← DnsEffect.Lib.ok_inj h]
          exact CutPartner.Run.notApex found hne inner
        · rw [ite_yes rfl] at h
          obtain ⟨od, hod, h⟩ := bind_ok_iff.mp h
          cases od with
          | none =>
            rw [← DnsEffect.Lib.ok_inj h]
            exact CutPartner.Run.notDelegated found hne inner hod
          | some outer =>
            by_cases hz : outer = zone
            · have h' : responder.store.delegation_data kind best = ok r := by
                rw [← h]; exact (ite_yes hz).symm
              exact CutPartner.Run.delegated found hne inner hod hz h'
            · have h' : ok (core.result.Result.Err responder.Refusal.Outside) = ok r := by
                rw [← h]; exact (ite_no hz).symm
              rw [← DnsEffect.Lib.ok_inj h']
              exact CutPartner.Run.otherOuter found hne inner hod hz
      · rw [ite_no hne] at h
        obtain ⟨ap, hap, h⟩ := bind_ok_iff.mp h
        by_cases hns : ((kind = responder.store.NS) && ap) = true
        · rw [ite_yes hns] at h
          obtain ⟨d, hd, h⟩ := bind_ok_iff.mp h
          rw [← DnsEffect.Lib.ok_inj h]
          exact CutPartner.Run.apexNs found hne hap hns hd
        · rw [ite_no hns] at h
          rw [← DnsEffect.Lib.ok_inj h]
          exact CutPartner.Run.own found hne hap hns
  · intro hr
    cases hr with
    | noZone hzr hob => simp only [hzr, bind_ok, hob]
    | notApex found hne inner =>
      cases found with
      | mk hzr hob ho =>
        cases inner with
        | mk hzr1 hap =>
          simp only [hzr, bind_ok, hob, ho, ite_yes hne, hzr1, hap, Bool.false_eq_true, ↓reduceIte]
    | notDelegated found hne inner hod =>
      cases found with
      | mk hzr hob ho =>
        cases inner with
        | mk hzr1 hap => simp only [hzr, bind_ok, hob, ho, ite_yes hne, hzr1, hap, ↓reduceIte, hod]
    | otherOuter found hne inner hod hz =>
      cases found with
      | mk hzr hob ho =>
        cases inner with
        | mk hzr1 hap =>
          simp only [hzr, bind_ok, hob, ho, ite_yes hne, hzr1, hap, ↓reduceIte, hod, ite_no hz]
    | delegated found hne inner hod hz hv =>
      cases found with
      | mk hzr hob ho =>
        cases inner with
        | mk hzr1 hap =>
          simp only [hzr, bind_ok, hob, ho, ite_yes hne, hzr1, hap, ↓reduceIte, hod, ite_yes hz, hv]
    | apexNs found hne hap hns hd =>
      cases found with
      | mk hzr hob ho => simp only [hzr, bind_ok, hob, ho, ite_no hne, hap, ite_yes hns, hd]
    | own found hne hap hns =>
      cases found with
      | mk hzr hob ho => simp only [hzr, bind_ok, hob, ho, ite_no hne, hap, ite_no hns]

end DnsEffect.Responder.Store
