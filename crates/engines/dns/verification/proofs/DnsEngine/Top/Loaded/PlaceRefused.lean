import DnsEngine.Lemmas.Responder.Lookup.Chain.Visited
import DnsEngine.Lemmas.Responder.Store.ZonePlace
import DnsEngine.Top.Loaded.InZone

/-! # Why there is no place for a new zone -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderStore
open DnsResponderStoreShare (below_eqv below_total below_of_length)

set_option autoImplicit false

namespace DnsLoaded

variable {M Z R B O S X : Type} {MI : responder.Memory M Z R B O S X}

/-- Why the server `s` has no place for a zone with the origin `on` and this CLASS. -/
inductive PlaceFault (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X) (on : Dns.Name) (cls : Fin (2 ^ 16)) :
    responder.Refusal → Prop
  | twice {k : Nat} (inUse : k < (zoneRows MI s).length) (rclass : clOf MI s k = cls) (origin : Dns.Name.Equiv on (orgOf MI s k)) :
      PlaceFault MI s on cls .Conflict
  | notDelegated {k : Nat} (inUse : k < (zoneRows MI s).length) (rclass : clOf MI s k = cls)
      (above : Lowest Below (apexes (zoneRows MI s).length (orgOf MI s) (clOf MI s)) (orgOf MI s k, clOf MI s k) on)
      (none : ∀ cut ∈ cutsAt MI s k, ¬ Dns.Name.AtOrBelow on cut) : PlaceFault MI s on cls .Outside
  | taken {k : Nat} {x : Dns.RR} (inUse : k < (zoneRows MI s).length) (rclass : clOf MI s k = cls)
      (above : ¬ Dns.Name.AtOrBelow (orgOf MI s k) on) (mem : x ∈ zoneRRs MI s k) (below : Dns.Name.AtOrBelow x.name on)
      (notNs : x.type.val ≠ Dns.RRType.ns) (notDs : ¬ (x.type.val = 43 ∧ Dns.Name.Equiv x.name on)) : PlaceFault MI s on cls .Outside

theorem zone_place_refused (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config} {s : responder.Server M Z R B O S X}
    {w : Option Nat} (good : StoreGoodW MI w config s) {origin : Slice U8} {on : Dns.Name} (valid : on.Valid) (wire : wireOf origin.val = on.flat)
    {cls : U16} {why : responder.Refusal} (run : responder.store.Server.zone_place_ok MI s origin cls = ok (.Err why)) :
    PlaceFault MI s on (fin16 cls) why := by
  have here : (origin.val.drop (0#usize).val).map (fun c : U8 => UInt8.ofBitVec c.bv) = on.flat ++ [] := by simpa [wireOf] using wire
  have hasData (data : responder.store.Server.data_below MI s origin cls = ok true) : PlaceFault MI s on (fin16 cls) .Outside := by
    obtain ⟨_, run, is⟩ := data_below_rows MI hlaw good origin cls on valid here
    obtain ⟨j, _, x, inUse, reads, isClass, ⟨below, above⟩, notPart⟩ := is.mp (DnsEffect.Lib.ok_inj (run.symm.trans data))
    obtain ⟨type, rclass, -⟩ := rrOf_fields reads
    obtain ⟨zoneInUse, _⟩ := zone_of_row MI good inUse
    have mem : x ∈ zoneRRs MI s _ := (mem_zoneRRs MI s _ x).mpr ⟨j, inUse, rfl, reads⟩
    rw [not_or, not_and] at notPart
    refine .taken zoneInUse (((base_of MI good).inZone _ zoneInUse x mem).1.symm.trans (rclass.trans (congrArg fin16 isClass))) above mem below
      (fun is => notPart.1 (UScalar.eq_of_val_eq ?_)) fun is => notPart.2 (UScalar.eq_of_val_eq ?_) is.2
    · rw [NS_val, ← fin16_val, ← type, is]; rfl
    · rw [DS_val, ← fin16_val, ← type, is.1]
  cases (DnsEffect.Responder.Store.zone_place_ok_effect ..).mp run with
  | topData _ data => exact hasData data
  | delegatedData _ _ _ data => exact hasData data
  | @apex p best outer =>
    have closest := (best_zone_max MI hlaw good origin 0#usize on [] valid here cls _ best).1 p rfl
    exact .twice closest.lt closest.cls_eq (eqv_symm ((place_apex MI hlaw good valid wire closest.lt outer).mp rfl))
  | @notDelegated p best outer cut =>
    have closest := (best_zone_max MI hlaw good origin 0#usize on [] valid here cls _ best).1 p rfl
    have apart : ¬ Dns.Name.Equiv (orgOf MI s p.val) on := mt (place_apex MI hlaw good valid wire closest.lt outer).mpr (by simp)
    refine .notDelegated closest.lt closest.cls_eq ⟨⟨closest.below, fun same => apart (eqv_symm same)⟩, ?_⟩ ?_
    · rintro _ mem rclass ⟨under, -⟩
      obtain ⟨k, inUse, rfl⟩ := apexes_mem.mp mem
      have longest := closest.most k inUse (rclass.trans closest.cls_eq) under
      exact (below_total closest.below under).elim id fun lower => below_eqv (eqv_symm (below_of_length lower longest))
    · rw [cutsAt_eq MI s closest.lt]
      exact DnsResponderLookupChain.cut_of_none MI hlaw good p (zoneRows_length MI good ▸ closest.lt) origin 0#usize on [] valid here closest.lt cut

end DnsLoaded
