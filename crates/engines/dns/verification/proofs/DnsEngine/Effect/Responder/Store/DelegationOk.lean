import DnsEngine.Effect.Responder.Store.Scan

/-! # `Server::delegation_ok`, the one place proofs read it

`delegation_ok` refuses, in order: a record that puts a DNAME and an NS
record of zone `zone` at one owner below its origin (`dname_at_cut`, RFC
6672 2.3) as `Conflict`; a DS record at a name that is not a cut of the zone
(`is_cut`) as `Outside`; and an NS record strictly below the zone's origin
(`names::strictly_below`) with a DS record of the zone strictly below it
(`ds_below`) as `Conflict` (RFC 4034 5).
`delegation_ok_effect` states it as `DelegationOk.Run`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsEffect.Responder.Store

variable {M Z R B O S X : Type} (MI : responder.Memory M Z R B O S X)

/-- For an NS record: whether `x` is strictly below the zone's origin
(`strict`) and the zone holds a DS record strictly below `x` (`ds`). -/
inductive DelegationOk.Ns (s : responder.Server M Z R B O S X) (zone : Usize) (x : Slice U8) :
    Bool → Bool → Prop
  | mk {zr : responder.ZoneRow} {o : Slice U8} {strict ds : Bool}
      (read : responder.store.Server.zone MI s zone = ok zr)
      (octets : responder.store.Server.octets MI s = ok o)
      (below : responder.names.strictly_below x 0#usize o zr.origin = ok strict)
      (dsBelow : responder.store.Server.ds_below MI s zone x = ok ds) :
      DelegationOk.Ns s zone x strict ds

/-- What `delegation_ok` answers. -/
inductive DelegationOk.Run (s : responder.Server M Z R B O S X) (zone : Usize) (x : Slice U8)
    (kind : U16) : core.result.Result Unit responder.Refusal → Prop
  | dnameConflict (both : responder.store.Server.dname_at_cut MI s zone x kind = ok true) :
      DelegationOk.Run s zone x kind (core.result.Result.Err responder.Refusal.Conflict)
  | dsOutside {b : Bool} (alone : responder.store.Server.dname_at_cut MI s zone x kind = ok false)
      (cut : responder.store.Server.is_cut MI s zone x 0#usize = ok b)
      (refused : ((kind = responder.store.DS) && (¬ b)) = true) :
      DelegationOk.Run s zone x kind (core.result.Result.Err responder.Refusal.Outside)
  | nsConflict {b strict ds : Bool} (alone : responder.store.Server.dname_at_cut MI s zone x kind = ok false)
      (cut : responder.store.Server.is_cut MI s zone x 0#usize = ok b)
      (dsOk : ((kind = responder.store.DS) && (¬ b)) ≠ true) (isNs : kind = responder.store.NS)
      (ns : DelegationOk.Ns MI s zone x strict ds) (conflict : (strict && ds) = true) :
      DelegationOk.Run s zone x kind (core.result.Result.Err responder.Refusal.Conflict)
  | nsOk {b strict ds : Bool} (alone : responder.store.Server.dname_at_cut MI s zone x kind = ok false)
      (cut : responder.store.Server.is_cut MI s zone x 0#usize = ok b)
      (dsOk : ((kind = responder.store.DS) && (¬ b)) ≠ true) (isNs : kind = responder.store.NS)
      (ns : DelegationOk.Ns MI s zone x strict ds) (clear : (strict && ds) ≠ true) :
      DelegationOk.Run s zone x kind (core.result.Result.Ok ())
  | other {b : Bool} (alone : responder.store.Server.dname_at_cut MI s zone x kind = ok false)
      (cut : responder.store.Server.is_cut MI s zone x 0#usize = ok b)
      (dsOk : ((kind = responder.store.DS) && (¬ b)) ≠ true) (notNs : ¬ kind = responder.store.NS) :
      DelegationOk.Run s zone x kind (core.result.Result.Ok ())

/-- The effect of `Server::delegation_ok`. -/
theorem delegation_ok_effect (s : responder.Server M Z R B O S X) (zone : Usize) (x : Slice U8)
    (kind : U16) (r : core.result.Result Unit responder.Refusal) :
    responder.store.Server.delegation_ok MI s zone x kind = ok r ↔ DelegationOk.Run MI s zone x kind r := by
  unfold responder.store.Server.delegation_ok
  constructor
  · intro h
    obtain ⟨b0, hb0, h⟩ := bind_ok_iff.mp h
    cases b0
    case true =>
      rw [ite_yes rfl] at h
      rw [← DnsEffect.Lib.ok_inj h]
      exact DelegationOk.Run.dnameConflict hb0
    rw [ite_no Bool.false_ne_true] at h
    obtain ⟨b, hb, h⟩ := bind_ok_iff.mp h
    by_cases hd : ((kind = responder.store.DS) && (¬ b)) = true
    · rw [ite_yes hd] at h
      rw [← DnsEffect.Lib.ok_inj h]
      exact DelegationOk.Run.dsOutside hb0 hb hd
    · rw [ite_no hd] at h
      by_cases hn : kind = responder.store.NS
      · rw [ite_yes hn] at h
        obtain ⟨zr, hzr, h⟩ := bind_ok_iff.mp h
        obtain ⟨o, ho, h⟩ := bind_ok_iff.mp h
        obtain ⟨b1, hb1, h⟩ := bind_ok_iff.mp h
        obtain ⟨b2, hb2, h⟩ := bind_ok_iff.mp h
        have ns := DelegationOk.Ns.mk hzr ho hb1 hb2
        by_cases hc : (b1 && b2) = true
        · rw [ite_yes hc] at h
          rw [← DnsEffect.Lib.ok_inj h]
          exact DelegationOk.Run.nsConflict hb0 hb hd hn ns hc
        · rw [ite_no hc] at h
          rw [← DnsEffect.Lib.ok_inj h]
          exact DelegationOk.Run.nsOk hb0 hb hd hn ns hc
      · rw [ite_no hn] at h
        rw [← DnsEffect.Lib.ok_inj h]
        exact DelegationOk.Run.other hb0 hb hd hn
  · intro hr
    cases hr with
    | dnameConflict hb0 => simp only [hb0, bind_ok, ↓reduceIte]
    | dsOutside hb0 hb hd => simp only [hb0, Bool.false_eq_true, ↓reduceIte, hb, bind_ok, ite_yes hd]
    | nsConflict hb0 hb hd hn ns hc =>
      cases ns with
      | mk hzr ho hb1 hb2 => simp only [hb0, Bool.false_eq_true, ↓reduceIte, hb, bind_ok, ite_no hd, ite_yes hn, hzr, ho, hb1, hb2, ite_yes hc]
    | nsOk hb0 hb hd hn ns hc =>
      cases ns with
      | mk hzr ho hb1 hb2 => simp only [hb0, Bool.false_eq_true, ↓reduceIte, hb, bind_ok, ite_no hd, ite_yes hn, hzr, ho, hb1, hb2, ite_no hc]
    | other hb0 hb hd hn => simp only [hb0, Bool.false_eq_true, ↓reduceIte, hb, bind_ok, ite_no hd, ite_no hn]

end DnsEffect.Responder.Store
