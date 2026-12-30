import DnsEngine.Effect.Responder.Store.Scan
import DnsEngine.Effect.Responder.Store.Try
import DnsEngine.Effect.Responder.Store.Storable

/-! # `Server::record_ok`, the one place proofs read it

`record_ok` checks one record of zone `zone` against what needs no other
zone, in order: a TYPE a zone holds and a TTL below 2^31 (`storable`, else `Data`); an owner at or below
the zone's origin (`zones::below`, else `Outside`); an owner not blocked
(`is_blocked`, else `Blocked`); the zone's data rules (`rules_ok`), for a record that is not held yet; and the
TTL of the RRSet it joins (`ttl_ok`). `record_ok_effect` states it as
`RecordOk.Run`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsEffect.Responder.Store

variable {M Z R B O S X : Type} (MI : responder.Memory M Z R B O S X)

/-- The TYPE and TTL may be held. -/
inductive RecordOk.Shape (kind : U16) (ttl : U32) : Prop
  | mk {b1 : Bool}
      (storable : responder.store.storable kind = ok b1)
      (good : ((¬ b1) || (ttl >= 2147483648#u32)) ≠ true)

/-- Zone row `zone` read, and whether the owner is at or below its origin. -/
inductive RecordOk.Place (s : responder.Server M Z R B O S X) (zone : Usize) (owner : Slice U8) :
    responder.ZoneRow → Bool → Prop
  | mk {z : responder.ZoneRow} {o : Slice U8} {b : Bool}
      (read : responder.store.Server.zone MI s zone = ok z)
      (octets : responder.store.Server.octets MI s = ok o)
      (below : zones.below owner 0#usize o z.origin = ok b) : RecordOk.Place s zone owner z b

/-- The zone's data rules, which a record that is held has met. -/
inductive RecordOk.Rules (s : responder.Server M Z R B O S X) (zone : Usize) (owner : Slice U8) (kind : U16) (data : Slice U8) :
    core.result.Result Unit responder.Refusal → Prop
  | held (held : responder.store.Server.held MI s zone owner kind data = ok true) : RecordOk.Rules s zone owner kind data (.Ok ())
  | new {r : core.result.Result Unit responder.Refusal} (new : responder.store.Server.held MI s zone owner kind data = ok false)
      (rules : responder.store.Server.rules_ok MI s zone owner kind = ok r) : RecordOk.Rules s zone owner kind data r

/-- What `record_ok` answers: the first check that fails, or `ttl_ok`'s answer. -/
inductive RecordOk.Run (s : responder.Server M Z R B O S X) (zone : Usize) (owner : Slice U8)
    (kind : U16) (ttl : U32) (data : Slice U8) : core.result.Result Unit responder.Refusal → Prop
  | data {b1 : Bool}
      (storable : responder.store.storable kind = ok b1)
      (bad : ((¬ b1) || (ttl >= 2147483648#u32)) = true) :
      RecordOk.Run s zone owner kind ttl data (core.result.Result.Err responder.Refusal.Data)
  | outside {z : responder.ZoneRow} (shape : RecordOk.Shape kind ttl)
      (place : RecordOk.Place MI s zone owner z false) :
      RecordOk.Run s zone owner kind ttl data (core.result.Result.Err responder.Refusal.Outside)
  | blocked {z : responder.ZoneRow} (shape : RecordOk.Shape kind ttl)
      (place : RecordOk.Place MI s zone owner z true)
      (blocked : responder.store.Server.is_blocked MI s owner 0#usize = ok true) :
      RecordOk.Run s zone owner kind ttl data (core.result.Result.Err responder.Refusal.Blocked)
  | rules {z : responder.ZoneRow} {e : responder.Refusal} (shape : RecordOk.Shape kind ttl)
      (place : RecordOk.Place MI s zone owner z true)
      (notBlocked : responder.store.Server.is_blocked MI s owner 0#usize = ok false)
      (rules : RecordOk.Rules MI s zone owner kind data (.Err e)) :
      RecordOk.Run s zone owner kind ttl data (core.result.Result.Err e)
  | ttl {z : responder.ZoneRow} {v : core.result.Result Unit responder.Refusal}
      (shape : RecordOk.Shape kind ttl) (place : RecordOk.Place MI s zone owner z true)
      (notBlocked : responder.store.Server.is_blocked MI s owner 0#usize = ok false)
      (rules : RecordOk.Rules MI s zone owner kind data (.Ok ()))
      (ttlOk : responder.store.Server.ttl_ok MI s z.class owner kind ttl data = ok v) :
      RecordOk.Run s zone owner kind ttl data v

/-- The effect of `Server::record_ok`. -/
theorem record_ok_effect (s : responder.Server M Z R B O S X) (zone : Usize) (owner : Slice U8)
    (kind : U16) (ttl : U32) (data : Slice U8) (r : core.result.Result Unit responder.Refusal) :
    responder.store.Server.record_ok MI s zone owner kind ttl data = ok r ↔
      RecordOk.Run MI s zone owner kind ttl data r := by
  unfold responder.store.Server.record_ok
  constructor
  · intro h
    obtain ⟨b1, hb1, h⟩ := bind_ok_iff.mp h
    by_cases hd : ((¬ b1) || (ttl >= 2147483648#u32)) = true
    · rw [ite_yes hd] at h
      rw [← DnsEffect.Lib.ok_inj h]
      exact RecordOk.Run.data hb1 hd
    · rw [ite_no hd] at h
      have shape := RecordOk.Shape.mk hb1 hd
      obtain ⟨z, hz, h⟩ := bind_ok_iff.mp h
      obtain ⟨o, ho, h⟩ := bind_ok_iff.mp h
      obtain ⟨b2, hb2, h⟩ := bind_ok_iff.mp h
      have place := RecordOk.Place.mk hz ho hb2
      cases b2
      · rw [ite_no Bool.false_ne_true] at h
        rw [← DnsEffect.Lib.ok_inj h]
        exact RecordOk.Run.outside shape place
      · rw [ite_yes rfl] at h
        obtain ⟨b3, hb3, h⟩ := bind_ok_iff.mp h
        cases b3
        · rw [ite_no Bool.false_ne_true] at h
          obtain ⟨b4, held, h⟩ := bind_ok_iff.mp h
          cases b4
          · rw [ite_no Bool.false_ne_true] at h
            obtain ⟨r1, hr1, h⟩ := bind_ok_iff.mp h
            obtain ⟨cf, hcf, h⟩ := bind_ok_iff.mp h
            cases r1 with
            | Ok u =>
              cases u
              rw [branch_ok] at hcf
              have e := DnsEffect.Lib.ok_inj hcf
              subst e
              exact RecordOk.Run.ttl shape place hb3 (.new held hr1) h
            | Err e =>
              rw [branch_err] at hcf
              have e' := DnsEffect.Lib.ok_inj hcf
              subst e'
              have h' : core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Unit
                  (core.convert.FromSame responder.Refusal) (core.result.Result.Err e) = ok r := h
              rw [from_residual_err] at h'
              rw [← DnsEffect.Lib.ok_inj h']
              exact RecordOk.Run.rules shape place hb3 (.new held hr1)
          · rw [ite_yes rfl] at h
            exact RecordOk.Run.ttl shape place hb3 (.held held) h
        · rw [ite_yes rfl] at h
          rw [← DnsEffect.Lib.ok_inj h]
          exact RecordOk.Run.blocked shape place hb3
  · intro hr
    cases hr with
    | data hb1 hd => simp only [hb1, bind_ok, ite_yes hd]
    | outside shape place =>
      cases shape with
      | mk hb1 hd =>
        cases place with
        | mk hz ho hb2 =>
          simp only [hb1, bind_ok, ↓reduceIte, ite_no hd, hz, ho, hb2, Bool.false_eq_true]
    | blocked shape place hb3 =>
      cases shape with
      | mk hb1 hd =>
        cases place with
        | mk hz ho hb2 => simp only [hb1, bind_ok, ↓reduceIte, ite_no hd, hz, ho, hb2, hb3]
    | rules shape place hb3 hr1 =>
      cases shape with
      | mk hb1 hd =>
        cases place with
        | mk hz ho hb2 =>
          cases hr1 with
          | new held rules =>
            simp only [hb1, bind_ok, ↓reduceIte, ite_no hd, hz, ho, hb2, hb3, Bool.false_eq_true,
              held, rules, branch_err, from_residual_err]
    | ttl shape place hb3 hr1 hv =>
      cases shape with
      | mk hb1 hd =>
        cases place with
        | mk hz ho hb2 =>
          cases hr1 with
          | held held => simp only [hb1, bind_ok, ↓reduceIte, ite_no hd, hz, ho, hb2, hb3, Bool.false_eq_true, held, hv]
          | new held rules =>
            simp only [hb1, bind_ok, ↓reduceIte, ite_no hd, hz, ho, hb2, hb3, Bool.false_eq_true, held, rules, branch_ok, hv]

/-- A record that `record_ok` lets in is no SOA: an SOA comes only with its zone. -/
theorem record_ok_not_soa {s : responder.Server M Z R B O S X} {zone : Usize} {owner : Slice U8} {kind : U16} {ttl : U32}
    {data : Slice U8} (accepted : responder.store.Server.record_ok MI s zone owner kind ttl data = ok (.Ok ())) :
    kind ≠ responder.store.SOA := by
  rintro rfl
  cases (record_ok_effect MI s zone owner _ ttl data _).mp accepted with
  | ttl shape =>
    cases shape with
    | mk storable good => simp_all [storable_eq, storableB]

end DnsEffect.Responder.Store
