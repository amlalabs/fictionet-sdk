import DnsEngine.Effect.Responder.Store.Scan

/-! # `store::same_data`, the one place proofs read it

`same_data` compares two RDATAs of TYPE `kind` as the same data: RDATAs of
two lengths differ, and of one length a TYPE whose RDATA is one name (`one_name`) by its name (`zones::same_name`), SOA
and MINFO by `same_two_names`, MX by `same_mx`, and any other TYPE octet for
octet (`same_octets`). `same_data_effect` states it as `SameData.Run`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsEffect.Responder.Store

/-- What `same_data` answers on RDATAs of one length, by the comparison it makes. -/
inductive SameData.Compare (kind : U16) (x : Slice U8) (a alen : Usize) (y : Slice U8)
    (b blen : Usize) : Bool → Prop
  | oneName {v : Bool} (oneName : responder.store.one_name kind = ok true)
      (same : zones.same_name x a y b = ok v) : SameData.Compare kind x a alen y b blen v
  | twoNames {v : Bool} (oneName : responder.store.one_name kind = ok false)
      (soa : ((kind = responder.store.SOA) || (kind = 14#u16)) = true)
      (same : responder.store.same_two_names kind x a alen y b blen = ok v) :
      SameData.Compare kind x a alen y b blen v
  | mx {v : Bool} (oneName : responder.store.one_name kind = ok false)
      (notSoa : ((kind = responder.store.SOA) || (kind = 14#u16)) ≠ true)
      (isMx : kind = responder.store.MX)
      (same : responder.store.same_mx x a alen y b blen = ok v) :
      SameData.Compare kind x a alen y b blen v
  | octets {v : Bool} (oneName : responder.store.one_name kind = ok false)
      (notSoa : ((kind = responder.store.SOA) || (kind = 14#u16)) ≠ true)
      (notMx : ¬ kind = responder.store.MX)
      (same : responder.store.same_octets x a alen y b blen = ok v) :
      SameData.Compare kind x a alen y b blen v

/-- What `same_data` answers. -/
inductive SameData.Run (kind : U16) (x : Slice U8) (a alen : Usize) (y : Slice U8)
    (b blen : Usize) : Bool → Prop
  | lengths (differ : alen ≠ blen) : SameData.Run kind x a alen y b blen false
  | compare {v : Bool} (length : alen = blen) (compared : SameData.Compare kind x a alen y b blen v) :
      SameData.Run kind x a alen y b blen v

/-- The effect of `store::same_data`. -/
theorem same_data_effect (kind : U16) (x : Slice U8) (a alen : Usize) (y : Slice U8)
    (b blen : Usize) (v : Bool) :
    responder.store.same_data kind x a alen y b blen = ok v ↔
      SameData.Run kind x a alen y b blen v := by
  unfold responder.store.same_data
  by_cases length : alen = blen
  · rw [ite_no fun h => bne_iff_ne.mp h length]
    constructor
    · intro h
      refine .compare length ?_
      obtain ⟨b1, hb1, h⟩ := bind_ok_iff.mp h
      cases b1
      · rw [ite_no Bool.false_ne_true] at h
        by_cases hs : ((kind = responder.store.SOA) || (kind = 14#u16)) = true
        · rw [ite_yes hs] at h
          exact .twoNames hb1 hs h
        · rw [ite_no hs] at h
          by_cases hm : kind = responder.store.MX
          · rw [ite_yes hm] at h
            exact .mx hb1 hs hm h
          · rw [ite_no hm] at h
            exact .octets hb1 hs hm h
      · rw [ite_yes rfl] at h
        exact .oneName hb1 h
    · intro hr
      cases hr with
      | lengths differ => exact absurd length differ
      | compare _ compared =>
        cases compared with
        | oneName hb1 h => simp only [hb1, bind_ok, ↓reduceIte, h]
        | twoNames hb1 hs h => simp only [hb1, bind_ok, Bool.false_eq_true, ↓reduceIte, ite_yes hs, h]
        | mx hb1 hs hm h =>
          simp only [hb1, bind_ok, Bool.false_eq_true, ↓reduceIte, ite_no hs, ite_yes hm, h]
        | octets hb1 hs hm h =>
          simp only [hb1, bind_ok, Bool.false_eq_true, ↓reduceIte, ite_no hs, ite_no hm, h]
  · rw [ite_yes (bne_iff_ne.mpr length)]
    constructor
    · intro h; rw [← DnsEffect.Lib.ok_inj h]; exact .lengths length
    · intro hr
      cases hr with
      | lengths => rfl
      | compare same => exact absurd same length

end DnsEffect.Responder.Store
