import DnsEngine.Effect.Responder.Store.Scan

/-! # `store::same_two_names`, the one place proofs read it

`same_two_names` compares two SOA (or MINFO, TYPE 14) RDATAs: false unless
the first names (`zones::same_name`) and then the names after them
(`zones::name_end`) are the same; for MINFO that is all, and for SOA the
octets after the two names are compared octet for octet (`same_octets`).
`same_two_names_effect` states it as `SameTwoNames.Run`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsEffect.Responder.Store

/-- Where the second names start (`a2`, `b2`) and whether they are the same. -/
inductive SameTwoNames.Second (x : Slice U8) (a : Usize) (y : Slice U8) (b : Usize) :
    Usize → Usize → Bool → Prop
  | mk {a2 b2 : Usize} {same : Bool} (endA : zones.name_end x a = ok a2)
      (endB : zones.name_end y b = ok b2) (test : zones.same_name x a2 y b2 = ok same) :
      SameTwoNames.Second x a y b a2 b2 same

/-- Where the numbers after the two names start and how long they are. -/
inductive SameTwoNames.Rest (x : Slice U8) (a alen : Usize) (y : Slice U8) (b blen : Usize)
    (a2 b2 : Usize) : Usize → Usize → Usize → Usize → Prop
  | mk {a3 b3 da db ra rb : Usize} (endA : zones.name_end x a2 = ok a3)
      (endB : zones.name_end y b2 = ok b3) (usedA : a3 - a = ok da) (leftA : alen - da = ok ra)
      (usedB : b3 - b = ok db) (leftB : blen - db = ok rb) :
      SameTwoNames.Rest x a alen y b blen a2 b2 a3 ra b3 rb

/-- What `same_two_names` answers. -/
inductive SameTwoNames.Run (kind : U16) (x : Slice U8) (a alen : Usize) (y : Slice U8)
    (b blen : Usize) : Bool → Prop
  | first (first : zones.same_name x a y b = ok false) : SameTwoNames.Run kind x a alen y b blen false
  | second {a2 b2 : Usize} (first : zones.same_name x a y b = ok true)
      (second : SameTwoNames.Second x a y b a2 b2 false) :
      SameTwoNames.Run kind x a alen y b blen false
  | minfo {a2 b2 : Usize} (first : zones.same_name x a y b = ok true)
      (second : SameTwoNames.Second x a y b a2 b2 true) (isMinfo : kind = 14#u16) :
      SameTwoNames.Run kind x a alen y b blen true
  | soa {a2 b2 a3 ra b3 rb : Usize} {v : Bool} (first : zones.same_name x a y b = ok true)
      (second : SameTwoNames.Second x a y b a2 b2 true) (notMinfo : ¬ kind = 14#u16)
      (rest : SameTwoNames.Rest x a alen y b blen a2 b2 a3 ra b3 rb)
      (same : responder.store.same_octets x a3 ra y b3 rb = ok v) :
      SameTwoNames.Run kind x a alen y b blen v

/-- The effect of `store::same_two_names`. -/
theorem same_two_names_effect (kind : U16) (x : Slice U8) (a alen : Usize) (y : Slice U8)
    (b blen : Usize) (v : Bool) :
    responder.store.same_two_names kind x a alen y b blen = ok v ↔
      SameTwoNames.Run kind x a alen y b blen v := by
  unfold responder.store.same_two_names
  constructor
  · intro h
    obtain ⟨b1, hb1, h⟩ := bind_ok_iff.mp h
    cases b1
    · rw [ite_no Bool.false_ne_true] at h
      rw [← DnsEffect.Lib.ok_inj h]
      exact SameTwoNames.Run.first hb1
    · rw [ite_yes rfl] at h
      obtain ⟨a2, ha2, h⟩ := bind_ok_iff.mp h
      obtain ⟨b2, hb2, h⟩ := bind_ok_iff.mp h
      obtain ⟨b3, hb3, h⟩ := bind_ok_iff.mp h
      cases b3
      · rw [ite_no Bool.false_ne_true] at h
        rw [← DnsEffect.Lib.ok_inj h]
        exact SameTwoNames.Run.second hb1 (SameTwoNames.Second.mk ha2 hb2 hb3)
      · rw [ite_yes rfl] at h
        by_cases hk : kind = 14#u16
        · rw [ite_yes hk] at h
          rw [← DnsEffect.Lib.ok_inj h]
          exact SameTwoNames.Run.minfo hb1 (SameTwoNames.Second.mk ha2 hb2 hb3) hk
        · rw [ite_no hk] at h
          obtain ⟨a3, ha3, h⟩ := bind_ok_iff.mp h
          obtain ⟨b31, hb31, h⟩ := bind_ok_iff.mp h
          obtain ⟨da, hda, h⟩ := bind_ok_iff.mp h
          obtain ⟨ra, hra, h⟩ := bind_ok_iff.mp h
          obtain ⟨db, hdb, h⟩ := bind_ok_iff.mp h
          obtain ⟨rb, hrb, h⟩ := bind_ok_iff.mp h
          exact SameTwoNames.Run.soa hb1 (SameTwoNames.Second.mk ha2 hb2 hb3) hk
            (SameTwoNames.Rest.mk ha3 hb31 hda hra hdb hrb) h
  · intro hr
    cases hr with
    | first hb1 => simp only [hb1, bind_ok, Bool.false_eq_true, ↓reduceIte]
    | second hb1 sec =>
      cases sec with
      | mk ha2 hb2 hb3 =>
        simp only [hb1, bind_ok, ↓reduceIte, ha2, hb2, hb3, Bool.false_eq_true]
    | minfo hb1 sec hk =>
      cases sec with
      | mk ha2 hb2 hb3 =>
        simp only [hb1, bind_ok, ↓reduceIte, ha2, hb2, hb3, ite_yes hk]
    | soa hb1 sec hk rest h =>
      cases sec with
      | mk ha2 hb2 hb3 =>
        cases rest with
        | mk ha3 hb31 hda hra hdb hrb =>
          simp only [hb1, bind_ok, ↓reduceIte, ha2, hb2, hb3, ite_no hk, ha3, hb31, hda, hra, hdb,
            hrb, h]

end DnsEffect.Responder.Store
