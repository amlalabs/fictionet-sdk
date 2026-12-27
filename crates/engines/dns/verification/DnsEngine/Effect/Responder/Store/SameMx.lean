import DnsEngine.Effect.Responder.Store.Scan

/-! # `store::same_mx`, the one place proofs read it

`same_mx` compares two MX RDATAs: octet for octet (`same_octets`) when
either is shorter than 3 octets; else false when the two-octet preferences
differ, and else whether the names after them are the same
(`zones::same_name`). `same_mx_effect` states it as `SameMx.Run`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsEffect.Responder.Store

/-- The preference octets at `a` in `x` (`p`, `p2`) and at `b` in `y` (`q`, `q2`). -/
inductive SameMx.Pref (x : Slice U8) (a : Usize) (y : Slice U8) (b : Usize) :
    U8 → U8 → U8 → U8 → Prop
  | mk {p q p2 q2 : U8} {a1 b1 : Usize} (firstA : responder.names.octet x a = ok p)
      (firstB : responder.names.octet y b = ok q) (posA : a + 1#usize = ok a1)
      (secondA : responder.names.octet x a1 = ok p2) (posB : b + 1#usize = ok b1)
      (secondB : responder.names.octet y b1 = ok q2) : SameMx.Pref x a y b p q p2 q2

/-- What `same_mx` answers. -/
inductive SameMx.Run (x : Slice U8) (a alen : Usize) (y : Slice U8) (b blen : Usize) : Bool → Prop
  | short {v : Bool} (short : ((alen < 3#usize) || (blen < 3#usize)) = true)
      (same : responder.store.same_octets x a alen y b blen = ok v) : SameMx.Run x a alen y b blen v
  | prefDiffer {p q p2 q2 : U8} (long : ((alen < 3#usize) || (blen < 3#usize)) ≠ true)
      (pref : SameMx.Pref x a y b p q p2 q2) (differ : ((p != q) || (p2 != q2)) = true) :
      SameMx.Run x a alen y b blen false
  | names {p q p2 q2 : U8} {a2 b2 : Usize} {v : Bool}
      (long : ((alen < 3#usize) || (blen < 3#usize)) ≠ true)
      (pref : SameMx.Pref x a y b p q p2 q2) (agree : ((p != q) || (p2 != q2)) ≠ true)
      (nameA : a + 2#usize = ok a2) (nameB : b + 2#usize = ok b2)
      (same : zones.same_name x a2 y b2 = ok v) : SameMx.Run x a alen y b blen v

/-- The effect of `store::same_mx`. -/
theorem same_mx_effect (x : Slice U8) (a alen : Usize) (y : Slice U8) (b blen : Usize) (v : Bool) :
    responder.store.same_mx x a alen y b blen = ok v ↔ SameMx.Run x a alen y b blen v := by
  unfold responder.store.same_mx
  constructor
  · intro h
    by_cases hs : ((alen < 3#usize) || (blen < 3#usize)) = true
    · rw [ite_yes hs] at h
      exact SameMx.Run.short hs h
    · rw [ite_no hs] at h
      obtain ⟨p, hp, h⟩ := bind_ok_iff.mp h
      obtain ⟨q, hq, h⟩ := bind_ok_iff.mp h
      obtain ⟨a1, ha1, h⟩ := bind_ok_iff.mp h
      obtain ⟨p2, hp2, h⟩ := bind_ok_iff.mp h
      obtain ⟨b1, hb1, h⟩ := bind_ok_iff.mp h
      obtain ⟨q2, hq2, h⟩ := bind_ok_iff.mp h
      have pref := SameMx.Pref.mk hp hq ha1 hp2 hb1 hq2
      by_cases hd : ((p != q) || (p2 != q2)) = true
      · rw [ite_yes hd] at h
        rw [← DnsEffect.Lib.ok_inj h]
        exact SameMx.Run.prefDiffer hs pref hd
      · rw [ite_no hd] at h
        obtain ⟨a2, ha2, h⟩ := bind_ok_iff.mp h
        obtain ⟨b2, hb2, h⟩ := bind_ok_iff.mp h
        exact SameMx.Run.names hs pref hd ha2 hb2 h
  · intro hr
    cases hr with
    | short hs h => rw [ite_yes hs]; exact h
    | prefDiffer hs pref hd =>
      cases pref with
      | mk hp hq ha1 hp2 hb1 hq2 =>
        simp only [ite_no hs, hp, hq, ha1, hp2, hb1, hq2, bind_ok, ite_yes hd]
    | names hs pref hd ha2 hb2 h =>
      cases pref with
      | mk hp hq ha1 hp2 hb1 hq2 =>
        simp only [ite_no hs, hp, hq, ha1, hp2, hb1, hq2, bind_ok, ite_no hd, ha2, hb2, h]

end DnsEffect.Responder.Store
