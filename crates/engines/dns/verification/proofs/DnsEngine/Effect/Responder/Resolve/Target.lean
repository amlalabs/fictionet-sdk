import FictionetEngineDns
import DnsEngine.Effect.Responder.Resolve.Basic

/-! # `responder::resolve::target`, the one place proofs read it

Where the name an RDATA names for additional processing starts, and whether
AAAA is added as well as A (`additionalTarget`, RFC 3596 3): NS at the
RDATA's start (with AAAA), MD, MF and MB there (A only), MX after its
preference, SRV of the class IN after its three numbers unless its target is
the root (RFC 2782); no target for any other TYPE. Past the MX test the code reads
the octet at `data + 6`, so it answers only when that is a word. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsEffect.Responder.Resolve

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

/-- MD, MF or MB: the TYPEs whose RDATA is a name for A records only. -/
def mailKind (kind : Std.U16) : Prop := kind.val = 3 ∨ kind.val = 4 ∨ kind.val = 7

theorem IN_val : responder.resolve.IN.val = 1 := by unfold responder.resolve.IN; rfl

/-- What `target kind cls x data` answers. -/
inductive Target (kind cls : Std.U16) (x : Slice U8) (data : Usize) : Option (Usize × Bool) → Prop
  | ns (isNs : kind = responder.store.NS) : Target kind cls x data (some (data, true))
  | mail (notNs : kind ≠ responder.store.NS) (isMail : mailKind kind) :
      Target kind cls x data (some (data, false))
  | mx {t : Usize} (notNs : kind ≠ responder.store.NS) (notMail : ¬ mailKind kind)
      (isMx : kind = responder.store.MX) (at_ : t.val = data.val + 2) :
      Target kind cls x data (some (t, true))
  | srv {t : Usize} (notNs : kind ≠ responder.store.NS) (notMail : ¬ mailKind kind)
      (notMx : kind ≠ responder.store.MX) (isSrv : kind = responder.store.SRV)
      (isIn : cls = responder.resolve.IN) (at_ : t.val = data.val + 6) (named : octetAt x t.val ≠ 0) :
      Target kind cls x data (some (t, true))
  | none {t : Usize} (notNs : kind ≠ responder.store.NS) (notMail : ¬ mailKind kind)
      (notMx : kind ≠ responder.store.MX) (at_ : t.val = data.val + 6)
      (noTarget : ¬ (kind = responder.store.SRV ∧ cls = responder.resolve.IN ∧ octetAt x t.val ≠ 0)) :
      Target kind cls x data none

/-- Whether AAAA is added as well depends on the TYPE only. -/
theorem Target.six_eq {kind cls cls' : Std.U16} {x x' : Slice U8} {data data' t t' : Usize} {six six' : Bool}
    (h : Target kind cls x data (some (t, six))) (h' : Target kind cls' x' data' (some (t', six'))) : six = six' := by
  cases h <;> cases h' <;> first | rfl | contradiction

private theorem mail_iff (kind : Std.U16) :
    (((kind = 3#u16) || (kind = 4#u16)) || (kind = 7#u16)) = true ↔ mailKind kind := by
  unfold mailKind
  simp [UScalar.eq_equiv, or_assoc]

theorem of_target {kind cls : Std.U16} {x : Slice U8} {data : Usize} {r : Option (Usize × Bool)}
    (run : Target kind cls x data r) : responder.resolve.target kind cls x data = ok r := by
  unfold responder.resolve.target
  cases run with
  | ns isNs => simp only [eq_true isNs, ↓reduceIte]
  | mail notNs isMail =>
    simp only [eq_false notNs, ↓reduceIte, (mail_iff kind).2 isMail]
  | @mx t notNs notMail isMx at_ =>
    have hm : (((kind = 3#u16) || (kind = 4#u16)) || (kind = 7#u16)) = false := by
      cases h : (((kind = 3#u16) || (kind = 4#u16)) || (kind = 7#u16))
      · rfl
      · exact absurd ((mail_iff kind).1 h) notMail
    simp only [eq_false notNs, hm, eq_true isMx, ↓reduceIte, Bool.false_eq_true]
    rw [add_eq_of_val (by simp; omega : t.val = data.val + (2#usize).val), bind_ok]
  | @srv t notNs notMail notMx isSrv isIn at_ named =>
    have hm : (((kind = 3#u16) || (kind = 4#u16)) || (kind = 7#u16)) = false := by
      cases h : (((kind = 3#u16) || (kind = 4#u16)) || (kind = 7#u16))
      · rfl
      · exact absurd ((mail_iff kind).1 h) notMail
    simp only [eq_false notNs, hm, eq_false notMx, ↓reduceIte, Bool.false_eq_true]
    rw [add_eq_of_val (by simp; omega : t.val = data.val + (6#usize).val), bind_ok, octet_eq,
      bind_ok]
    generalize hb : (if t.val < x.val.length then x.val[t.val]! else 0#u8) = b
    have hv := octet_val x t.val b hb.symm
    have hc : ((decide (kind = responder.store.SRV) && decide (cls = responder.resolve.IN)) && (b != 0#u8)) = true := by
      have hne : b ≠ 0#u8 := by intro h0; apply named; rw [← hv, h0]; rfl
      simp [isSrv, isIn, hne]
    simp only [hc, ↓reduceIte]
  | @none t notNs notMail notMx at_ noTarget =>
    have hm : (((kind = 3#u16) || (kind = 4#u16)) || (kind = 7#u16)) = false := by
      cases h : (((kind = 3#u16) || (kind = 4#u16)) || (kind = 7#u16))
      · rfl
      · exact absurd ((mail_iff kind).1 h) notMail
    simp only [eq_false notNs, hm, eq_false notMx, ↓reduceIte, Bool.false_eq_true]
    rw [add_eq_of_val (by simp; omega : t.val = data.val + (6#usize).val), bind_ok, octet_eq,
      bind_ok]
    generalize hb : (if t.val < x.val.length then x.val[t.val]! else 0#u8) = b
    have hv := octet_val x t.val b hb.symm
    have hc : ((decide (kind = responder.store.SRV) && decide (cls = responder.resolve.IN)) && (b != 0#u8)) = false := by
      by_contra some
      simp only [Bool.not_eq_false, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at some
      exact noTarget ⟨some.1.1, some.1.2, fun h0 => some.2 (UScalar.eq_of_val_eq (by rw [hv, h0]; rfl))⟩
    simp only [hc, Bool.false_eq_true, ↓reduceIte]

theorem to_target {kind cls : Std.U16} {x : Slice U8} {data : Usize} {r : Option (Usize × Bool)}
    (h : responder.resolve.target kind cls x data = ok r) : Target kind cls x data r := by
  unfold responder.resolve.target at h
  by_cases hns : kind = responder.store.NS
  · simp only [eq_true hns, ↓reduceIte] at h; rw [← DnsEffect.Lib.ok_inj h]; exact .ns hns
  simp only [eq_false hns, ↓reduceIte] at h
  by_cases hmail : mailKind kind
  · simp only [(mail_iff kind).2 hmail, ↓reduceIte] at h; rw [← DnsEffect.Lib.ok_inj h]; exact .mail hns hmail
  have hm : (((kind = 3#u16) || (kind = 4#u16)) || (kind = 7#u16)) = false := by
    cases h' : (((kind = 3#u16) || (kind = 4#u16)) || (kind = 7#u16))
    · rfl
    · exact absurd ((mail_iff kind).1 h') hmail
  simp only [hm, Bool.false_eq_true, ↓reduceIte] at h
  by_cases hmx : kind = responder.store.MX
  · simp only [eq_true hmx, ↓reduceIte] at h
    obtain ⟨t, ht, h⟩ := bind_inv h
    rw [← DnsEffect.Lib.ok_inj h]
    exact .mx hns hmail hmx (by have := add_val ht; simpa using this)
  simp only [eq_false hmx, ↓reduceIte] at h
  obtain ⟨t, ht, h⟩ := bind_inv h
  have htv : t.val = data.val + 6 := by have := add_val ht; simpa using this
  rw [octet_eq, bind_ok] at h
  generalize hb : (if t.val < x.val.length then x.val[t.val]! else 0#u8) = b at h
  have hv := octet_val x t.val b hb.symm
  by_cases hc : ((decide (kind = responder.store.SRV) && decide (cls = responder.resolve.IN)) && (b != 0#u8)) = true
  · simp only [hc, ↓reduceIte] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at hc
    rw [← DnsEffect.Lib.ok_inj h]
    exact .srv hns hmail hmx hc.1.1 hc.1.2 htv (fun h0 => hc.2 (UScalar.eq_of_val_eq (by rw [hv, h0]; rfl)))
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
    rw [← DnsEffect.Lib.ok_inj h]
    refine .none hns hmail hmx htv (fun ⟨hk, isIn, hne⟩ => hc ?_)
    have hb0 : b ≠ 0#u8 := fun h0 => hne (by rw [← hv, h0]; rfl)
    simp [hk, isIn, hb0]

/-- The effect lemma of `target`. -/
theorem target_effect (kind cls : Std.U16) (x : Slice U8) (data : Usize) (r : Option (Usize × Bool)) :
    responder.resolve.target kind cls x data = ok r ↔ Target kind cls x data r :=
  ⟨to_target, of_target⟩

end DnsEffect.Responder.Resolve
