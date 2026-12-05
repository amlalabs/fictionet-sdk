import DnsEngine.Effect.Responder.Store.Scan

/-! # `store::covered`, the one place proofs read it

`covered` is the TYPE a SIG (24) or RRSIG (46) record covers, read from its
first two RDATA octets at `data` in `x` (`coverOf`, high octet first); 0 for
any other TYPE. `covered_effect` states it as `Covered`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsEffect.Responder.Store

/-- The TYPE two octets name, high octet first. -/
def coverOf (hi lo : U8) : Result U16 := do
  let h ← lift (UScalar.cast .U16 hi)
  let h8 ← h <<< 8#i32
  let l ← lift (UScalar.cast .U16 lo)
  ok (h8 ||| l)

/-- What `covered` answers for TYPE `kind` and the RDATA at `data` in `x`. -/
inductive Covered (kind : U16) (x : Slice U8) (data : Usize) : U16 → Prop
  | other (notSig : ((kind = 24#u16) || (kind = 46#u16)) ≠ true) : Covered kind x data 0#u16
  | sig {hi lo : U8} {d1 : Usize} {v : U16} (isSig : ((kind = 24#u16) || (kind = 46#u16)) = true)
      (first : responder.names.octet x data = ok hi) (next : data + 1#usize = ok d1)
      (second : responder.names.octet x d1 = ok lo) (value : coverOf hi lo = ok v) :
      Covered kind x data v

/-- The effect of `store::covered`. -/
theorem covered_effect (kind : U16) (x : Slice U8) (data : Usize) (v : U16) :
    responder.store.covered kind x data = ok v ↔ Covered kind x data v := by
  unfold responder.store.covered
  constructor
  · intro h
    by_cases hs : ((kind = 24#u16) || (kind = 46#u16)) = true
    · rw [ite_yes hs] at h
      obtain ⟨hi, hhi, h⟩ := bind_ok_iff.mp h
      obtain ⟨c, hc, h⟩ := bind_ok_iff.mp h
      obtain ⟨c8, hc8, h⟩ := bind_ok_iff.mp h
      obtain ⟨d1, hd1, h⟩ := bind_ok_iff.mp h
      obtain ⟨lo, hlo, h⟩ := bind_ok_iff.mp h
      obtain ⟨c2, hc2, h⟩ := bind_ok_iff.mp h
      refine Covered.sig hs hhi hd1 hlo ?_
      unfold coverOf
      simp only [hc, hc8, hc2, bind_ok]
      exact h
    · rw [ite_no hs] at h
      rw [← DnsEffect.Lib.ok_inj h]
      exact Covered.other hs
  · intro hc
    cases hc with
    | other hs => rw [ite_no hs]
    | sig hs hhi hd1 hlo hv =>
      unfold coverOf at hv
      obtain ⟨c, hc, hv⟩ := bind_ok_iff.mp hv
      obtain ⟨c8, hc8, hv⟩ := bind_ok_iff.mp hv
      obtain ⟨c2, hc2, hv⟩ := bind_ok_iff.mp hv
      simp only [ite_yes hs, hhi, hc, hc8, hd1, hlo, hc2, bind_ok]
      exact hv

end DnsEffect.Responder.Store


namespace DnsEffect.Responder.Store

/-- `covered` reads `x` only through the octets at `data` and `data + 1`. -/
theorem covered_congr_octets (kind : U16) (x x' : Slice U8) (d d' : Usize)
    (hd : d.val + 1 ≤ Usize.max) (hd' : d'.val + 1 ≤ Usize.max)
    (h1 : responder.names.octet x d = responder.names.octet x' d')
    (h2 : ∀ e e' : Usize, e.val = d.val + 1 → e'.val = d'.val + 1 →
      responder.names.octet x e = responder.names.octet x' e') :
    responder.store.covered kind x d = responder.store.covered kind x' d' := by
  unfold responder.store.covered
  split
  · rw [h1]
    obtain ⟨e, he, hev⟩ := usize_succ d hd
    obtain ⟨e', he', hev'⟩ := usize_succ d' hd'
    simp only [he, he', bind_ok]
    rw [h2 e e' hev hev']
  · rfl

end DnsEffect.Responder.Store
