import DnsEngine.Effect.Message.Be16
import DnsEngine.Lemmas.Responder.Store.Rows1

/-! # The TYPE that a SIG or RRSIG record covers

`covered` reads it from the first two octets of the data, and answers 0 for the other TYPEs. The rules of the RFCs compare `Dns.RR.covered`, which
is the same two octets (`covered_iff`). -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun

set_option autoImplicit false

namespace DnsResponderStore

theorem coverOf_val (hi lo : U8) : ∃ v : U16, DnsEffect.Responder.Store.coverOf hi lo = ok v ∧ v.val = hi.val * 256 + lo.val := by
  refine DnsEffect.Lib.ok_of_spec (Q := fun v : U16 => v.val = hi.val * 256 + lo.val) ?_
  unfold DnsEffect.Responder.Store.coverOf
  step*
  rw [UScalar.val_or, h8_post, h_post, l_post, U8.cast_U16_val_eq, U8.cast_U16_val_eq]
  exact DnsEffect.Message.hi_lo hi lo

/-- `covered` of the data of `r`, which is in `x` at `at_`. -/
theorem covered_type {kind cls : U16} {x : Slice U8} {at_ : Usize} {r : Dns.RR} (type : r.type = fin16 kind)
    (fits : Dns.Wire.RData.Fits (Dns.rdataFormat kind.val cls.val) r.rdata) (here : Dns.Wire.At (wireOf x.val) at_.val (Dns.flatRData r.rdata)) :
    ∃ v, responder.store.covered kind x at_ = ok v ∧
      (kind.val = 24 ∨ kind.val = 46 → r.covered = some [.ofNat (v.val / 256), .ofNat (v.val % 256)]) ∧
      (¬ (kind.val = 24 ∨ kind.val = 46) → r.covered = none ∧ v.val = 0) := by
  have isType : r.type.val = kind.val := by rw [type, fin16_val]
  by_cases sig : kind.val = 24 ∨ kind.val = 46
  swap
  · refine ⟨0#u16, (DnsEffect.Responder.Store.covered_effect ..).mpr (.other ?_), fun is => (sig is).elim, fun _ => ⟨?_, rfl⟩⟩
    · simpa [UScalar.eq_equiv] using sig
    · rw [Dns.RR.covered, isType, ite_eq_right sig]
  -- the data begins with 18 octets that have one meaning in both TYPEs
  obtain ⟨fixed, rest, isFields, flat, long⟩ : ∃ fixed rest, r.covered = some (fixed.take 2) ∧
      Dns.flatRData r.rdata = fixed ++ rest ∧ fixed.length = 18 := by
    rw [Dns.RR.covered, isType, ite_eq_left sig]
    have format : Dns.rdataFormat kind.val cls.val = .sig ∨ Dns.rdataFormat kind.val cls.val = .rrsig :=
      sig.imp (fun is => by rw [is]; rfl) (fun is => by rw [is]; rfl)
    rcases format with format | format <;> rw [format] at fits <;> cases data : r.rdata <;> simp only [data, Dns.Wire.RData.Fits] at fits
    all_goals exact ⟨_, _, rfl, List.append_assoc .., fits.2.1.1⟩
  match fixed, long with
  | high :: low :: tail, _ =>
    rw [flat] at here
    have inside := Dns.Wire.at_length here (by simp)
    obtain ⟨first, read, first_eq⟩ := octet_spec x at_
    obtain ⟨next, step, next_eq⟩ := DnsEffect.Responder.Store.usize_succ at_ (by simp [wireOf] at inside; scalar_tac)
    obtain ⟨second, read', second_eq⟩ := octet_spec x next
    obtain ⟨v, value, v_eq⟩ := coverOf_val first second
    rw [← Nat.add_zero at_.val, Dns.Wire.at_octet here (i := 0) (by simp)] at first_eq
    rw [next_eq, Dns.Wire.at_octet here (i := 1) (by simp)] at second_eq
    simp only [List.cons_append, List.getElem_cons_zero, List.getElem_cons_succ] at first_eq second_eq
    have low_lt := low.toNat_lt
    refine ⟨v, (DnsEffect.Responder.Store.covered_effect ..).mpr (.sig (by simpa [UScalar.eq_equiv] using sig) read step read' value),
      fun _ => isFields.trans ?_, fun no => (no sig).elim⟩
    rw [v_eq, first_eq, second_eq, show (high.toNat * 256 + low.toNat) / 256 = high.toNat by omega,
      show (high.toNat * 256 + low.toNat) % 256 = low.toNat by omega]
    simp

/-- Two records of one TYPE: `covered` is the same for both when the TYPE that they cover is. -/
theorem covered_iff {kind cls : U16} {x y : Slice U8} {atX atY : Usize} {a b : Dns.RR} (typeA : a.type = fin16 kind) (typeB : b.type = fin16 kind)
    (fitsA : Dns.Wire.RData.Fits (Dns.rdataFormat kind.val cls.val) a.rdata) (fitsB : Dns.Wire.RData.Fits (Dns.rdataFormat kind.val cls.val) b.rdata)
    (hereA : Dns.Wire.At (wireOf x.val) atX.val (Dns.flatRData a.rdata)) (hereB : Dns.Wire.At (wireOf y.val) atY.val (Dns.flatRData b.rdata)) :
    responder.store.covered kind x atX = responder.store.covered kind y atY ↔ a.covered = b.covered := by
  obtain ⟨v, run, sigA, otherA⟩ := covered_type typeA fitsA hereA
  obtain ⟨u, run', sigB, otherB⟩ := covered_type typeB fitsB hereB
  rw [run, run', ok.injEq]
  by_cases sig : kind.val = 24 ∨ kind.val = 46
  · rw [sigA sig, sigB sig]
    refine ⟨fun same => by rw [same], fun same => UScalar.eq_of_val_eq ?_⟩
    have v_lt := v.hBounds
    have u_lt := u.hBounds
    simp only [UScalarTy.numBits] at v_lt u_lt
    simp only [Option.some.injEq, List.cons.injEq, and_true, ← UInt8.toNat_inj, UInt8.toNat_ofNat'] at same
    omega
  · exact ⟨fun _ => (otherA sig).1.trans (otherB sig).1.symm, fun _ => UScalar.eq_of_val_eq ((otherA sig).2.trans (otherB sig).2.symm)⟩

end DnsResponderStore
