import Library
import FictionetProtoAsn1
import Asn1Proofs.Effect.Base
import Asn1Proofs.Effect.Prim

/-! # Effect lemmas for UTF-8 content checking

Pure effect lemmas for `utf8_lead` and `Check::utf8`, parameterized by the
callee `charsets::repertoire::is_ucs`, with no RFC spec imports. -/

open Aeneas Aeneas.Std Result fictionet_proto_asn1
open Asn1Proofs.Effect

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace Asn1Proofs.Effect

/-- What `Check::utf8` keeps: escape state, remaining continuation count,
accumulated code point, and minimum allowed code point. -/
structure UState where
  esc : Bool
  need : Nat
  code : Nat
  min : Nat

/-- Projection from `asn1.Check` to `UState`. -/
def absUtf8 (s : asn1.Check) : UState := ⟨s.escape, s.digits.val, s.code.val, s.minimum.val⟩

/-- One octet as `Check::utf8` reads it, parameterized by `isUcs`. -/
def ustepWith (isUcs : Nat → Bool) (st : UState) (b : Nat) : Option UState :=
  if st.need = 0 then
    if b < 128 then
      (if st.esc = true ∧ 0x30 ≤ b ∧ b ≤ 0x7E then none
        else some ⟨escStepNat st.esc b, 0, st.code, st.min⟩)
    else if 194 ≤ b ∧ b ≤ 223 then some ⟨st.esc, 1, b % 32, 128⟩
    else if 224 ≤ b ∧ b ≤ 239 then some ⟨st.esc, 2, b % 16, 2048⟩
    else if 240 ≤ b ∧ b ≤ 244 then some ⟨st.esc, 3, b % 8, 65536⟩
    else none
  else if b / 64 ≠ 2 then none
  else if st.need = 1 then
    (if st.code * 64 + b % 64 < st.min ∨ isUcs (st.code * 64 + b % 64) = false ∨
        (st.esc = true ∧ 0x30 ≤ st.code * 64 + b % 64 ∧ st.code * 64 + b % 64 ≤ 0x7E) then none
      else some ⟨escStepNat st.esc (st.code * 64 + b % 64), 0, st.code * 64 + b % 64, st.min⟩)
  else some ⟨st.esc, st.need - 1, st.code * 64 + b % 64, st.min⟩

@[simp] theorem ustepWith_gt244 (isUcs : Nat → Bool) (st : UState) (b : Nat)
    (h0 : st.need = 0) (hb : 244 < b) : ustepWith isUcs st b = none := by
  unfold ustepWith; simp [h0]; split_ifs <;> first | rfl | omega

private theorem cast_small (x : U8) : (UScalar.cast .U32 x).val = x.val :=
  UScalar.cast_val_mod_pow_of_inBounds_eq .U32 x (by have := x.bv.isLt; simp at this ⊢; omega)

theorem utf8_lead_effect (b : U8) :
    (194 ≤ b.val ∧ b.val ≤ 223 → ∃ c : U32, c.val = b.val % 32 ∧
      asn1.utf8_lead b = ok (some (1#u8, c, 128#u32))) ∧
    (224 ≤ b.val ∧ b.val ≤ 239 → ∃ c : U32, c.val = b.val % 16 ∧
      asn1.utf8_lead b = ok (some (2#u8, c, 2048#u32))) ∧
    (240 ≤ b.val ∧ b.val ≤ 244 → ∃ c : U32, c.val = b.val % 8 ∧
      asn1.utf8_lead b = ok (some (3#u8, c, 65536#u32))) ∧
    (¬ (194 ≤ b.val ∧ b.val ≤ 223) → ¬ (224 ≤ b.val ∧ b.val ≤ 239) →
      ¬ (240 ≤ b.val ∧ b.val ≤ 244) → asn1.utf8_lead b = ok none) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h1 h2 h3 => ?_⟩
  · refine ⟨_, by rw [cast_small, and_mask_val b 31#u8 5 rfl]; rfl, ?_⟩
    have : ((b >= 194#u8) && (b <= 223#u8)) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]; constructor <;> scalar_tac
    simp only [asn1.utf8_lead, this, ↓reduceIte, lift, bind_tc_ok, bind_ok]
  · refine ⟨_, by rw [cast_small, and_mask_val b 15#u8 4 rfl]; rfl, ?_⟩
    have h1 : ((b >= 194#u8) && (b <= 223#u8)) = false := by
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; right; scalar_tac
    have : ((b >= 224#u8) && (b <= 239#u8)) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]; constructor <;> scalar_tac
    simp only [asn1.utf8_lead, h1, this, Bool.false_eq_true, ↓reduceIte, lift, bind_tc_ok, bind_ok]
  · refine ⟨_, by rw [cast_small, and_mask_val b 7#u8 3 rfl]; rfl, ?_⟩
    have h1 : ((b >= 194#u8) && (b <= 223#u8)) = false := by
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; right; scalar_tac
    have h2 : ((b >= 224#u8) && (b <= 239#u8)) = false := by
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; right; scalar_tac
    have : ((b >= 240#u8) && (b <= 244#u8)) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]; constructor <;> scalar_tac
    simp only [asn1.utf8_lead, h1, h2, this, Bool.false_eq_true, ↓reduceIte, lift, bind_tc_ok,
      bind_ok]
  · have e1 : ((b >= 194#u8) && (b <= 223#u8)) = false := by
      rw [Bool.eq_false_iff]; intro h; apply h1
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h; constructor <;> scalar_tac
    have e2 : ((b >= 224#u8) && (b <= 239#u8)) = false := by
      rw [Bool.eq_false_iff]; intro h; apply h2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h; constructor <;> scalar_tac
    have e3 : ((b >= 240#u8) && (b <= 244#u8)) = false := by
      rw [Bool.eq_false_iff]; intro h; apply h3
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h; constructor <;> scalar_tac
    simp only [asn1.utf8_lead, e1, e2, e3, Bool.false_eq_true, ↓reduceIte]

private theorem and192_val (b : U8) : (b &&& 192#u8) = 128#u8 ↔ b.val / 64 = 2 := by
  have heq : ∀ x y : U8, x = y ↔ x.val = y.val := fun _ _ => ⟨fun h => h ▸ rfl, UScalar.eq_of_val_eq⟩
  rw [heq, UScalar.val_and]
  have hb := b.bv.isLt
  have key : ∀ n, n < 256 → ((n &&& 192 = 128) ↔ n / 64 = 2) := by decide +kernel
  exact key b.val (by simpa using hb)

private theorem ite_true_of {α : Type} {c : Prop} [Decidable c] (a b : α) (h : c) :
    (if c then a else b) = a := by simp [h]

private theorem ite_false_of {α : Type} {c : Prop} [Decidable c] (a b : α) (h : ¬ c) :
    (if c then a else b) = b := by simp [h]

/-- Outcome of one `Check::utf8` step. -/
structure Utf8StepOut (isUcs : Nat → Bool) (s : asn1.Check) (b : U8) where
  r : core.result.Result Unit asn1.Error
  s1 : asn1.Check
  call : asn1.Check.utf8 s b = ok (r, s1)
  tagEq : s1.tag = s.tag
  countEq : s1.count = s.count
  firstEq : s1.first = s.first
  lastEq : s1.last = s.last
  onNone : ustepWith isUcs (absUtf8 s) b.val = none → r = .Err .Charset
  onSome : ∀ st', ustepWith isUcs (absUtf8 s) b.val = some st' → r = .Ok () ∧ absUtf8 s1 = st'

theorem utf8_effect (isUcs : Nat → Bool)
    (hucs : ∀ a : U32, fictionet_proto_charsets.repertoire.is_ucs a = ok (isUcs a.val))
    (s : asn1.Check) (b : U8) (hb : (s.code.val + 1) * 64 ^ s.digits.val ≤ 2 ^ 21)
    (hd : s.digits.val ≤ 3) :
    Nonempty (Utf8StepOut isUcs s b) := by
  by_cases hd0 : s.digits.val = 0
  · have hz : s.digits = 0#u8 := UScalar.eq_of_val_eq (by rw [hd0]; rfl)
    by_cases hlt : b.val < 128
    · have hb128 : b < 128#u8 := by scalar_tac
      by_cases hf : s.escape = true ∧ 0x30 ≤ b.val ∧ b.val ≤ 0x7E
      · refine ⟨{
          r := .Err .Charset
          s1 := s
          call := by
            unfold asn1.Check.utf8
            simp only [hz, ↓reduceIte, hb128, lift, bind_tc_ok, bind_ok, escape_char_effect,
              core.convert.num.FromU32U8.from_val_eq]
            rw [ite_true_of _ _ hf]
          tagEq := rfl, countEq := rfl, firstEq := rfl, lastEq := rfl
          onNone := fun _ => rfl
          onSome := fun st' h => by simp [ustepWith, absUtf8, hd0, hlt, hf] at h
        }⟩
      · refine ⟨{
          r := .Ok ()
          s1 := { s with escape := escStepNat s.escape b.val }
          call := by
            unfold asn1.Check.utf8
            simp only [hz, ↓reduceIte, hb128, lift, bind_tc_ok, bind_ok, escape_char_effect,
              core.convert.num.FromU32U8.from_val_eq]
            rw [ite_false_of _ _ hf]
          tagEq := rfl, countEq := rfl, firstEq := rfl, lastEq := rfl
          onNone := fun h => by simp [ustepWith, absUtf8, hd0, hlt, hf] at h
          onSome := fun st' h => by
            simp only [ustepWith, absUtf8, hd0, hlt, hf, ↓reduceIte, Option.some.injEq] at h
            subst h; exact ⟨rfl, by simp [absUtf8, hd0]⟩
        }⟩
    · have hb128 : ¬ b < 128#u8 := by scalar_tac
      obtain ⟨l2, l3, l4, l0⟩ := utf8_lead_effect b
      by_cases h2 : 194 ≤ b.val ∧ b.val ≤ 223
      · obtain ⟨c, hcv, hl⟩ := l2 h2
        refine ⟨{
          r := .Ok ()
          s1 := { s with digits := 1#u8, code := c, minimum := 128#u32 }
          call := by
            unfold asn1.Check.utf8
            simp only [hz, ↓reduceIte, hb128, bind_tc_ok, bind_ok, hl]
            rfl
          tagEq := rfl, countEq := rfl, firstEq := rfl, lastEq := rfl
          onNone := fun h => by simp [ustepWith, absUtf8, hd0, hlt, h2] at h
          onSome := fun st' h => by
            simp only [ustepWith, absUtf8, hd0, hlt, h2, ↓reduceIte, Option.some.injEq,
              and_self, ite_true, ite_false, true_and, and_true] at h
            subst h; exact ⟨rfl, by simp [absUtf8, hcv]⟩
        }⟩
      by_cases h3 : 224 ≤ b.val ∧ b.val ≤ 239
      · obtain ⟨c, hcv, hl⟩ := l3 h3
        refine ⟨{
          r := .Ok ()
          s1 := { s with digits := 2#u8, code := c, minimum := 2048#u32 }
          call := by
            unfold asn1.Check.utf8
            simp only [hz, ↓reduceIte, hb128, bind_tc_ok, bind_ok, hl]
            rfl
          tagEq := rfl, countEq := rfl, firstEq := rfl, lastEq := rfl
          onNone := fun h => by simp [ustepWith, absUtf8, hd0, hlt, h2, h3] at h
          onSome := fun st' h => by
            simp only [ustepWith, absUtf8, hd0, hlt, h2, h3, ↓reduceIte, Option.some.injEq,
              and_self, ite_true, ite_false, true_and, and_true] at h
            subst h; exact ⟨rfl, by simp [absUtf8, hcv]⟩
        }⟩
      by_cases h4 : 240 ≤ b.val ∧ b.val ≤ 244
      · obtain ⟨c, hcv, hl⟩ := l4 h4
        refine ⟨{
          r := .Ok ()
          s1 := { s with digits := 3#u8, code := c, minimum := 65536#u32 }
          call := by
            unfold asn1.Check.utf8
            simp only [hz, ↓reduceIte, hb128, bind_tc_ok, bind_ok, hl]
            rfl
          tagEq := rfl, countEq := rfl, firstEq := rfl, lastEq := rfl
          onNone := fun h => by simp [ustepWith, absUtf8, hd0, hlt, h2, h3, h4] at h
          onSome := fun st' h => by
            simp only [ustepWith, absUtf8, hd0, hlt, h2, h3, h4, ↓reduceIte, Option.some.injEq,
              and_self, ite_true, ite_false, true_and, and_true] at h
            subst h; exact ⟨rfl, by simp [absUtf8, hcv]⟩
        }⟩
      · refine ⟨{
          r := .Err .Charset
          s1 := s
          call := by
            unfold asn1.Check.utf8
            simp only [hz, ↓reduceIte, hb128, bind_tc_ok, bind_ok, l0 h2 h3 h4]
          tagEq := rfl, countEq := rfl, firstEq := rfl, lastEq := rfl
          onNone := fun _ => rfl
          onSome := fun st' h => by simp [ustepWith, absUtf8, hd0, hlt, h2, h3, h4] at h
        }⟩
  · have hz : ¬ s.digits = 0#u8 := fun h => hd0 (by rw [h]; rfl)
    have hmax : U32.max = 4294967295 := by simp [U32.max, U32.numBits, UScalarTy.numBits]
    have hcode : s.code.val * 64 + 63 < 2 ^ 21 := by
      have : 64 ≤ 64 ^ s.digits.val := Nat.le_self_pow hd0 64
      have := Nat.mul_le_mul_left (s.code.val + 1) this
      omega
    by_cases hc : b.val / 64 = 2
    · have hne : ¬ ((b &&& 192#u8) != 128#u8) = true := by
        simp only [bne_iff_ne, ne_eq, not_not]; exact (and192_val b).2 hc
      have hmul := U32.checked_mul_bv_spec s.code 64#u32
      obtain ⟨m, hm, hmv⟩ : ∃ m : U32, U32.checked_mul s.code 64#u32 = some m ∧
          m.val = s.code.val * 64 := by
        split at hmul
        · rename_i z hz; exact ⟨z, hz, by simpa using hmul.2.1⟩
        · simp at hmul; omega
      have hadd := U32.checked_add_bv_spec m (core.convert.num.FromU32U8.from (b &&& 63#u8))
      obtain ⟨a, ha, hav⟩ : ∃ a : U32,
          U32.checked_add m (core.convert.num.FromU32U8.from (b &&& 63#u8)) = some a ∧
          a.val = s.code.val * 64 + b.val % 64 := by
        split at hadd
        · rename_i z hz
          refine ⟨z, hz, ?_⟩
          rw [hadd.2.1, hmv, core.convert.num.FromU32U8.from_val_eq, and_mask_val b 63#u8 6 rfl]
          rfl
        · simp only [core.convert.num.FromU32U8.from_val_eq, and_mask_val b 63#u8 6 rfl] at hadd
          omega
      have hsub := U8.checked_sub_bv_spec s.digits 1#u8
      obtain ⟨d, hdd, hdv⟩ : ∃ d : U8, U8.checked_sub s.digits 1#u8 = some d ∧
          d.val = s.digits.val - 1 := by
        split at hsub
        · rename_i z hz; exact ⟨z, hz, by simpa using hsub.2.1⟩
        · simp at hsub; omega
      by_cases h1 : s.digits.val = 1
      · have hd0' : ¬ (d != 0#u8) = true := by
          simp only [bne_iff_ne, ne_eq, not_not]; exact UScalar.eq_of_val_eq (by rw [hdv, h1]; rfl)
        have hmin : (a < s.minimum) ↔ s.code.val * 64 + b.val % 64 < s.minimum.val := by
          rw [← hav]; exact ⟨fun h => by scalar_tac, fun h => by scalar_tac⟩
        by_cases hlt : s.code.val * 64 + b.val % 64 < s.minimum.val
        · refine ⟨{
            r := .Err .Charset
            s1 := { s with code := a, digits := d }
            call := by
              unfold asn1.Check.utf8
              simp only [hz, ↓reduceIte, lift, bind_tc_ok, bind_ok, hne, Bool.false_eq_true,
                hm, ha, hdd, core.option.Option.ok_or, Library.result_branch_ok, hd0']
              rw [ite_true_of _ _ (hmin.2 hlt)]
            tagEq := rfl, countEq := rfl, firstEq := rfl, lastEq := rfl
            onNone := fun _ => rfl
            onSome := fun st' h => by simp [ustepWith, absUtf8, h1, hc, hlt] at h
          }⟩
        · cases hu : isUcs (s.code.val * 64 + b.val % 64) with
          | true =>
            have hu' : isUcs a.val = true := by rw [hav]; exact hu
            by_cases hf : s.escape = true ∧ 0x30 ≤ s.code.val * 64 + b.val % 64 ∧
                s.code.val * 64 + b.val % 64 ≤ 0x7E
            · have hcnd : ({ s with code := a, digits := d } : asn1.Check).escape = true ∧
                  48 ≤ a.val ∧ a.val ≤ 126 := by rw [hav]; exact hf
              refine ⟨{
                r := .Err .Charset
                s1 := { s with code := a, digits := d }
                call := by
                  unfold asn1.Check.utf8
                  simp only [hz, ↓reduceIte, lift, bind_tc_ok, bind_ok, hne, Bool.false_eq_true,
                    hm, ha, hdd, core.option.Option.ok_or, Library.result_branch_ok, hd0']
                  rw [ite_false_of _ _ (fun h => hlt (hmin.1 h)), hucs a]
                  simp only [bind_tc_ok, bind_ok, hu', ↓reduceIte, escape_char_effect]
                  rw [ite_true_of _ _ hcnd]
                tagEq := rfl, countEq := rfl, firstEq := rfl, lastEq := rfl
                onNone := fun _ => rfl
                onSome := fun st' h => by simp [ustepWith, absUtf8, h1, hc, hlt, hu, hf] at h
              }⟩
            · have hcnd : ¬ (({ s with code := a, digits := d } : asn1.Check).escape = true ∧
                  48 ≤ a.val ∧ a.val ≤ 126) := by rw [hav]; exact hf
              refine ⟨{
                r := .Ok ()
                s1 := { s with code := a, digits := d, escape := escStepNat s.escape a.val }
                call := by
                  unfold asn1.Check.utf8
                  simp only [hz, ↓reduceIte, lift, bind_tc_ok, bind_ok, hne, Bool.false_eq_true,
                    hm, ha, hdd, core.option.Option.ok_or, Library.result_branch_ok, hd0']
                  rw [ite_false_of _ _ (fun h => hlt (hmin.1 h)), hucs a]
                  simp only [bind_tc_ok, bind_ok, hu', ↓reduceIte, escape_char_effect]
                  rw [ite_false_of _ _ hcnd]
                tagEq := rfl, countEq := rfl, firstEq := rfl, lastEq := rfl
                onNone := fun h => by simp [ustepWith, absUtf8, h1, hc, hlt, hu, hf] at h
                onSome := fun st' h => by
                  simp only [ustepWith, absUtf8, h1, hc, hlt, hu, hf, one_ne_zero, ↓reduceIte, ne_eq,
                    Bool.true_eq_false, not_true_eq_false, not_false_eq_true, false_or, or_false,
                    Option.some.injEq] at h
                  subst h; exact ⟨rfl, by simp [absUtf8, hav, hdv, h1]⟩
              }⟩
          | false =>
            have hu' : isUcs a.val = false := by rw [hav]; exact hu
            refine ⟨{
              r := .Err .Charset
              s1 := { s with code := a, digits := d }
              call := by
                unfold asn1.Check.utf8
                simp only [hz, ↓reduceIte, lift, bind_tc_ok, bind_ok, hne, Bool.false_eq_true,
                  hm, ha, hdd, core.option.Option.ok_or, Library.result_branch_ok, hd0']
                rw [ite_false_of _ _ (fun h => hlt (hmin.1 h)), hucs a]
                simp only [bind_tc_ok, bind_ok, hu', Bool.false_eq_true, ↓reduceIte]
              tagEq := rfl, countEq := rfl, firstEq := rfl, lastEq := rfl
              onNone := fun _ => rfl
              onSome := fun st' h => by simp [ustepWith, absUtf8, h1, hc, hlt, hu] at h
            }⟩
      · have hd0' : (d != 0#u8) = true := by
          simp only [bne_iff_ne, ne_eq]; intro h; have := congrArg UScalar.val h
          rw [hdv] at this; simp at this; omega
        refine ⟨{
          r := .Ok ()
          s1 := { s with code := a, digits := d }
          call := by
            unfold asn1.Check.utf8
            simp only [hz, ↓reduceIte, lift, bind_tc_ok, bind_ok, hne, Bool.false_eq_true,
              hm, ha, hdd, core.option.Option.ok_or, Library.result_branch_ok, hd0']
          tagEq := rfl, countEq := rfl, firstEq := rfl, lastEq := rfl
          onNone := fun h => by simp [ustepWith, absUtf8, hd0, h1, hc] at h
          onSome := fun st' h => by
            simp only [ustepWith, absUtf8, hd0, h1, hc, ↓reduceIte, ne_eq, not_true_eq_false,
              not_false_eq_true, Option.some.injEq] at h
            subst h; exact ⟨rfl, by simp [absUtf8, hav, hdv]⟩
        }⟩
    · have hne : ((b &&& 192#u8) != 128#u8) = true := by
        simp only [bne_iff_ne, ne_eq]; intro h; exact hc ((and192_val b).1 h)
      refine ⟨{
        r := .Err .Charset
        s1 := s
        call := by
          unfold asn1.Check.utf8
          simp only [hz, ↓reduceIte, lift, bind_tc_ok, bind_ok, hne]
        tagEq := rfl, countEq := rfl, firstEq := rfl, lastEq := rfl
        onNone := fun _ => rfl
        onSome := fun st' h => by simp [ustepWith, absUtf8, hd0, hc] at h
      }⟩

end Asn1Proofs.Effect
