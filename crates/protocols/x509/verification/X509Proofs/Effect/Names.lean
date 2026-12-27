import Library
import FictionetProtoX509.Groups.x509_ia5_byte
import FictionetProtoX509.Groups.x509_is_letter
import FictionetProtoX509.Groups.x509_pem_blank
import FictionetProtoX509.Groups.x509_uri_first_state
import FictionetProtoX509.Groups.x509_uri_scheme_state

open Aeneas Aeneas.Std Result fictionet_proto_x509


namespace X509Proofs.Effect

theorem litU {ty : UScalarTy} (a b : UScalar ty) : a = b ↔ a.val = b.val :=
  ⟨congrArg _, UScalar.eq_of_val_eq⟩

/-- Pure ASCII letter predicate. -/
def isAlphaNat (c : Nat) : Prop :=
  (65 ≤ c ∧ c ≤ 90) ∨ (97 ≤ c ∧ c ≤ 122)

/-- Pure ASCII digit predicate. -/
def isDigitNat (c : Nat) : Prop :=
  48 ≤ c ∧ c ≤ 57

/-- Pure URI scheme continuation character predicate. -/
def isSchemeCharNat (c : Nat) : Prop :=
  isAlphaNat c ∨ isDigitNat c ∨ c = 43 ∨ c = 45 ∨ c = 46

/-- Pure non-line-ending PEM whitespace byte predicate. -/
def isPemBlankNat (c : Nat) : Prop :=
  c = 32 ∨ c = 9 ∨ c = 11 ∨ c = 12

instance (c : Nat) : Decidable (isAlphaNat c) := by
  unfold isAlphaNat; infer_instance

instance (c : Nat) : Decidable (isDigitNat c) := by
  unfold isDigitNat; infer_instance

instance (c : Nat) : Decidable (isSchemeCharNat c) := by
  unfold isSchemeCharNat isAlphaNat isDigitNat; infer_instance

instance (c : Nat) : Decidable (isPemBlankNat c) := by
  unfold isPemBlankNat; infer_instance

theorem ia5_byte_effect (a : Bool) (b : U8) :
    x509.ia5_byte a b = ok (a && decide (b.val < 128)) := by
  unfold x509.ia5_byte
  congr 2

theorem is_letter_effect (b : U8) :
    x509.is_letter b = ok (decide (isAlphaNat b.val)) := by
  have e1 : 97#u8 ≤ b ↔ 97 ≤ b.val := by constructor <;> intro h <;> scalar_tac
  have e2 : b ≤ 122#u8 ↔ b.val ≤ 122 := by constructor <;> intro h <;> scalar_tac
  have e3 : 65#u8 ≤ b ↔ 65 ≤ b.val := by constructor <;> intro h <;> scalar_tac
  have e4 : b ≤ 90#u8 ↔ b.val ≤ 90 := by constructor <;> intro h <;> scalar_tac
  unfold x509.is_letter
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [ge_iff_le, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, e1, e2, e3, e4,
    isAlphaNat]
  omega

theorem is_digit_effect (b : U8) :
    x509.is_digit b = ok (decide (isDigitNat b.val)) := by
  unfold x509.is_digit
  congr 1

theorem uri_first_state_effect (b : U8) :
    x509.uri_first_state b = ok (if isAlphaNat b.val then 1#u8 else 4#u8) := by
  unfold x509.uri_first_state
  rw [is_letter_effect]
  simp only [bind_ok]
  by_cases h : isAlphaNat b.val <;> simp [h]

theorem uri_scheme_state_effect (b : U8) :
    x509.uri_scheme_state b =
      ok (if b.val = 58 then 2#u8 else if isSchemeCharNat b.val then 1#u8 else 4#u8) := by
  unfold x509.uri_scheme_state
  by_cases h58 : b.val = 58
  · have : b = 58#u8 := (litU b 58#u8).mpr h58
    simp only [eq_true this, h58, ↓reduceIte]
  · have hne : ¬ b = 58#u8 := fun h => h58 ((litU b 58#u8).mp h)
    simp only [hne, h58, ↓reduceIte, is_letter_effect, is_digit_effect, bind_ok]
    have hc : ((((decide (isAlphaNat b.val) || decide (isDigitNat b.val)) ||
        decide (b = 43#u8)) || decide (b = 45#u8)) || decide (b = 46#u8)) =
          decide (isSchemeCharNat b.val) := by
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.or_eq_true, decide_eq_true_eq, litU b]
      unfold isSchemeCharNat
      have v43 : (43#u8).val = 43 := rfl
      have v45 : (45#u8).val = 45 := rfl
      have v46 : (46#u8).val = 46 := rfl
      rw [v43, v45, v46]
      tauto
    rw [hc]
    by_cases h : isSchemeCharNat b.val <;> simp [h]

theorem pem_blank_effect (b : U8) :
    x509.pem_blank b = ok (decide (isPemBlankNat b.val)) := by
  have v : (32#u8).val = 32 ∧ (9#u8).val = 9 ∧ (11#u8).val = 11 ∧ (12#u8).val = 12 :=
    ⟨rfl, rfl, rfl, rfl⟩
  unfold x509.pem_blank
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true, decide_eq_true_eq, litU b, v.1, v.2.1, v.2.2.1, v.2.2.2, isPemBlankNat]
  omega

end X509Proofs.Effect
