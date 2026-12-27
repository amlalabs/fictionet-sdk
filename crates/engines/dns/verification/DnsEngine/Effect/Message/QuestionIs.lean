import FictionetEngineDns
import Library
import DnsEngine.Effect.Lib.Scalar
import DnsEngine.Effect.Lib.Bind

/-! # `Message::question_is`, the one place proofs read it

`question_is` answers whether the message's question is ours: the QTYPE
and QCLASS (`be16` 4 and 2 octets before `question_end`) are ours, and
`name_is` finds our name at `question_at`. A question that ends before
octet 4 is not ours. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns DnsEffect.Lib

set_option autoImplicit false

namespace DnsEffect.Message

variable {B : Type} {R : Std.Usize}

/-- What `question_is` answers. -/
inductive QuestionIs (inst : message.Octets B) (self : message.Message B R) (nm : names.Name)
    (qtype qclass : Std.U16) : Bool → Prop
  /-- The question ends before octet 4. -/
  | short (lt : self.question_end.val < 4) : QuestionIs inst self nm qtype qclass false
  /-- The QTYPE is not ours. -/
  | otherType {bytes : Slice Std.U8} {typeAt : Std.Usize} {t : Std.U16}
      (octets : inst.octets self.octets = ok bytes) (atType : typeAt.val + 4 = self.question_end.val)
      (readType : message.be16 bytes typeAt = ok t) (ne : t ≠ qtype) :
      QuestionIs inst self nm qtype qclass false
  /-- The QTYPE is ours, the QCLASS is not. -/
  | otherClass {bytes : Slice Std.U8} {typeAt classAt : Std.Usize} {c : Std.U16}
      (octets : inst.octets self.octets = ok bytes) (atType : typeAt.val + 4 = self.question_end.val)
      (readType : message.be16 bytes typeAt = ok qtype)
      (atClass : classAt.val + 2 = self.question_end.val)
      (readClass : message.be16 bytes classAt = ok c) (ne : c ≠ qclass) :
      QuestionIs inst self nm qtype qclass false
  /-- The QTYPE and QCLASS are ours: `name_is` at `question_at` answers. -/
  | asked {bytes : Slice Std.U8} {typeAt classAt nameAt : Std.Usize} {r : Bool}
      (octets : inst.octets self.octets = ok bytes) (atType : typeAt.val + 4 = self.question_end.val)
      (readType : message.be16 bytes typeAt = ok qtype)
      (atClass : classAt.val + 2 = self.question_end.val)
      (readClass : message.be16 bytes classAt = ok qclass)
      (atName : nameAt.val = self.question_at.val)
      (found : message.Message.name_is inst self nameAt nm = ok r) :
      QuestionIs inst self nm qtype qclass r

/-- The effect lemma of `Message::question_is`. -/
theorem question_is_effect (inst : message.Octets B) (self : message.Message B R)
    (nm : names.Name) (qtype qclass : Std.U16) (r : Bool) :
    message.Message.question_is inst self nm qtype qclass = ok r ↔
      QuestionIs inst self nm qtype qclass r := by
  unfold message.Message.question_is
  simp only [lift, bind_ok]
  have hcast : (UScalar.cast .Usize self.question_end).val = self.question_end.val := by scalar_tac
  have hcastAt : (UScalar.cast .Usize self.question_at).val = self.question_at.val := by
    scalar_tac
  by_cases hlt : UScalar.cast .Usize self.question_end < 4#usize
  · have hl : self.question_end.val < 4 := by scalar_tac
    simp only [hlt, ↓reduceIte, ok.injEq]
    constructor
    · intro e; subst e; exact .short hl
    · intro run
      cases run with
      | short _ => rfl
      | otherType _ atType => omega
      | otherClass _ atType => omega
      | asked _ atType => omega
  · simp only [hlt, ↓reduceIte]
    constructor
    · intro e
      obtain ⟨bytes, hb, e⟩ := Library.bind_eq_ok.mp e
      obtain ⟨typeAt, hta, e⟩ := Library.bind_eq_ok.mp e
      obtain ⟨t, ht, e⟩ := Library.bind_eq_ok.mp e
      have vta := (usize_sub_iff _ _ _).mp hta
      by_cases hne : t = qtype
      · subst hne
        simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at e
        obtain ⟨classAt, hca, e⟩ := Library.bind_eq_ok.mp e
        obtain ⟨c, hc, e⟩ := Library.bind_eq_ok.mp e
        have vca := (usize_sub_iff _ _ _).mp hca
        by_cases hcne : c = qclass
        · subst hcne
          simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at e
          exact .asked hb (by simp [hcast] at vta ⊢; omega) ht (by simp [hcast] at vca ⊢; omega) hc hcastAt e
        · simp only [bne_iff_ne.mpr hcne, ↓reduceIte, ok.injEq] at e
          subst e
          exact .otherClass hb (by simp [hcast] at vta ⊢; omega) ht (by simp [hcast] at vca ⊢; omega) hc hcne
      · simp only [bne_iff_ne.mpr hne, ↓reduceIte, ok.injEq] at e
        subst e
        exact .otherType hb (by simp [hcast] at vta ⊢; omega) ht hne
    · intro run
      cases run with
      | short lt => exact absurd lt (by scalar_tac)
      | @otherType bytes typeAt t octets atType readType ne =>
        rw [octets, bind_ok, Library.bind_eq_ok]
        refine ⟨typeAt, (usize_sub_iff _ _ _).mpr ⟨by simp [hcast]; omega, by simp [hcast]; omega⟩, ?_⟩
        rw [readType, bind_ok]
        simp only [bne_iff_ne.mpr ne, ↓reduceIte]
      | @otherClass bytes typeAt classAt c octets atType readType atClass readClass ne =>
        rw [octets, bind_ok, Library.bind_eq_ok]
        refine ⟨typeAt, (usize_sub_iff _ _ _).mpr ⟨by simp [hcast]; omega, by simp [hcast]; omega⟩, ?_⟩
        rw [readType, bind_ok]
        simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        rw [Library.bind_eq_ok]
        refine ⟨classAt, (usize_sub_iff _ _ _).mpr ⟨by simp [hcast]; omega, by simp [hcast]; omega⟩, ?_⟩
        rw [readClass, bind_ok]
        simp only [bne_iff_ne.mpr ne, ↓reduceIte]
      | @asked bytes typeAt classAt nameAt _ octets atType readType atClass readClass atName found =>
        rw [octets, bind_ok, Library.bind_eq_ok]
        refine ⟨typeAt, (usize_sub_iff _ _ _).mpr ⟨by simp [hcast]; omega, by simp [hcast]; omega⟩, ?_⟩
        rw [readType, bind_ok]
        simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        rw [Library.bind_eq_ok]
        refine ⟨classAt, (usize_sub_iff _ _ _).mpr ⟨by simp [hcast]; omega, by simp [hcast]; omega⟩, ?_⟩
        rw [readClass, bind_ok]
        simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        rw [show UScalar.cast .Usize self.question_at = _ from
          UScalar.eq_of_val_eq (hcastAt.trans atName.symm)]
        exact found

end DnsEffect.Message
