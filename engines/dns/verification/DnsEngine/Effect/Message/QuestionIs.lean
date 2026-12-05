import FictionetEngineDns

/-! # `Message::question_is`, the one place proofs read it

`question_is` answers whether the message's question is ours: the QTYPE
and QCLASS (`be16` 4 and 2 octets before `question_end`) are ours, and
`name_is` finds our name at `question_at`. A question that ends before
octet 4 is not ours. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false

namespace DnsEffect.Message

variable {B : Type} {R : Std.Usize}

private theorem ok_of_spec {α : Type _} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ v, m = ok v ∧ P v := by
  cases m <;> simp_all

private theorem bind_eq_ok {α β : Type} {m : Result α} {f : α → Result β} {y : β} :
    Aeneas.Std.bind m f = ok y ↔ ∃ x, m = ok x ∧ f x = ok y := by
  constructor
  · intro h
    cases hm : m with
    | ret x => rw [hm, bind_ok] at h; exact ⟨x, rfl, h⟩
    | vis e k =>
      rw [hm, bind_vis] at h
      have h1 : (ok y : Result β) ⦃ fun _ => True ⦄ := by simp
      rw [← h] at h1; simp at h1
    | div =>
      rw [hm, bind_div] at h
      have h1 : (ok y : Result β) ⦃ fun _ => True ⦄ := by simp
      rw [← h] at h1; simp at h1
  · rintro ⟨x, hm, hf⟩
    rw [hm, bind_ok, hf]

private theorem sub_iff (a b r : Std.Usize) : a - b = ok r ↔ r.val + b.val = a.val := by
  constructor
  · intro e
    have h := UScalar.sub_equiv a b
    rw [e] at h
    simp at h
    omega
  · intro e
    obtain ⟨z, hz, hzv⟩ := ok_of_spec (UScalar.sub_spec (x := a) (y := b) (by scalar_tac))
    rw [hz, UScalar.eq_of_val_eq (show z.val = r.val by omega)]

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
      obtain ⟨bytes, hb, e⟩ := bind_eq_ok.mp e
      obtain ⟨typeAt, hta, e⟩ := bind_eq_ok.mp e
      obtain ⟨t, ht, e⟩ := bind_eq_ok.mp e
      have vta := (sub_iff _ _ _).mp hta
      by_cases hne : t = qtype
      · subst hne
        simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at e
        obtain ⟨classAt, hca, e⟩ := bind_eq_ok.mp e
        obtain ⟨c, hc, e⟩ := bind_eq_ok.mp e
        have vca := (sub_iff _ _ _).mp hca
        by_cases hcne : c = qclass
        · subst hcne
          simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at e
          exact .asked hb (by simpa [hcast] using vta) ht (by simpa [hcast] using vca) hc hcastAt e
        · simp only [bne_iff_ne.mpr hcne, ↓reduceIte, ok.injEq] at e
          subst e
          exact .otherClass hb (by simpa [hcast] using vta) ht (by simpa [hcast] using vca) hc hcne
      · simp only [bne_iff_ne.mpr hne, ↓reduceIte, ok.injEq] at e
        subst e
        exact .otherType hb (by simpa [hcast] using vta) ht hne
    · intro run
      cases run with
      | short lt => exact absurd lt (by scalar_tac)
      | otherType octets atType readType ne =>
        rw [octets, bind_ok, bind_eq_ok]
        refine ⟨_, (sub_iff _ _ _).mpr (by simp [hcast]; omega), ?_⟩
        rw [readType, bind_ok]
        simp only [bne_iff_ne.mpr ne, ↓reduceIte]
      | otherClass octets atType readType atClass readClass ne =>
        rw [octets, bind_ok, bind_eq_ok]
        refine ⟨_, (sub_iff _ _ _).mpr (by simp [hcast]; omega), ?_⟩
        rw [readType, bind_ok]
        simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        rw [bind_eq_ok]
        refine ⟨_, (sub_iff _ _ _).mpr (by simp [hcast]; omega), ?_⟩
        rw [readClass, bind_ok]
        simp only [bne_iff_ne.mpr ne, ↓reduceIte]
      | asked octets atType readType atClass readClass atName found =>
        rw [octets, bind_ok, bind_eq_ok]
        refine ⟨_, (sub_iff _ _ _).mpr (by simp [hcast]; omega), ?_⟩
        rw [readType, bind_ok]
        simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        rw [bind_eq_ok]
        refine ⟨_, (sub_iff _ _ _).mpr (by simp [hcast]; omega), ?_⟩
        rw [readClass, bind_ok]
        simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        rw [show UScalar.cast .Usize self.question_at = _ from
          UScalar.eq_of_val_eq (hcastAt.trans atName.symm)]
        exact found

end DnsEffect.Message
