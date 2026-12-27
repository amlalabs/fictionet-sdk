import SshProofs.Effect.Codec.Names

/-! # Language tag check effects (`check_tags_loop`, `check_tags`) -/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

open Aeneas Aeneas.Std Result
open fictionet_proto_ssh

namespace SshCodec

open Ssh Ssh.WireProps SshPacket SshNameFacts SshTextFacts

/-! ## Language tags -/

theorem nat_lor_letter : ∀ n < 256,
    (decide (97 ≤ n ||| 32) && decide (n ||| 32 ≤ 122)) =
      (decide (65 ≤ n) && decide (n ≤ 90) || decide (97 ≤ n) && decide (n ≤ 122)) := by
  decide +kernel

theorem letter_eq (c : U8) :
    (decide (97#u8 ≤ c ||| 32#u8) && decide (c ||| 32#u8 ≤ 122#u8)) = isAlpha (oct c) := by
  have hc : c.val < 256 := c.hBounds
  have h := nat_lor_letter c.val hc
  unfold isAlpha
  simp only [UInt8.le_iff_toNat_le, oct_toNat, UScalar.le_equiv, UScalar.val_or]
  convert h using 2 <;> simp

theorem digit_eq (c : U8) : (decide (48#u8 ≤ c) && decide (c ≤ 57#u8)) = isDigit (oct c) := by
  unfold isDigit
  simp only [UInt8.le_iff_toNat_le, oct_toNat, UScalar.le_equiv]
  simp

/-- The loop of `check_tags` decides `tagsLoop` on the octets from `at`. -/
theorem check_tags_loop_spec (data : Slice U8) (list : Bool) (n : Usize) (sub : Bool) (a : Usize)
    (ha : a.val ≤ data.length) (hn : n.val ≤ 8) :
    ssh.check_tags_loop data list n sub a ⦃ r =>
      r = if tagsLoop list (octs data.val).isEmpty n.val sub ((octs data.val).drop a.val)
        then .Ok () else .Err .Name ⦄ := by
  have hdl : data.val.length = data.length := rfl
  generalize hk : data.length - a.val = k
  induction k using Nat.strong_induction_on generalizing a n sub with
  | _ k ih =>
  rw [ssh.check_tags_loop]
  split
  · rename_i hlt
    have hlt' : a.val < data.length := by scalar_tac
    step as ⟨octet, hoct⟩
    rw [drop_index data.val a.val (by omega), ← hoct]
    split
    · rename_i h44
      have h44' : oct octet = 44 := by rw [h44]; rfl
      simp only [tagsLoop, h44', ↓reduceIte]
      split
      · rename_i hbad
        simp only [WP.spec_ok]
        have : (list && decide (n.val ≠ 0)) = false := by
          simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hbad
          rcases hbad with h | h
          · simp [h]
          · simp [UScalar.eq_equiv] at h; simp [h]
        simp only [this, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      · rename_i hgood
        simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', not_or, not_not,
          Bool.not_eq_false] at hgood
        step as ⟨a1, ha1⟩
        apply WP.spec_mono (ih (data.length - a1.val) (by omega) 0#usize false a1
          (by omega) (by simp) rfl)
        intro r hr
        rw [hr, show a1.val = a.val + 1 by omega]
        have hn0 : n.val ≠ 0 := by
          intro e; apply hgood.2; exact UScalar.eq_of_val_eq (by simpa using e)
        simp [hgood.1, hn0]
    · rename_i h44
      have h44' : oct octet ≠ 44 := by
        intro e; apply h44; exact (oct_eq_iff octet 44#u8).mp e
      simp only [tagsLoop, h44', ↓reduceIte]
      split
      · rename_i h45
        have h45' : oct octet = 45 := by rw [h45]; rfl
        simp only [h45', ↓reduceIte]
        split
        · rename_i h0
          simp only [WP.spec_ok]
          have : n.val = 0 := by simpa [UScalar.eq_equiv] using h0
          simp [this]
        · rename_i h0
          step as ⟨a1, ha1⟩
          apply WP.spec_mono (ih (data.length - a1.val) (by omega) 0#usize true a1
            (by omega) (by simp) rfl)
          intro r hr
          rw [hr, show a1.val = a.val + 1 by omega]
          have hn0 : n.val ≠ 0 := by
            intro e; apply h0; exact UScalar.eq_of_val_eq (by simpa using e)
          simp [hn0]
      · rename_i h45
        have h45' : oct octet ≠ 45 := by
          intro e; apply h45; exact (oct_eq_iff octet 45#u8).mp e
        simp only [h45', ↓reduceIte]
        step as ⟨i1, hi1, hi1b⟩
        step as ⟨i2, hi2, hi2b⟩
        have hcls : ((decide (97#u8 ≤ i1) && decide (i2 ≤ 122#u8)) ||
            (sub && (decide (48#u8 ≤ octet) && decide (octet ≤ 57#u8)))) =
            (isAlpha (oct octet) || (sub && isDigit (oct octet))) := by
          have e1 : i1 = octet ||| 32#u8 := UScalar.eq_of_val_eq (by rw [hi1])
          have e2 : i2 = octet ||| 32#u8 := UScalar.eq_of_val_eq (by rw [hi2])
          rw [e1, e2, letter_eq, digit_eq]
        split
        · rename_i hok
          have hok' : (isAlpha (oct octet) || (sub && isDigit (oct octet))) = true := by
            rw [← hcls]; simpa using hok
          rw [ite_pos' hok']
          step as ⟨n1, hn1⟩
          split
          · rename_i hbig
            simp only [WP.spec_ok]
            have : ¬ n.val + 1 ≤ 8 := by scalar_tac
            simp [this]
          · rename_i hsmall
            step as ⟨a1, ha1⟩
            apply WP.spec_mono (ih (data.length - a1.val) (by omega) n1 sub a1
              (by omega) (by scalar_tac) rfl)
            intro r hr
            rw [hr, show a1.val = a.val + 1 by omega, hn1]
            have : n.val + 1 ≤ 8 := by scalar_tac
            simp [this]
        · rename_i hbad
          have hbad' : ¬ (isAlpha (oct octet) || (sub && isDigit (oct octet))) = true := by
            rw [← hcls]; simpa using hbad
          rw [ite_neg' hbad']
          simp
  · rename_i hge
    have ha' : a.val = data.length := by scalar_tac
    rw [ha', ← hdl, drop_length]
    simp only [tagsLoop]
    step as ⟨b, hb⟩
    have he : (octs data.val).isEmpty = b := by
      have : (octs data.val).isEmpty = decide (data.length = 0) := by
        unfold octs Slice.length; cases data.val <;> simp
      rw [this]
      cases b <;> simp_all
    rw [he]
    split
    · rename_i hbad
      simp only [WP.spec_ok]
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hbad
      have hn0 : n.val = 0 := by simpa [UScalar.eq_equiv] using hbad.2
      have hb' : b = false := by simpa using hbad.1
      simp [hn0, hb']
    · rename_i hgood
      simp only [WP.spec_ok]
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', not_and] at hgood
      have : (b || decide (n.val ≠ 0)) = true := by
        cases b
        · have := hgood (by simp)
          have : n.val ≠ 0 := fun e => this (UScalar.eq_of_val_eq (by simpa using e))
          simp [this]
        · rfl
      simp only [this, ↓reduceIte]

/-- What `check_tags` accepts: one tag `validLangTag` (or none), or a list,
empty or of tags `validLangTag` and not empty. -/
def tagsRule : ssh.Items → Bytes → Bool
  | .One, d => validLangTag d
  | .List, d => d.isEmpty || (splitOnByte 44 d).all (fun t => validLangTag t && !t.isEmpty)

theorem check_tags_spec (data : Slice U8) (items : ssh.Items) :
    ssh.check_tags data items ⦃ r =>
      r = if tagsRule items (octs data.val) then .Ok () else .Err .Name ⦄ := by
  unfold ssh.check_tags
  have h0 : (0#usize : Usize).val = 0 := rfl
  cases items
  · simp only [bind_ok]
    apply WP.spec_mono (check_tags_loop_spec data false 0#usize false 0#usize (by simp) (by simp))
    intro r hr
    rw [hr]
    simp only [h0, List.drop_zero, tagsRule, tagsLoop_one]
    rfl
  · simp only [bind_ok]
    apply WP.spec_mono (check_tags_loop_spec data true 0#usize false 0#usize (by simp) (by simp))
    intro r hr
    rw [hr]
    simp only [h0, List.drop_zero, tagsRule, tagsLoop_list]
    rfl


end SshCodec
