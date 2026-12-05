import SshProofs.Effect.Codec.Tags
import SshProofs.Effect.Codec.Utf8

/-! # Multiple-precision integer and content check effects (`check_mpint`, `Content.check`) -/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

open Aeneas Aeneas.Std Result
open fictionet_proto_ssh

namespace SshCodec

open Ssh Ssh.WireProps SshPacket SshNameFacts SshTextFacts

/-! ## Multiple-precision integers -/

theorem check_mpint_spec (data : Slice U8) :
    ssh.check_mpint data ⦃ r => r = if mpintMinimal (octs data.val) then .Ok () else .Err .Mpint ⦄ := by
  unfold ssh.check_mpint
  have hdl : data.val.length = data.length := rfl
  dsimp only
  by_cases h2 : data.len ≥ 2#usize
  · rw [ite_pos' h2]
    have h2' : 2 ≤ data.length := by scalar_tac
    step as ⟨first, hf⟩
    step as ⟨second, hs⟩
    obtain ⟨x0, x1, rest, hx⟩ : ∃ x0 x1 rest, data.val = x0 :: x1 :: rest := by
      match h : data.val, h2' with
      | x0 :: x1 :: rest, _ => exact ⟨x0, x1, rest, rfl⟩
      | [], h' => simp [Slice.length, h] at h'
      | [_], h' => simp [Slice.length, h] at h'
    have e0 : first = x0 := by simp [hf, hx]
    have e1 : second = x1 := by simp [hs, hx]
    subst e0 e1
    rw [hx]
    simp only [octs, List.map_cons]
    have l128 : (128 : UInt8) ≤ oct second ↔ ¬ second < 128#u8 := by
      rw [show (128 : UInt8) = oct 128#u8 from rfl, oct_le_oct]
      constructor <;> intro h <;> scalar_tac
    have g128 : oct second < 128 ↔ ¬ second ≥ 128#u8 := by
      rw [show (128 : UInt8) = oct 128#u8 from rfl, oct_lt_oct]
      constructor <;> intro h <;> scalar_tac
    have key : mpintMinimal (oct first :: oct second :: List.map oct rest) = true ↔
        ¬ ((first = 0#u8 ∧ second < 128#u8) ∨ (first = 255#u8 ∧ second ≥ 128#u8)) := by
      rw [mpintMinimal_cons2]
      by_cases h0 : first = 0#u8
      · have e : oct first = 0 := by rw [h0]; rfl
        have n : ¬ (0#u8 : U8) = 255#u8 := by decide
        rw [ite_pos' e, decide_eq_true_iff, l128, h0]
        simp [n]
      · have e : ¬ oct first = 0 := fun x => h0 ((oct_eq_iff first 0#u8).mp x)
        rw [ite_neg' e]
        by_cases h1 : first = 255#u8
        · have e1 : oct first = 255 := by rw [h1]; rfl
          rw [ite_pos' e1, decide_eq_true_iff, g128, h1]
          simp
        · have e1 : ¬ oct first = 255 := fun x => h1 ((oct_eq_iff first 255#u8).mp x)
          rw [ite_neg' e1]
          simp [h0, h1]
    split
    · rename_i hbad
      simp only [WP.spec_ok]
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hbad
      have : ¬ mpintMinimal (oct first :: oct second :: List.map oct rest) = true :=
        fun h => (key.mp h) hbad
      rw [ite_neg' this]
    · rename_i hgood
      simp only [WP.spec_ok]
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hgood
      rw [ite_pos' (key.mpr hgood)]
  · rw [ite_neg' h2]
    by_cases h1 : data.len = 1#usize
    · rw [ite_pos' h1]
      step as ⟨x, hx⟩
      have hl : data.val.length = 1 := by scalar_tac
      obtain ⟨y, hy⟩ : ∃ y, data.val = [y] := by
        match h : data.val, hl with
        | [y], _ => exact ⟨y, rfl⟩
      have : x = y := by simp [hx, hy]
      subst this
      rw [hy]
      simp only [octs, List.map_cons, List.map_nil]
      split
      · rename_i hz
        subst hz
        simp only [WP.spec_ok]
        rfl
      · rename_i hz
        simp only [WP.spec_ok]
        have : oct x ≠ 0 := fun e => hz ((oct_eq_iff x 0#u8).mp e)
        simp [mpintMinimal, this]
    · rw [ite_neg' h1]
      simp only [WP.spec_ok]
      have hl : data.val.length = 0 := by scalar_tac
      rw [List.length_eq_zero_iff.mp hl]
      rfl

/-! ## Content rules -/

/-- What `Content::check` accepts: the RFC spec's rule for each kind of
string. -/
def contentRule : ssh.Content → Bytes → Bool
  | .Binary, _ => true
  | .Utf8, d => validUtf8 d
  | .Name, d => validAlgName d
  | .Names, d => d.isEmpty || (splitOnByte 44 d).all validAlgName
  | .Language, d => validLangTag d
  | .Languages, d => d.isEmpty || (splitOnByte 44 d).all (fun t => validLangTag t && !t.isEmpty)
  | .Mpint, d => mpintMinimal d

/-- The error `Content::check` gives for content that breaks its rule. -/
def contentError : ssh.Content → ssh.Error
  | .Binary => .Name
  | .Utf8 => .Utf8
  | .Name | .Names | .Language | .Languages => .Name
  | .Mpint => .Mpint

theorem content_check_spec (k : ssh.Content) (data : Slice U8) :
    ssh.Content.check k data ⦃ r =>
      r = if contentRule k (octs data.val) then .Ok () else .Err (contentError k) ⦄ := by
  unfold ssh.Content.check
  cases k
  · simp [contentRule]
  · exact check_utf8_spec data
  · exact check_names_spec data .One
  · exact check_names_spec data .List
  · exact check_tags_spec data .One
  · exact check_tags_spec data .List
  · exact check_mpint_spec data

end SshCodec
