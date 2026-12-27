module

public import FictionetProtoPrefixInt.Groups.prefix_int_MAX_BYTES
public import FictionetProtoPrefixInt.Groups.prefix_int_prefix_size
public import FictionetProtoPrefixInt.Groups.prefix_int_mask
public import Library
import all FictionetProtoPrefixInt.Groups.prefix_int_MAX_BYTES
import all FictionetProtoPrefixInt.Groups.prefix_int_mask
import all FictionetProtoPrefixInt.Groups.prefix_int_prefix_size

@[expose] public section

/-! # Pure effect lemmas for `MAX_BYTES`, `prefix_size`, and `mask` -/

open Aeneas Aeneas.Std Result
open Library
open fictionet_proto_prefix_int

namespace PrefixIntRefines

theorem max_bytes_eq : prefix_int.MAX_BYTES = 11#usize := by
  unfold prefix_int.MAX_BYTES; rfl

theorem max_bytes_val : prefix_int.MAX_BYTES.val = 11 := by
  rw [max_bytes_eq]; rfl

/-- Outcome of `prefix_size p`: clamped into `[1, 8]`, preserving valid inputs. -/
structure PrefixSizeOutcome (p q : U8) : Prop where
  call : prefix_int.prefix_size p = ok q
  oneLe : 1 ≤ q.val
  leEight : q.val ≤ 8
  preserves : 1 ≤ p.val → p.val ≤ 8 → q = p

theorem prefix_size_effect (p : U8) : ∃ q, PrefixSizeOutcome p q := by
  by_cases h0 : p = 0#u8
  · refine ⟨1#u8, {
      call := by unfold prefix_int.prefix_size; simp only [h0, ↓reduceIte]
      oneLe := by simp
      leEight := by simp
      preserves := fun h1 _ => by rw [h0] at h1; simp at h1
    }⟩
  · by_cases h8 : p > 8#u8
    · refine ⟨8#u8, {
        call := by unfold prefix_int.prefix_size; simp only [h0, h8, ↓reduceIte]
        oneLe := by simp
        leEight := by simp
        preserves := fun _ h => by scalar_tac
      }⟩
    · refine ⟨p, {
        call := by unfold prefix_int.prefix_size; simp only [h0, h8, ↓reduceIte]
        oneLe := by have : p.val ≠ 0 := fun hv => h0 (by scalar_tac); omega
        leEight := by scalar_tac
        preserves := fun _ _ => rfl
      }⟩

/-- Outcome of `mask p` given `prefix_size p = ok q`. -/
structure MaskOutcome (p m q : U8) : Prop where
  call : prefix_int.mask p = ok m
  valEq : m.val = 2 ^ q.val - 1

theorem mask_effect {p q : U8} (hq : prefix_int.prefix_size p = ok q)
    (h1 : 1 ≤ q.val) (h8 : q.val ≤ 8) :
    ∃ m, MaskOutcome p m q := by
  by_cases hq8 : q = 8#u8
  · refine ⟨255#u8, {
      call := by unfold prefix_int.mask; simp only [hq, bind_ok, hq8, ↓reduceIte]
      valEq := by rw [hq8]; rfl
    }⟩
  · have hqlt : q.val < 8 := by
      have : q.val ≠ 8 := fun hv => hq8 (by scalar_tac)
      omega
    obtain ⟨i, hi, hiv, _⟩ := ok_of_spec (U8.ShiftLeft_spec 1#u8 q (by simpa using hqlt))
    have hiv' : i.val = 2 ^ q.val := by
      have h1v : (1#u8).val = 1 := rfl
      have hsz : U8.size = 2 ^ 8 := by simp [U8.size, U8.numBits]
      rw [hiv, h1v, Nat.shiftLeft_eq, Nat.one_mul, hsz]
      exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) hqlt)
    have hpos : 1 ≤ i.val := by rw [hiv']; exact Nat.one_le_two_pow
    obtain ⟨j, hj, hjv⟩ := ok_of_spec (U8.sub_spec (x := i) (y := 1#u8) (by simpa using hpos))
    refine ⟨j, {
      call := by unfold prefix_int.mask; simp only [hq, bind_ok, hq8, ↓reduceIte, hi]; exact hj
      valEq := by rw [hjv.1, hiv']; rfl
    }⟩

end PrefixIntRefines
