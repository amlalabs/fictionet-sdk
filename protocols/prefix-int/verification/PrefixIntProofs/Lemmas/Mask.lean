module

public import FictionetProtoPrefixInt.Groups.prefix_int_mask
public import Library
public import PrefixInt.Facts.ProtoSpec
public import PrefixIntProofs.Lemmas.SpecFacts
public import PrefixIntProofs.Lemmas.Octets
public import PrefixIntProofs.Lemmas.PrefixSize

@[expose] public section

open Aeneas Aeneas.Std Result
open Library
open fictionet_proto_prefix_int
open PrefixInt
open PrefixIntFacts

namespace PrefixIntRefines

theorem mask_spec (p : U8) :
    ∃ m q, prefix_int.mask p = ok m ∧ (1 ≤ p.val → p.val ≤ 8 → q = p) ∧
      m.val = 2 ^ q.val - 1 := by
  obtain ⟨q, hq, h1, h8, hqp⟩ := prefix_size_spec p
  unfold prefix_int.mask
  simp only [hq, bind_ok]
  split
  · rename_i h
    refine ⟨255#u8, q, rfl, hqp, ?_⟩
    rw [h]; rfl
  · rename_i h
    have hq8 : q.val < 8 := by
      have : q.val ≠ 8 := fun hv => h (by scalar_tac)
      omega
    have hs := U8.ShiftLeft_spec 1#u8 q (by simpa using hq8)
    obtain ⟨i, hi, hiv, _⟩ := ok_of_spec hs
    have hiv' : i.val = 2 ^ q.val := by
      have h1v : (1#u8).val = 1 := rfl
      have hsz : U8.size = 2 ^ 8 := by simp [U8.size, U8.numBits]
      rw [hiv, h1v, Nat.shiftLeft_eq, Nat.one_mul, hsz]
      exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) hq8)
    have hpos : 1 ≤ i.val := by rw [hiv']; exact Nat.one_le_two_pow
    obtain ⟨j, hj, hjv⟩ := ok_of_spec (U8.sub_spec (x := i) (y := 1#u8) (by simpa using hpos))
    refine ⟨j, q, ?_, hqp, ?_⟩
    · simp only [hi, bind_ok]; exact hj
    · rw [hjv.1, hiv']; rfl


end PrefixIntRefines
