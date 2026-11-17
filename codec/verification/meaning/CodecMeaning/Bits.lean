module

public import CodecMeaning.Counted

@[expose] public section

/-! # Bit layouts: a number split into fields

A `layout!` struct over a number (`struct S: u16 be { a: 3, b: 1, c: 12 }`)
reads the number with its `Uint` parser, then splits it: the fields are
the number's bit ranges, most significant first, each checked against its
rule. `bits_of` takes one range. What the struct reads is `bitsReads`: the
number's verdict, with its value split by the struct's `split`, and its
refusals through the number's `into`. The struct's parser is written by
`layout!` per struct; its theorem is in the records package, from the
number's theorem. -/

open Aeneas Aeneas.Std Result
open fictionet_codec CodecInputProofs Library Wire

namespace CodecMeaning

/-- The `width` bits of `n` that have `below` bits under them. -/
def bitsField (n below width : Nat) : Nat := n / 2 ^ below % 2 ^ width

theorem most_in_spec (width : U32) (h : width.val < 64) :
    ∃ m, layout.most_in width = ok m ∧ m.val = 2 ^ width.val - 1 := by
  unfold layout.most_in
  have hlt : width < 64#u32 := by scalar_tac
  obtain ⟨z, hz, hzv, -⟩ := ok_of_spec (U64.ShiftLeft_spec 1#u64 width (by scalar_tac))
  simp only [hlt, ↓reduceIte, hz, bind_ok]
  refine ⟨_, rfl, ?_⟩
  have hpow : 2 ^ width.val < U64.size := by
    rw [u64_size]
    exact Nat.pow_lt_pow_right (by omega) h
  have h1 : (1#u64 : U64).val = 1 := rfl
  have hz' : z.val = 2 ^ width.val := by
    rw [hzv, h1, Nat.shiftLeft_eq, Nat.one_mul]
    exact Nat.mod_eq_of_lt hpow
  have hS : UScalar.size UScalarTy.U64 = 18446744073709551616 := by
    rw [UScalar.size_def]; rfl
  rw [core.num.U64.wrapping_sub_val_eq, hz', hS, h1]
  have : 1 ≤ 2 ^ width.val := Nat.one_le_two_pow
  rw [u64_size] at hpow
  omega

/-- `bits_of` takes the `width` bits of `number` with `below` bits under
them. -/
theorem bits_of_spec (number : U64) (below width : U32) (hb : below.val < 64)
    (hw : width.val < 64) :
    ∃ r, layout.bits_of number below width = ok r ∧
      r.val = bitsField number.val below.val width.val := by
  unfold layout.bits_of
  have hlt : below < 64#u32 := by scalar_tac
  obtain ⟨z, hz, hzv, -⟩ := ok_of_spec (U64.ShiftRight_spec number below (by scalar_tac))
  obtain ⟨m, hm, hmv⟩ := most_in_spec width hw
  simp only [hlt, ↓reduceIte, hz, hm, bind_ok]
  refine ⟨_, rfl, ?_⟩
  rw [UScalar.val_and, hzv, hmv, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]
  rfl

section Reads

variable {N E V F : Type}

/-- What ending the input gives a bit layout, from the number's ending:
the number's `end` refusal through `into`; otherwise nothing, since the
layout gives only what the number gave while bytes came. -/
def Ending.bits (into : E → F) : Ending N E → Ending V F
  | .refuse e => .refuse (into e)
  | _ => .nothing

/-- What a bit layout reads, from what its number reads (`D`), the
number's refusals through `into`, `Size` as `size`, and `split`, which gives the struct of a
number or the refusal of its first failing rule. -/
def bitsReads (D : Bytes → Verdict N E) (into : E → F) (size : F) (split : N → Except F V)
    (l : Bytes) :
    Verdict V F :=
  match D l with
  | .last v n => match split v with
    | .ok s => .last s n
    | .error e => .refuse e n
  | .refuse e n => .refuse (into e) n
  | .short e => .short (e.bits into)
  -- A number that gives a part: the layout refuses `Size` (`size`) there.
  | .more _ n _ => .refuse size n

end Reads

end CodecMeaning
