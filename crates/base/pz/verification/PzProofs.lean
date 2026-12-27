module

public import FictionetPz
public import PzAttr
public import Pz.Effect.U16FromWire
public import Pz.Effect.Split
public import Mathlib.Tactic.IntervalCases
import all FictionetPz.Groups.RefSharedASliceU8T_from_parts
import all FictionetPz.Groups.byteorder_U16_Insts_Fictionet_pzIntoWire2_to_wire
import all FictionetPz.Groups.byteorder_U16_get
import all FictionetPz.Groups.byteorder_U16_new
import all FictionetPz.Groups.byteorder_U32
import all FictionetPz.Groups.byteorder_U32_Insts_Fictionet_pzIntoWire4_to_wire
import all FictionetPz.Groups.byteorder_U32_get
import all FictionetPz.Groups.byteorder_U32_new
import all FictionetPz.Groups.byteorder_U64_Insts_Fictionet_pzFromWire8_from_wire
import all FictionetPz.Groups.byteorder_U64_Insts_Fictionet_pzIntoWire8_to_wire
import all FictionetPz.Groups.byteorder_U64_get
import all FictionetPz.Groups.byteorder_U64_new
import all FictionetPz.Groups.take

/-! # What every derived struct's Lean block uses

The derives write, per struct, a pure `pz_read : [u8; N] → Self` and
`pz_write : Self → [u8; N]`, and the trait methods around them. This file
holds what is the same for every struct: the one length check (`split`),
the counted part of a variable-size record (`take`), the prefix copy behind
`write_to_prefix`, the big-endian integers, and the tactics each block calls
once. Every theorem is about the Aeneas translation of `pz/src/lib.rs`. -/

@[expose] public section

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

open Aeneas Aeneas.Std Result

namespace Pz

/-! ## Arrays read at a literal index -/

theorem arr_index {α : Type} [Inhabited α] {n : Usize} (a : Std.Array α n) (i : Usize)
    (h : i.val < n.val) : Std.Array.index_usize a i = ok a.val[i.val]! := by
  unfold Std.Array.index_usize
  have h' : i.val < a.val.length := by simp [h]
  have : a[i]? = some a.val[i.val] := by
    simp [Std.Array.getElem?_Usize_eq, List.getElem?_eq_getElem h']
  rw [this]
  simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem h']

/-! ## The integers -/

@[pz_wire] theorem u32_from_wire (b : Std.Array U8 4#usize) :
    fictionet_pz.byteorder.U32.Insts.Fictionet_pzFromWire4.from_wire b = ok b := by
  unfold fictionet_pz.byteorder.U32.Insts.Fictionet_pzFromWire4.from_wire
  rfl
@[pz_wire] theorem u64_from_wire (b : Std.Array U8 8#usize) :
    fictionet_pz.byteorder.U64.Insts.Fictionet_pzFromWire8.from_wire b = ok b := by
  unfold fictionet_pz.byteorder.U64.Insts.Fictionet_pzFromWire8.from_wire
  rfl
@[pz_wire] theorem u16_to_wire (b : fictionet_pz.byteorder.U16) :
    fictionet_pz.byteorder.U16.Insts.Fictionet_pzIntoWire2.to_wire b = ok b := by
  unfold fictionet_pz.byteorder.U16.Insts.Fictionet_pzIntoWire2.to_wire
  rfl
@[pz_wire] theorem u32_to_wire (b : fictionet_pz.byteorder.U32) :
    fictionet_pz.byteorder.U32.Insts.Fictionet_pzIntoWire4.to_wire b = ok b := by
  unfold fictionet_pz.byteorder.U32.Insts.Fictionet_pzIntoWire4.to_wire
  rfl
@[pz_wire] theorem u64_to_wire (b : fictionet_pz.byteorder.U64) :
    fictionet_pz.byteorder.U64.Insts.Fictionet_pzIntoWire8.to_wire b = ok b := by
  unfold fictionet_pz.byteorder.U64.Insts.Fictionet_pzIntoWire8.to_wire
  rfl

/-- What `U16::get` reads: the two octets, most significant first. -/
theorem u16_get (b : fictionet_pz.byteorder.U16) :
    fictionet_pz.byteorder.U16.get b = ok (core.num.U16.from_be_bytes b) := by
  unfold fictionet_pz.byteorder.U16.get
  rfl
theorem u32_get (b : fictionet_pz.byteorder.U32) :
    fictionet_pz.byteorder.U32.get b = ok (core.num.U32.from_be_bytes b) := by
  unfold fictionet_pz.byteorder.U32.get
  rfl
theorem u64_get (b : fictionet_pz.byteorder.U64) :
    fictionet_pz.byteorder.U64.get b = ok (core.num.U64.from_be_bytes b) := by
  unfold fictionet_pz.byteorder.U64.get
  rfl
theorem u16_new (n : Std.U16) :
    fictionet_pz.byteorder.U16.new n = ok (core.num.U16.to_be_bytes n) := by
  simp [fictionet_pz.byteorder.U16.new, lift]
theorem u32_new (n : Std.U32) :
    fictionet_pz.byteorder.U32.new n = ok (core.num.U32.to_be_bytes n) := by
  simp [fictionet_pz.byteorder.U32.new, lift]
theorem u64_new (n : Std.U64) :
    fictionet_pz.byteorder.U64.new n = ok (core.num.U64.to_be_bytes n) := by
  simp [fictionet_pz.byteorder.U64.new, lift]

/-! ## The read side: one length check -/

/-- The first `N` octets of a slice of at least `N`, as an array. -/
def headOf (N : Usize) (s : Slice U8) (h : ¬ s.length < N.val) : Std.Array U8 N :=
  Std.Array.make N (s.val.take N.val) (by simp [Slice.length] at h; simp; omega)

/-- `split::<N>`, the only length check on the read side. -/
theorem split_eq (N : Usize) (s : Slice U8) :
    fictionet_pz.split N s =
      ok (if h : s.length < N.val then none else some (headOf N s h, s.drop N)) := by
  by_cases h : s.length < N.val
  · have hlt : Slice.len s < N := by simpa [Slice.len, UScalar.lt_equiv] using h
    simp only [h, ↓reduceDIte]
    exact PzEffect.split_of_run (.short hlt)
  · have hge : ¬ Slice.len s < N := by simpa [Slice.len, UScalar.lt_equiv] using h
    have hle : N.val ≤ s.length := by omega
    have hsplit : core.slice.Slice.split_at s N =
        ok (Slice.from (s.val.take N.val) (by scalar_tac), s.drop N) := by
      simp [core.slice.Slice.split_at, hle, List.splitAt_eq, Slice.drop]
    have hl : (s.val.take N.val).length = N.val := by
      simp [Slice.length] at hle ⊢; omega
    have hn : Slice.len (Slice.from (s.val.take N.val) (by scalar_tac)) = N := by
      apply UScalar.eq_of_val_eq; simp [Slice.len, hl]
    have htry : core.array.TryFromSharedArraySlice.try_from N
        (Slice.from (s.val.take N.val) (by scalar_tac)) = ok (.Ok (headOf N s h)) := by
      simp [core.array.TryFromSharedArraySlice.try_from, hn, headOf, Std.Array.make]
    simp only [h, ↓reduceDIte]
    exact PzEffect.split_of_run (.ok hge hsplit htry)

/-- What `read_from_prefix` gives on any slice: `Err` when it is short,
else the struct its first `N` octets give and the rest. -/
def readOf {T : Type} (N : Usize) (f : Std.Array U8 N → T) (s : Slice U8) :
    core.result.Result (T × Slice U8) fictionet_pz.SizeError :=
  if h : s.length < N.val then .Err () else .Ok (f (headOf N s h), s.drop N)

/-- What `ref_from_prefix` gives on any slice. -/
def refOf {T : Type} (N : Usize) (f : Std.Array U8 N → T) (s : Slice U8) :
    core.result.Result (fictionet_pz.Ref (Slice U8) T × Slice U8) fictionet_pz.SizeError :=
  if h : s.length < N.val then .Err ()
  else .Ok ({ value := f (headOf N s h),
              bytes := Slice.from (s.val.take N.val) (by have := s.property; simp) }, s.drop N)

/-- What a checked struct's `parse` gives on any slice: `short` when it is
short; else the struct its first `N` octets give, if it passes `check`,
and the rest. -/
def parseOf {T E : Type} (N : Usize) (f : Std.Array U8 N → T) (check : T → core.result.Result Unit E)
    (short : E) (s : Slice U8) : core.result.Result (T × Slice U8) E :=
  if h : s.length < N.val then .Err short
  else match check (f (headOf N s h)) with
    | .Ok () => .Ok (f (headOf N s h), s.drop N)
    | .Err e => .Err e

/-- The first octets of a slice of at least `N`, as a list. -/
theorem take_get (l : List U8) (n i : Nat) (h : i < n) : (l.take n)[i]! = l[i]! := by
  simp [List.getElem!_eq_getElem?_getD, List.getElem?_take, h]

theorem headOf_val (N : Usize) (s : Slice U8) (h : ¬ s.length < N.val) :
    (headOf N s h).val = s.val.take N.val := by
  simp [headOf, Std.Array.make]

/-! ## Variable-size parts: one counted split -/

/-- `take(s, n)`: `None` when fewer than `n` octets are left; else the
first `n` and the rest. -/
theorem take_spec (s : Slice U8) (n : Usize) :
    fictionet_pz.take s n ⦃ o => if s.length < n.val then o = none
      else ∃ h r, o = some (h, r) ∧ h.val = s.val.take n.val ∧ r.val = s.val.drop n.val ⦄ := by
  unfold fictionet_pz.take
  by_cases h : s.length < n.val
  · have : Slice.len s < n := by simpa [Slice.len, UScalar.lt_equiv] using h
    simp [this, h]
  · have : ¬ Slice.len s < n := by simpa [Slice.len, UScalar.lt_equiv] using h
    have hle : n.val ≤ s.length := by omega
    simp only [this, h, ↓reduceIte, core.slice.Slice.split_at, hle, bind_ok]
    simp [List.splitAt_eq]

/-! ## The write side: one prefix copy -/

/-- The prefix overwrite `write_to_prefix` ends in. -/
theorem setSlice_prefix (l d : List U8) (N : Nat) (hl : l.length = N) (h : N ≤ d.length) :
    d.setSlice! 0 l = l ++ d.drop N := by
  have hm : min l.length (d.length - 0) = N := by omega
  simp only [List.setSlice!, hm, List.take_zero, List.nil_append, Nat.zero_add]
  rw [List.take_of_length_le (by omega)]

/-! ## The tactics each struct's block calls once -/

/-- `pz_read` against `ofBytes`: every array read is at a literal index in
range, and every field's `from_wire` is in `pz_wire`. -/
macro "pz_read" : tactic => `(tactic| (
  simp (disch := simp) only [Pz.arr_index, bind_ok, pz_wire]
  rfl))

/-- Two lists of octets, compared octet by octet at each literal index. -/
macro "pz_bytes" : tactic => `(tactic| (
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp at h1
    interval_cases i <;> simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem h2]))

/-- `pz_write` against `toBytes`. -/
macro "pz_write " tv:ident b:ident : tactic => `(tactic| (
  simp (disch := simp) only [Pz.arr_index, bind_ok, pz_wire, ok.injEq]
  apply Std.Array.ext
  rw [Std.Array.make_val, $tv:ident]
  unfold $b:ident
  pz_bytes))

/-- `read_from_prefix` against `readOf`: the length check is `split_eq`. -/
macro "pz_prefix " h:ident s:ident n:num : tactic => `(tactic| (
  by_cases hs : Slice.length $s < $n <;> simp [Pz.split_eq, Pz.readOf, hs, $h:ident]))

/-- `Ref::from_parts` keeps the value and the octets it was read from. -/
theorem ref_from_parts {T : Type _} (value : T) (bytes : Slice U8) :
    fictionet_pz.RefSharedASliceU8T.from_parts value bytes = ok { value, bytes } := by rfl

/-- `ref_from_prefix` against `refOf`: it is `read_from_prefix`, then the
checked prefix kept beside the copy. -/
macro "pz_ref " h:ident s:ident n:num : tactic => `(tactic| (
  rw [$h:ident]
  by_cases hs : Slice.length $s < $n
  · simp [Pz.readOf, Pz.refOf, hs]
  · have hs' : $n ≤ ($s).val.length := by simp [Slice.length] at hs; omega
    simp [Pz.readOf, Pz.refOf, hs, hs', Pz.ref_from_parts,
      core.slice.index.Slice.index, core.slice.index.SliceIndexRangeToUsizeSlice.index, List.slice]))

/-- A checked struct's `parse` against `parseOf`. -/
macro "pz_parse " r:ident c:ident s:ident n:num : tactic => `(tactic| (
  by_cases hs : Slice.length $s < $n
  · simp [Pz.split_eq, Pz.parseOf, hs]
  · simp [Pz.split_eq, Pz.parseOf, hs, $r:ident, $c:ident]
    split <;> simp_all))

/-- `validate` against the struct's `check`: the same comparisons in the
same order. -/
macro "pz_check" : tactic => `(tactic| (
  try simp only [Pz.u16_get, Pz.u32_get, Pz.u64_get, bind_ok]
  first | rfl | (split_ifs <;> rfl)))

set_option hygiene false in
/-- `write_to_prefix` against `bytes`: short slices are left alone; otherwise
the first `N` octets become the struct's octets. -/
macro "pz_put " h:ident tv:ident v:ident d:ident n:num : tactic => `(tactic| (
  simp only [$h:ident $v, bind_ok]
  by_cases hd : Slice.length $d < $n
  · have hl : Slice.len $d < $n#usize := by simpa [Slice.len, UScalar.lt_equiv] using hd
    simp [hl, hd]
  · have hl : ¬ Slice.len $d < $n#usize := by simpa [Slice.len, UScalar.lt_equiv] using hd
    simp only [hl, hd, ↓reduceIte]
    step*
    rw [s_post2, s2_post, s1_post]
    simp only [Std.Array.to_slice, Slice.from_val, true_and, $tv:ident]
    apply Pz.setSlice_prefix _ _ $n
    · simp
    · simp [Slice.length] at hd; omega))

end Pz
