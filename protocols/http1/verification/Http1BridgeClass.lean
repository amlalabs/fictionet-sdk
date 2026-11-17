import FictionetProtoHttp1
import Http1ChunkLine
import CodecMeaning
import CodecMeaning.Pull
import Proofs

/-! # Bridge: `class.rs`

One theorem per translated function of `protocols/http1/src/http1/class.rs`:
the function returns `ok` on every input, and its result is the spec's byte
class, or the list operation it stands for, on the octets of the slice.

Conventions every bridge file uses:
* `specByte`, `specBytes` (from `Http1ChunkLine`) take translated octets to
  spec octets; `sb s` is the spec octets of a slice.
* a position past the end of a slice reads as 256 (`atVal`), as `class::at`
  gives it. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_http1 fictionet_codec
open CodecMeaning CodecInputProofs
open Http1ChunkLine (specByte specBytes by_octet octet_specByte if_t if_f)

namespace Http1Bridge

/-- The spec octets of a slice. -/
abbrev sb (s : Slice U8) : Http1Spec.Bytes := specBytes s.val

theorem specByte_octet (x : Http1Spec.Byte) : specByte (Http1Spec.Shared.octet x) = x := by
  unfold specByte
  rw [Http1Spec.Shared.octet_value]
  exact UInt8.ofNat_toNat

/-- What `class::at` reads at a position: the octet, or 256 past the end. -/
def atVal (l : List U8) (i : Nat) : Nat :=
  match l[i]? with
  | some b => b.val
  | none => 256

theorem atVal_lt (l : List U8) (i : Nat) (h : i < l.length) :
    atVal l i = (l[i]'h).val := by
  simp [atVal, List.getElem?_eq_getElem h]

theorem atVal_ge (l : List U8) (i : Nat) (h : l.length ≤ i) : atVal l i = 256 := by
  simp [atVal, List.getElem?_eq_none h]

theorem atVal_le (l : List U8) (i : Nat) : atVal l i ≤ 256 := by
  unfold atVal
  split
  · rename_i b _
    have := Wire.val_lt b
    omega
  · omega

theorem atVal_lt_iff (l : List U8) (i : Nat) : atVal l i < 256 ↔ i < l.length := by
  constructor
  · intro h
    by_contra hc
    rw [atVal_ge l i (by omega)] at h
    omega
  · intro h
    rw [atVal_lt l i h]
    have := Wire.val_lt (l[i]'h)
    omega

/-- `class::at`: the octet at a position, or 256. -/
theorem at_spec (bytes : Slice U8) (i : Usize) :
    ∃ r, http1.class.at bytes i = ok r ∧ r.val = atVal bytes.val i.val := by
  unfold http1.class.at
  rw [get_usize]
  simp only [bind_ok]
  cases h : bytes.val[i.val]? with
  | none => exact ⟨256#u16, rfl, by simp [atVal, h]⟩
  | some b =>
    refine ⟨UScalar.cast .U16 b, rfl, ?_⟩
    have hb := Wire.val_lt b
    simp only [atVal, h]
    rw [UScalar.cast_val_eq]
    simp only [UScalarTy.numBits]
    omega

/-! ## Byte classes -/

theorem is_digit_spec (b : U8) :
    http1.class.is_digit b = ok (Http1Spec.isDigit (specByte b)) := by
  unfold http1.class.is_digit
  simp only [lift, bind_ok]
  congr 1
  exact by_octet (fun b => decide (core.num.U8.wrapping_sub b 48#u8 < 10#u8))
    Http1Spec.isDigit (by decide +kernel) b

theorem is_alpha_spec (b : U8) :
    http1.class.is_alpha b = ok (Http1Spec.isAlpha (specByte b)) := by
  unfold http1.class.is_alpha
  simp only [lift, bind_ok]
  congr 1
  exact by_octet (fun b => decide (core.num.U8.wrapping_sub (b ||| 32#u8) 97#u8 < 26#u8))
    Http1Spec.isAlpha (by decide +kernel) b

theorem is_hex_spec (b : U8) :
    http1.class.is_hex b = ok (Http1Spec.isHexdig (specByte b)) := by
  unfold http1.class.is_hex
  rw [is_digit_spec]
  simp only [lift, bind_ok]
  congr 1
  rw [← octet_specByte b]
  generalize specByte b = x
  simp only [specByte_octet]
  revert x
  decide +kernel

theorem is_ws_spec (b : U8) :
    http1.class.is_ws b = ok (Http1Spec.isWsp (specByte b)) := by
  unfold http1.class.is_ws
  congr 1
  exact by_octet (fun b => (b = 32#u8) || (b = 9#u8)) Http1Spec.isWsp (by decide) b

/-- `class::lower`: ASCII lower case. -/
theorem lower_spec (b : U8) :
    ∃ r, http1.class.lower b = ok r ∧ specByte r = Http1Spec.lowerByte (specByte b) := by
  unfold http1.class.lower
  simp only [lift, bind_ok]
  split
  · refine ⟨_, rfl, ?_⟩
    rename_i h
    rw [← octet_specByte b] at h ⊢
    generalize specByte b = x at h ⊢
    simp only [specByte_octet]
    revert x
    decide +kernel
  · refine ⟨_, rfl, ?_⟩
    rename_i h
    rw [← octet_specByte b] at h ⊢
    generalize specByte b = x at h ⊢
    simp only [specByte_octet]
    revert x
    decide +kernel

/-- HTAB, SP, VCHAR or obs-text. -/
def fieldByte (x : Http1Spec.Byte) : Bool := Http1Spec.isFieldVchar x || Http1Spec.isWsp x

theorem is_field_byte_spec (b : U8) :
    http1.class.is_field_byte b = ok (fieldByte (specByte b)) := by
  unfold http1.class.is_field_byte
  congr 1
  exact by_octet (fun b => (b = 9#u8) || ((b >= 32#u8) && (b != 127#u8))) fieldByte
    (by decide +kernel) b

/-- unreserved / sub-delims. -/
def nameByte (x : Http1Spec.Byte) : Bool := Http1Spec.isUnreserved x || Http1Spec.isSubDelim x

theorem is_name_byte_spec (b : U8) :
    http1.class.is_name_byte b = ok (nameByte (specByte b)) := by
  unfold http1.class.is_name_byte
  rw [is_alpha_spec, is_digit_spec]
  simp only [lift, bind_ok]
  congr 1
  rw [← octet_specByte b]
  generalize specByte b = x
  simp only [specByte_octet]
  revert x
  decide +kernel

/-- The single octets of a path: unreserved / sub-delims / ":" / "@" / "/". -/
def pathByte (x : Http1Spec.Byte) : Bool :=
  Http1Spec.isUnreserved x || Http1Spec.isSubDelim x || x == Http1Spec.bColon ||
    x == Http1Spec.bAt || x == Http1Spec.bSlash

theorem is_path_byte_spec (b : U8) :
    http1.class.is_path_byte b = ok (pathByte (specByte b)) := by
  unfold http1.class.is_path_byte
  rw [is_alpha_spec]
  simp only [lift, bind_ok]
  congr 1
  rw [← octet_specByte b]
  generalize specByte b = x
  simp only [specByte_octet]
  revert x
  decide +kernel

/-- The single octets of a query: those of a path, and "?". -/
def queryByte (x : Http1Spec.Byte) : Bool := pathByte x || x == Http1Spec.bQuestion

theorem FieldByte_has (b : U8) :
    http1.class.FieldByte.Insts.Fictionet_codecAsciiClass.has b = ok (fieldByte (specByte b)) :=
  is_field_byte_spec b

theorem PathByte_has (b : U8) :
    http1.class.PathByte.Insts.Fictionet_codecAsciiClass.has b = ok (pathByte (specByte b)) :=
  is_path_byte_spec b

theorem QueryByte_has (b : U8) :
    http1.class.QueryByte.Insts.Fictionet_codecAsciiClass.has b = ok (queryByte (specByte b)) := by
  unfold http1.class.QueryByte.Insts.Fictionet_codecAsciiClass.has
  rw [is_path_byte_spec]
  simp only [bind_ok]
  congr 1
  unfold queryByte
  congr 1
  exact by_octet (fun b => decide (b = 63#u8)) (fun x => x == Http1Spec.bQuestion) (by decide) b

theorem NotCrLf_has (b : U8) :
    http1.class.NotCrLf.Insts.Fictionet_codecAsciiClass.has b =
      ok (specByte b != Http1Spec.bCR && specByte b != Http1Spec.bLF) := by
  unfold http1.class.NotCrLf.Insts.Fictionet_codecAsciiClass.has
  congr 1
  exact by_octet (fun b => (b != 13#u8) && (b != 10#u8))
    (fun x => x != Http1Spec.bCR && x != Http1Spec.bLF) (by decide) b

theorem NotLf_has (b : U8) :
    http1.class.NotLf.Insts.Fictionet_codecAsciiClass.has b = ok (specByte b != Http1Spec.bLF) := by
  unfold http1.class.NotLf.Insts.Fictionet_codecAsciiClass.has
  congr 1
  exact by_octet (fun b => b != 10#u8) (fun x => x != Http1Spec.bLF) (by decide) b

theorem NotSp_has (b : U8) :
    http1.class.NotSp.Insts.Fictionet_codecAsciiClass.has b = ok (specByte b != Http1Spec.bSP) := by
  unfold http1.class.NotSp.Insts.Fictionet_codecAsciiClass.has
  congr 1
  exact by_octet (fun b => b != 32#u8) (fun x => x != Http1Spec.bSP) (by decide) b

/-- HTAB, VCHAR or obs-text: the octets inside a word of a start-line. -/
def wordByte (x : Http1Spec.Byte) : Bool := fieldByte x && x != Http1Spec.bSP

theorem WordByte_has (b : U8) :
    http1.class.WordByte.Insts.Fictionet_codecAsciiClass.has b = ok (wordByte (specByte b)) := by
  unfold http1.class.WordByte.Insts.Fictionet_codecAsciiClass.has
  rw [is_field_byte_spec]
  simp only [bind_ok]
  congr 1
  unfold wordByte
  congr 1
  exact by_octet (fun b => b != 32#u8) (fun x => x != Http1Spec.bSP) (by decide) b

/-! ## Slices -/

/-- Whether an octet is SP or HTAB. -/
def wsByte (b : U8) : Bool := Http1Spec.isWsp (specByte b)

/-- Whether an octet is at a position and is SP or HTAB. -/
def wsAt (l : List U8) (i : Nat) : Bool :=
  match l[i]? with
  | some b => wsByte b
  | none => false

theorem wsAt_lt (l : List U8) (i : Nat) (h : i < l.length) : wsAt l i = wsByte (l[i]'h) := by
  simp [wsAt, List.getElem?_eq_getElem h]

theorem wsAt_ge (l : List U8) (i : Nat) (h : l.length ≤ i) : wsAt l i = false := by
  simp [wsAt, List.getElem?_eq_none h]

/-- `class::ws_at`: whether an octet is at the position and is SP or HTAB. -/
theorem ws_at_spec (bytes : Slice U8) (i : Usize) :
    http1.class.ws_at bytes i = ok (wsAt bytes.val i.val) := by
  unfold http1.class.ws_at wsAt
  rw [get_usize]
  simp only [bind_ok]
  cases bytes.val[i.val]? with
  | none => rfl
  | some b => exact is_ws_spec b

/-- `class::tail`: the octets from a position on; none past the end. -/
theorem tail_spec (bytes : Slice U8) (frm : Usize) :
    ∃ out, http1.class.tail bytes frm = ok out ∧ out.val = bytes.val.drop frm.val := by
  unfold http1.class.tail
  simp only [core.slice.Slice.get, core.slice.index.SliceIndexRangeFromUsizeSlice.get]
  by_cases h : frm ≤ bytes.length
  · simp only [h, ↓reduceIte, bind_ok]
    exact ⟨bytes.drop frm, rfl, Slice.getElem!_val_drop bytes frm⟩
  · simp only [h, ↓reduceIte, bind_ok]
    refine ⟨Array.to_slice (Std.Array.empty U8), rfl, ?_⟩
    have hu : bytes.val.length < frm.val := by
      change ¬frm.val ≤ bytes.val.length at h
      omega
    have hd : bytes.val.drop frm.val = [] := List.drop_eq_nil_of_le (by omega)
    rw [hd]
    rfl

/-- The octets of a range of a list; none when it is not a range of it. -/
def range (l : List U8) (frm stop : Nat) : List U8 :=
  if frm ≤ stop ∧ stop ≤ l.length then (l.take stop).drop frm else []

/-- `class::part`: the octets of a range; none when it is not a range. -/
theorem part_spec (bytes : Slice U8) (frm stop : Usize) :
    ∃ out, http1.class.part bytes frm stop = ok out ∧
      out.val = range bytes.val frm.val stop.val := by
  unfold http1.class.part
  simp only [core.slice.Slice.get, core.slice.index.SliceIndexRangeUsizeSlice.get]
  by_cases h : frm.val ≤ stop.val ∧ stop.val ≤ bytes.val.length
  · have h' : frm ≤ stop ∧ stop ≤ bytes.length := h
    simp only [h', and_self, ↓reduceIte, bind_ok]
    refine ⟨_, rfl, ?_⟩
    simp only [range, h, and_self, ↓reduceIte, Slice.from_val, List.slice]
    rw [List.drop_take]
  · have h' : ¬ (frm ≤ stop ∧ stop ≤ bytes.length) := h
    simp only [h', ↓reduceIte, bind_ok]
    refine ⟨Array.to_slice (Std.Array.empty U8), rfl, ?_⟩
    simp only [range, h, ↓reduceIte]
    rfl

/-! ## Arithmetic on positions -/

theorem wadd_val (a b : Usize) (h : a.val + b.val ≤ Usize.max) :
    (core.num.Usize.wrapping_add a b).val = a.val + b.val := by
  rw [core.num.Usize.wrapping_add_val_eq, UScalar.size_UScalarTyUsize]
  apply Nat.mod_eq_of_lt
  scalar_tac

theorem usize_size : Usize.size = Usize.max + 1 := by scalar_tac

theorem wsub_val (a b : Usize) (h : b.val ≤ a.val) :
    (core.num.Usize.wrapping_sub a b).val = a.val - b.val := by
  rw [core.num.Usize.wrapping_sub_val_eq, UScalar.size_UScalarTyUsize]
  have ha : a.val ≤ Usize.max := by scalar_tac
  rw [usize_size]
  have : a.val + (Usize.max + 1 - b.val) = (a.val - b.val) + (Usize.max + 1) := by omega
  rw [this, Nat.add_mod_right]
  exact Nat.mod_eq_of_lt (by omega)

/-- `class::at` on a position inside the slice. -/
theorem at_lt (bytes : Slice U8) (i : Usize) (h : i.val < bytes.val.length) :
    http1.class.at bytes i = ok (UScalar.cast .U16 (bytes.val[i.val]'h)) := by
  unfold http1.class.at
  rw [get_usize]
  simp [List.getElem?_eq_getElem h]

/-- `class::at` on a position past the end. -/
theorem at_ge (bytes : Slice U8) (i : Usize) (h : bytes.val.length ≤ i.val) :
    http1.class.at bytes i = ok 256#u16 := by
  unfold http1.class.at
  rw [get_usize]
  simp [List.getElem?_eq_none h]

theorem cast16_val (b : U8) : (UScalar.cast .U16 b : U16).val = b.val := by
  have hb := Wire.val_lt b
  rw [UScalar.cast_val_eq]
  simp only [UScalarTy.numBits]
  omega

theorem cast8_cast16 (b : U8) : (UScalar.cast .U8 (UScalar.cast .U16 b : U16) : U8) = b := by
  apply UScalar.eq_of_val_eq
  have hb := Wire.val_lt b
  rw [UScalar.cast_val_eq, cast16_val]
  simp only [UScalarTy.numBits]
  omega

theorem cast16_inj {a b : U8} (h : (UScalar.cast .U16 a : U16) = UScalar.cast .U16 b) : a = b := by
  apply UScalar.eq_of_val_eq
  rw [← cast16_val a, ← cast16_val b, h]

/-- What `class::at` gives, as a number of sixteen bits. -/
def at16 (l : List U8) (i : Nat) : U16 :=
  match l[i]? with
  | some b => UScalar.cast .U16 b
  | none => 256#u16

/-- `class::at` as an equation. -/
theorem at_eq (bytes : Slice U8) (i : Usize) :
    http1.class.at bytes i = ok (at16 bytes.val i.val) := by
  unfold http1.class.at at16
  rw [get_usize]
  simp only [bind_ok]
  cases bytes.val[i.val]? <;> rfl

theorem at16_lt (l : List U8) (i : Nat) (h : i < l.length) :
    at16 l i = UScalar.cast .U16 (l[i]'h) := by
  simp [at16, List.getElem?_eq_getElem h]

theorem at16_ge (l : List U8) (i : Nat) (h : l.length ≤ i) : at16 l i = 256#u16 := by
  simp [at16, List.getElem?_eq_none h]

theorem at16_drop (l : List U8) (i k : Nat) : at16 l (i + k) = at16 (l.drop i) k := by
  simp [at16, List.getElem?_drop]

theorem at16_cons_zero (x : U8) (t : List U8) : at16 (x :: t) 0 = UScalar.cast .U16 x := rfl

theorem at16_cons_succ (x : U8) (t : List U8) (k : Nat) : at16 (x :: t) (k + 1) = at16 t k := by
  simp [at16]

theorem at16_nil (k : Nat) : at16 [] k = 256#u16 := by simp [at16]

theorem cast16_le (b : U8) : ¬ ((UScalar.cast .U16 b : U16) > 255#u16) := by
  intro h
  have hv : (255#u16 : U16).val < (UScalar.cast .U16 b : U16).val := h
  have hb := Wire.val_lt b
  rw [cast16_val] at hv
  simp at hv
  omega

theorem cast16_lt (b : U8) : (UScalar.cast .U16 b : U16) < 256#u16 := by
  change (UScalar.cast .U16 b : U16).val < (256#u16 : U16).val
  have hb := Wire.val_lt b
  rw [cast16_val]
  simp
  omega

theorem cast16_eq_iff (a b : U8) :
    ((UScalar.cast .U16 a : U16) = UScalar.cast .U16 b) ↔ a = b :=
  ⟨cast16_inj, fun h => by rw [h]⟩

theorem cast16_ne_256 (b : U8) : (UScalar.cast .U16 b : U16) ≠ 256#u16 := by
  intro h
  have := cast16_lt b
  rw [h] at this
  exact absurd this (by decide)

/-! ## Writes -/

theorem set_opt_some {α : Type} (l : List α) (i : Nat) (x : α) :
    l.set_opt i (some x) = l.set i x := by
  induction l generalizing i with
  | nil => simp
  | cons hd tl ih =>
    cases i with
    | zero => simp
    | succ j =>
      rw [List.set_opt_cons_nzero' _ _ _ _ (by omega)]
      simp [ih]

theorem set_opt_none {α : Type} (l : List α) (i : Nat) : l.set_opt i none = l := by
  induction l generalizing i with
  | nil => simp
  | cons hd tl ih =>
    cases i with
    | zero => simp
    | succ j =>
      rw [List.set_opt_cons_nzero' _ _ _ _ (by omega)]
      simp [ih]

/-- `class::put`: the octet written at a position inside the slice; nothing
written past the end. -/
theorem put_spec (bytes : Slice U8) (i : Usize) (b : U8) :
    ∃ out, http1.class.put bytes i b = ok out ∧ out.val = bytes.val.set i.val b := by
  unfold http1.class.put
  simp only [core.slice.Slice.get_mut, core.slice.index.Usize.get_mut, bind_ok]
  by_cases h : i.val < bytes.val.length
  · have hs : bytes[i]? = some (bytes.val[i.val]'h) := by
      simp [Slice.getElem?_Usize_eq, List.getElem?_eq_getElem h]
    simp only [hs]
    refine ⟨_, rfl, ?_⟩
    simp only [Slice.set_opt, Slice.from_val]
    exact set_opt_some _ _ _
  · have hs : bytes[i]? = none := by
      simp [Slice.getElem?_Usize_eq, List.getElem?_eq_none (Nat.le_of_not_lt h)]
    simp only [hs]
    refine ⟨_, rfl, ?_⟩
    simp only [Slice.set_opt, Slice.from_val]
    rw [set_opt_none, List.set_eq_of_length_le (Nat.le_of_not_lt h)]

/-- `class::word`: the number at a position, or zero past the end. -/
theorem word_spec (words : Slice U32) (i : Usize) :
    http1.class.word words i = ok (words.val[i.val]?.getD 0#u32) := by
  unfold http1.class.word
  simp only [core.slice.Slice.get, core.slice.index.Usize.get, Slice.getElem?_Usize_eq, bind_ok]
  cases words.val[i.val]? <;> rfl

/-- `class::set_word`: the number written at a position inside the slice. -/
theorem set_word_spec (words : Slice U32) (i : Usize) (w : U32) :
    ∃ out, http1.class.set_word words i w = ok out ∧ out.val = words.val.set i.val w := by
  unfold http1.class.set_word
  simp only [core.slice.Slice.get_mut, core.slice.index.Usize.get_mut, bind_ok]
  by_cases h : i.val < words.val.length
  · have hs : words[i]? = some (words.val[i.val]'h) := by
      simp [Slice.getElem?_Usize_eq, List.getElem?_eq_getElem h]
    simp only [hs]
    refine ⟨_, rfl, ?_⟩
    simp only [Slice.set_opt, Slice.from_val]
    exact set_opt_some _ _ _
  · have hs : words[i]? = none := by
      simp [Slice.getElem?_Usize_eq, List.getElem?_eq_none (Nat.le_of_not_lt h)]
    simp only [hs]
    refine ⟨_, rfl, ?_⟩
    simp only [Slice.set_opt, Slice.from_val]
    rw [set_opt_none, List.set_eq_of_length_le (Nat.le_of_not_lt h)]

/-- A list with a range overwritten, when the new octets fit there. -/
def overwrite (room : List U8) (at_ : Nat) (bytes : List U8) : List U8 :=
  if at_ + bytes.length ≤ room.length then
    room.take at_ ++ bytes ++ room.drop (at_ + bytes.length)
  else room

/-- `class::keep`: the octets copied in at a position when they fit; nothing
written otherwise. -/
theorem keep_spec (room : Slice U8) (dst : Usize) (bytes : Slice U8) :
    ∃ out, http1.class.keep room dst bytes = ok out ∧
      out.val = overwrite room.val dst.val bytes.val := by
  unfold http1.class.keep
  by_cases h1 : Slice.len bytes = 1#usize
  · simp only [h1, ↓reduceIte]
    have hl : bytes.val.length = 1 := by
      have := congrArg UScalar.val h1
      simpa [Slice.len] using this
    obtain ⟨x, hx⟩ : ∃ x, bytes.val = [x] := by
      match hb : bytes.val, hl with
      | [x], _ => exact ⟨x, rfl⟩
    rw [at_lt bytes 0#usize (by simp [hl])]
    simp only [lift, bind_ok, cast8_cast16]
    obtain ⟨out, ho, hv⟩ := put_spec room dst (bytes.val[(0#usize : Usize).val]'(by simp [hl]))
    refine ⟨out, ho, ?_⟩
    rw [hv]
    have hget : bytes.val[(0#usize : Usize).val]'(by simp [hl]) = x := by simp [hx]
    rw [hget]
    unfold overwrite
    rw [hx]
    by_cases hd : dst.val + 1 ≤ room.val.length
    · rw [if_t (by simpa using hd), List.set_eq_take_append_cons_drop]
      simp [show dst.val < room.val.length by omega]
    · rw [if_f (by simpa using hd)]
      exact List.set_eq_of_length_le (by omega)
  · simp only [h1, ↓reduceIte, lift, bind_ok, core.slice.Slice.get_mut,
      core.slice.index.SliceIndexRangeUsizeSlice.get_mut]
    have hlen : (Slice.len bytes).val = bytes.val.length := by simp [Slice.len]
    have hmax : bytes.val.length ≤ Usize.max := by scalar_tac
    have hdmax : dst.val ≤ Usize.max := by scalar_tac
    have hi2v : (core.num.Usize.wrapping_add dst (Slice.len bytes)).val =
        (dst.val + bytes.val.length) % (Usize.max + 1) := by
      rw [core.num.Usize.wrapping_add_val_eq, UScalar.size_UScalarTyUsize, usize_size, hlen]
    generalize core.num.Usize.wrapping_add dst (Slice.len bytes) = i2 at hi2v ⊢
    by_cases hfit : dst.val + bytes.val.length ≤ room.val.length
    · have hrmax : room.val.length ≤ Usize.max := by scalar_tac
      have hw : i2.val = dst.val + bytes.val.length := by
        rw [hi2v]
        exact Nat.mod_eq_of_lt (by omega)
      have hc : dst ≤ i2 ∧ i2 ≤ room.length := by
        constructor
        · change dst.val ≤ i2.val
          omega
        · change i2.val ≤ room.val.length
          omega
      rw [if_t hc]
      simp only [bind_ok]
      have hsl : (room.val.slice dst.val i2.val).length = bytes.val.length := by
        simp only [List.slice, List.length_take, List.length_drop]
        omega
      have hcopy : ∀ (s : Slice U8), s.val.length = bytes.val.length →
          core.slice.Slice.copy_from_slice core.marker.CopyU8 s bytes = ok bytes := by
        intro s hs
        have : s.len = bytes.len := by
          apply UScalar.eq_of_val_eq
          simpa [Slice.len] using hs
        simp [core.slice.Slice.copy_from_slice, this]
      change ∃ out, (do
          let space1 ← core.slice.Slice.copy_from_slice core.marker.CopyU8
            (Slice.from (room.val.slice dst.val i2.val) _) bytes
          ok (if h : space1.length = i2.val - dst.val then
            Slice.from (room.val.setSlice! dst.val space1.val) (by simp) else room)) = ok out ∧ _
      rw [hcopy _ (by simpa using hsl)]
      simp only [bind_ok]
      have hl2 : bytes.length = i2.val - dst.val := by
        change bytes.val.length = _
        omega
      rw [dite_eq_left_of_eq_true (eq_true hl2)]
      refine ⟨_, rfl, ?_⟩
      simp only [Slice.from_val, overwrite, List.setSlice!]
      rw [if_t hfit]
      have hmin : min bytes.val.length (room.val.length - dst.val) = bytes.val.length := by omega
      rw [hmin, List.take_length]
    · have hc : ¬ (dst ≤ i2 ∧ i2 ≤ room.length) := by
        intro ⟨ha, hb⟩
        have ha' : dst.val ≤ i2.val := ha
        have hb' : i2.val ≤ room.val.length := hb
        rw [hi2v] at ha' hb'
        by_cases hov : dst.val + bytes.val.length ≤ Usize.max
        · rw [Nat.mod_eq_of_lt (by omega)] at hb'
          omega
        · have : (dst.val + bytes.val.length) % (Usize.max + 1) =
              dst.val + bytes.val.length - (Usize.max + 1) := by
            rw [Nat.mod_eq_sub_mod (by omega)]
            exact Nat.mod_eq_of_lt (by omega)
          rw [this] at ha'
          omega
      rw [if_f hc]
      simp only [bind_ok]
      refine ⟨room, rfl, ?_⟩
      unfold overwrite
      rw [if_f hfit]

/-! ## Scans -/

/-- `class::scan`: the count of leading octets of `bytes[from..]` in a class. -/
theorem scan_spec {C : Type} (CI : ascii.Class C) (pc : U8 → Bool)
    (hC : ∀ b, CI.has b = ok (pc b)) (bytes : Slice U8) (frm : Usize) :
    ∃ n, http1.class.scan CI bytes frm = ok n ∧
      n.val = cnt pc (bytes.val.drop frm.val) := by
  unfold http1.class.scan
  obtain ⟨rest, hrest, hrv⟩ := tail_spec bytes frm
  simp only [hrest, bind_ok]
  rw [← hrv]
  have hlen : (Slice.len rest).val = rest.val.length := by simp [Slice.len]
  have hblock : http1.class.BLOCK = 64#usize := by
    unfold http1.class.BLOCK
    rfl
  by_cases hbig : Slice.len rest >= http1.class.BLOCK
  · simp only [hbig, ↓reduceIte]
    exact leading_spec CI pc hC rest
  · simp only [hbig, ↓reduceIte]
    have hlt : rest.val.length < 64 := by
      have : ¬ (http1.class.BLOCK.val ≤ (Slice.len rest).val) := hbig
      rw [hblock, hlen] at this
      simpa using this
    by_cases hone : Slice.len rest <= 1#usize
    · simp only [hone, ↓reduceIte]
      have hl1 : rest.val.length ≤ 1 := by
        have : (Slice.len rest).val ≤ (1#usize : Usize).val := hone
        rw [hlen] at this
        simpa using this
      match hr : rest.val, hl1 with
      | [], _ =>
        rw [at_ge rest 0#usize (by simp [hr])]
        simp only [bind_ok]
        exact ⟨0#usize, by simp, by simp [cnt_nil]⟩
      | [x], _ =>
        have hx : rest.val[(0#usize : Usize).val]'(by simp [hr]) = x := by simp [hr]
        rw [at_lt rest 0#usize (by simp [hr])]
        simp only [bind_ok, lift, cast8_cast16, hx, hC]
        have hnot : ¬ (UScalar.cast .U16 x : U16) > 255#u16 := by
          have := cast16_val x
          have hb := Wire.val_lt x
          intro hgt
          have : (255#u16 : U16).val < (UScalar.cast .U16 x : U16).val := hgt
          simp at this
          omega
        simp only [hnot, ↓reduceIte]
        rw [cnt_cons, cnt_nil]
        cases pc x
        · exact ⟨0#usize, by simp, by simp⟩
        · exact ⟨1#usize, by simp, by simp⟩
    · simp only [hone, ↓reduceIte, lift, bind_ok, Array.to_slice_mut]
      have hl2 : 2 ≤ rest.val.length := by
        have : ¬ ((Slice.len rest).val ≤ (1#usize : Usize).val) := hone
        rw [hlen] at this
        simp at this
        omega
      obtain ⟨s1, hs1, hs1v⟩ := keep_spec (Array.to_slice (Array.repeat 64#usize 0#u8)) 0#usize rest
      change ∃ n, (do
          let s1 ← http1.class.keep (Array.to_slice (Array.repeat 64#usize 0#u8)) 0#usize rest
          let count ← ascii.leading CI
            (Array.to_slice (Array.from_slice (Array.repeat 64#usize 0#u8) s1))
          if count < Slice.len rest then ok count else ok (Slice.len rest)) = ok n ∧ _
      rw [hs1]
      simp only [bind_ok]
      have hs1val : s1.val = rest.val ++ List.replicate (64 - rest.val.length) 0#u8 := by
        rw [hs1v]
        simp only [overwrite, Array.to_slice, Slice.from_val, Array.repeat_val,
          List.length_replicate]
        have h64 : (64#usize : Usize).val = 64 := rfl
        have h0 : (0#usize : Usize).val = 0 := rfl
        rw [h64, h0]
        simp only [Nat.zero_add, show rest.val.length ≤ 64 by omega, ↓reduceIte, List.take_zero,
          List.nil_append, List.drop_replicate]
      have hs1len : s1.val.length = (64#usize : Usize).val := by
        rw [hs1val]
        simp only [List.length_append, List.length_replicate]
        have h64 : (64#usize : Usize).val = 64 := rfl
        omega
      have hfs : (Array.to_slice (Array.from_slice (Array.repeat 64#usize 0#u8) s1)).val =
          s1.val := by
        simp only [Array.to_slice, Slice.from_val]
        exact Array.from_slice_val _ s1 hs1len
      obtain ⟨count, hcount, hcv⟩ := leading_spec CI pc hC
        (Array.to_slice (Array.from_slice (Array.repeat 64#usize 0#u8) s1))
      simp only [hcount, bind_ok]
      rw [hfs, hs1val] at hcv
      have happ : ∀ (a b : List U8), cnt pc (a ++ b) =
          if cnt pc a = a.length then a.length + cnt pc b else cnt pc a := by
        intro a b
        induction a with
        | nil => simp [cnt_nil]
        | cons x t ih =>
          rw [List.cons_append, cnt_cons, cnt_cons, ih]
          have := cnt_le pc t
          cases pc x with
          | false => simp
          | true =>
            simp only [↓reduceIte, List.length_cons]
            by_cases ht : cnt pc t = t.length
            · rw [if_t ht, if_t (by omega)]
              omega
            · rw [if_f ht, if_f (by omega)]
      rw [happ] at hcv
      have hle := cnt_le pc rest.val
      by_cases hall : cnt pc rest.val = rest.val.length
      · rw [if_t hall] at hcv
        have hnlt : ¬ count < Slice.len rest := by
          intro hc
          have : count.val < (Slice.len rest).val := hc
          rw [hlen] at this
          omega
        simp only [hnlt, ↓reduceIte]
        exact ⟨Slice.len rest, rfl, by rw [hlen, hall]⟩
      · rw [if_f hall] at hcv
        have hclt : count < Slice.len rest := by
          change count.val < (Slice.len rest).val
          rw [hlen]
          omega
        simp only [hclt, ↓reduceIte]
        exact ⟨count, rfl, hcv⟩

theorem spaces_loop_stop (bytes : Slice U8) (frm n : Usize) :
    http1.class.spaces_loop bytes frm n false = ok n := by
  rw [http1.class.spaces_loop]
  simp only [Bool.false_eq_true, ↓reduceIte]

theorem spaces_loop_spec (bytes : Slice U8) (frm : Usize) :
    ∀ (k : Nat) (n : Usize), frm.val + n.val ≤ bytes.val.length →
      bytes.val.length - (frm.val + n.val) = k →
      ∃ m, http1.class.spaces_loop bytes frm n true = ok m ∧
        m.val = n.val + cnt wsByte (bytes.val.drop (frm.val + n.val)) := by
  intro k
  induction k with
  | zero =>
    intro n hle hk
    have hmax : bytes.val.length ≤ Usize.max := by scalar_tac
    have hi : (core.num.Usize.wrapping_add frm n).val = frm.val + n.val := wadd_val _ _ (by omega)
    rw [http1.class.spaces_loop]
    simp only [↓reduceIte, lift, bind_ok, ws_at_spec]
    rw [hi, wsAt_ge _ _ (by omega)]
    simp only [Bool.false_eq_true, ↓reduceIte, spaces_loop_stop]
    refine ⟨n, rfl, ?_⟩
    rw [List.drop_eq_nil_of_le (by omega), cnt_nil]
    rfl
  | succ k ih =>
    intro n hle hk
    have hmax : bytes.val.length ≤ Usize.max := by scalar_tac
    have hi : (core.num.Usize.wrapping_add frm n).val = frm.val + n.val := wadd_val _ _ (by omega)
    have hlt : frm.val + n.val < bytes.val.length := by omega
    have hdrop : bytes.val.drop (frm.val + n.val) =
        bytes.val[frm.val + n.val] :: bytes.val.drop (frm.val + n.val + 1) :=
      (List.getElem_cons_drop hlt).symm
    rw [http1.class.spaces_loop]
    simp only [↓reduceIte, lift, bind_ok, ws_at_spec]
    rw [hi, wsAt_lt _ _ hlt, hdrop, cnt_cons]
    generalize wsByte bytes.val[frm.val + n.val] = g
    cases g with
    | true =>
      simp only [↓reduceIte]
      have hn1 : (core.num.Usize.wrapping_add n 1#usize).val = n.val + 1 :=
        wadd_val _ _ (by simp; omega)
      obtain ⟨m, hm, hmv⟩ := ih (core.num.Usize.wrapping_add n 1#usize)
        (by rw [hn1]; omega) (by rw [hn1]; omega)
      refine ⟨m, hm, ?_⟩
      rw [hmv, hn1]
      have : frm.val + (n.val + 1) = frm.val + n.val + 1 := by omega
      rw [this]
      omega
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, spaces_loop_stop]
      exact ⟨n, rfl, rfl⟩

/-- `class::spaces`: the count of leading SP and HTAB octets of `bytes[from..]`. -/
theorem spaces_spec (bytes : Slice U8) (frm : Usize) :
    ∃ n, http1.class.spaces bytes frm = ok n ∧
      n.val = cnt wsByte (bytes.val.drop frm.val) := by
  unfold http1.class.spaces
  by_cases h : frm.val ≤ bytes.val.length
  · obtain ⟨m, hm, hmv⟩ := spaces_loop_spec bytes frm _ 0#usize (by simpa using h) rfl
    exact ⟨m, hm, by simpa using hmv⟩
  · have hi : (core.num.Usize.wrapping_add frm 0#usize).val = frm.val := by
      rw [wadd_val _ _ (by simp; scalar_tac)]
      simp
    rw [http1.class.spaces_loop]
    simp only [↓reduceIte, lift, bind_ok, ws_at_spec]
    rw [hi, wsAt_ge _ _ (by omega)]
    simp only [Bool.false_eq_true, ↓reduceIte, spaces_loop_stop]
    refine ⟨0#usize, rfl, ?_⟩
    rw [List.drop_eq_nil_of_le (by omega), cnt_nil]
    rfl

/-- The end of `l[from..stop]` without its trailing SP and HTAB octets. -/
def trimEnd (l : List U8) (frm : Nat) : Nat → Nat
  | 0 => 0
  | e + 1 => if frm < e + 1 ∧ wsAt l e = true then trimEnd l frm e else e + 1

theorem trimmed_loop_stop (bytes : Slice U8) (frm e : Usize) :
    http1.class.trimmed_loop bytes frm e false = ok e := by
  rw [http1.class.trimmed_loop]
  simp only [Bool.false_eq_true, ↓reduceIte]

/-- `class::trimmed`: the end of `bytes[from..to]` without its trailing SP
and HTAB octets. -/
theorem trimmed_spec (bytes : Slice U8) (frm stop : Usize) :
    ∃ e, http1.class.trimmed bytes frm stop = ok e ∧
      e.val = trimEnd bytes.val frm.val stop.val := by
  unfold http1.class.trimmed
  suffices h : ∀ (k : Nat) (e : Usize), e.val = k →
      ∃ r, http1.class.trimmed_loop bytes frm e true = ok r ∧
        r.val = trimEnd bytes.val frm.val e.val from h stop.val stop rfl
  intro k
  induction k with
  | zero =>
    intro e he
    have hnot : decide (e > frm) = false := by
      rw [decide_eq_false_iff_not]
      intro hgt
      have : frm.val < e.val := hgt
      omega
    rw [http1.class.trimmed_loop]
    simp only [↓reduceIte, lift, bind_ok, ws_at_spec, hnot, Bool.false_and, Bool.false_eq_true,
      trimmed_loop_stop]
    exact ⟨e, rfl, by rw [he]; rfl⟩
  | succ k ih =>
    intro e he
    have h1 : (core.num.Usize.wrapping_sub e 1#usize).val = k := by
      rw [wsub_val _ _ (by simp; omega)]
      simp
      omega
    have hgt : decide (e > frm) = decide (frm.val < k + 1) := by
      congr 1
      change (frm.val < e.val) = _
      rw [he]
    rw [http1.class.trimmed_loop]
    simp only [↓reduceIte, lift, bind_ok, ws_at_spec]
    rw [h1, hgt, he]
    simp only [trimEnd]
    by_cases hc : frm.val < k + 1 ∧ wsAt bytes.val k = true
    · have hb : (decide (frm.val < k + 1) && wsAt bytes.val k) = true := by
        simp [hc.1, hc.2]
      rw [hb, if_t hc]
      simp only [↓reduceIte]
      obtain ⟨r, hr, hrv⟩ := ih (core.num.Usize.wrapping_sub e 1#usize) h1
      exact ⟨r, hr, by rw [hrv, h1]⟩
    · have hb : (decide (frm.val < k + 1) && wsAt bytes.val k) = false := by
        rw [Bool.eq_false_iff]
        intro hh
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hh
        exact hc hh
      rw [hb, if_f hc]
      simp only [Bool.false_eq_true, ↓reduceIte, trimmed_loop_stop]
      exact ⟨e, rfl, he⟩

/-! ## Comparisons -/

theorem exact_loop_stop (bytes word : Slice U8) (i : Usize) :
    http1.class.exact_loop bytes word i false = ok false := by
  rw [http1.class.exact_loop]
  simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]

theorem exact_loop_spec (bytes word : Slice U8) (hl : bytes.val.length = word.val.length) :
    ∀ (k : Nat) (i : Usize), i.val ≤ word.val.length → word.val.length - i.val = k →
      http1.class.exact_loop bytes word i true =
        ok (decide (bytes.val.drop i.val = word.val.drop i.val)) := by
  intro k
  induction k with
  | zero =>
    intro i hi hk
    have hnot : decide (i < Slice.len word) = false := by
      rw [decide_eq_false_iff_not]
      intro hlt
      have : i.val < word.val.length := by simpa [Slice.len] using hlt
      omega
    rw [http1.class.exact_loop]
    simp only [hnot, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    rw [List.drop_eq_nil_of_le (by omega), List.drop_eq_nil_of_le (by omega)]
    rfl
  | succ k ih =>
    intro i hi hk
    have hmax : word.val.length ≤ Usize.max := by scalar_tac
    have hiw : i.val < word.val.length := by omega
    have hib : i.val < bytes.val.length := by omega
    have hlt : decide (i < Slice.len word) = true := by
      rw [decide_eq_true_eq]
      change i.val < (Slice.len word).val
      simpa [Slice.len] using hiw
    have hi1 : (core.num.Usize.wrapping_add i 1#usize).val = i.val + 1 :=
      wadd_val _ _ (by simp; omega)
    rw [http1.class.exact_loop]
    simp only [hlt, Bool.and_self, ↓reduceIte, at_lt bytes i hib, at_lt word i hiw, bind_ok, lift]
    have hcons : (bytes.val.drop i.val = word.val.drop i.val) ↔
        (bytes.val[i.val] = word.val[i.val] ∧
          bytes.val.drop (i.val + 1) = word.val.drop (i.val + 1)) := by
      rw [List.drop_eq_getElem_cons hib, List.drop_eq_getElem_cons hiw, List.cons.injEq]
    by_cases heq : bytes.val[i.val] = word.val[i.val]
    · have hc : decide ((UScalar.cast .U16 bytes.val[i.val] : U16) =
          UScalar.cast .U16 word.val[i.val]) = true := by
        rw [heq]
        simp
      rw [hc, ih _ (by rw [hi1]; omega) (by rw [hi1]; omega), hi1]
      congr 1
      rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff, hcons]
      exact ⟨fun h => ⟨heq, h⟩, fun h => h.2⟩
    · have hc : decide ((UScalar.cast .U16 bytes.val[i.val] : U16) =
          UScalar.cast .U16 word.val[i.val]) = false := by
        rw [decide_eq_false_iff_not]
        exact fun h => heq (cast16_inj h)
      rw [hc, exact_loop_stop]
      congr 1
      symm
      rw [decide_eq_false_iff_not, hcons]
      exact fun h => heq h.1
/-- `class::exact`: whether the octets of two slices are the same. -/
theorem exact_spec (bytes word : Slice U8) :
    http1.class.exact bytes word = ok (decide (bytes.val = word.val)) := by
  unfold http1.class.exact
  by_cases hl : bytes.val.length = word.val.length
  · have hne : ¬ (Slice.len bytes != Slice.len word) = true := by
      simp only [bne_iff_ne, ne_eq, Decidable.not_not]
      apply UScalar.eq_of_val_eq
      simpa [Slice.len] using hl
    simp only [hne]
    rw [exact_loop_spec bytes word hl _ 0#usize (by simp) rfl]
    simp
  · have hne : (Slice.len bytes != Slice.len word) = true := by
      simp only [bne_iff_ne, ne_eq]
      intro h
      have := congrArg UScalar.val h
      simp [Slice.len] at this
      exact hl this
    rw [if_t hne]
    congr 1
    symm
    rw [decide_eq_false_iff_not]
    intro h
    exact hl (by rw [h])

theorem same_loop_stop (bytes word : Slice U8) (i : Usize) :
    http1.class.same_loop bytes word i false = ok false := by
  rw [http1.class.same_loop]
  simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]

theorem same_loop_spec (bytes word : Slice U8) (hl : bytes.val.length = word.val.length) :
    ∀ (k : Nat) (i : Usize), i.val ≤ word.val.length → word.val.length - i.val = k →
      http1.class.same_loop bytes word i true =
        ok (decide (Http1Spec.lowerBytes (specBytes (bytes.val.drop i.val)) =
          specBytes (word.val.drop i.val))) := by
  intro k
  induction k with
  | zero =>
    intro i hi hk
    have hnot : decide (i < Slice.len word) = false := by
      rw [decide_eq_false_iff_not]
      intro hlt
      have : i.val < word.val.length := by simpa [Slice.len] using hlt
      omega
    rw [http1.class.same_loop]
    simp only [hnot, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    rw [List.drop_eq_nil_of_le (by omega), List.drop_eq_nil_of_le (by omega)]
    rfl
  | succ k ih =>
    intro i hi hk
    have hmax : word.val.length ≤ Usize.max := by scalar_tac
    have hiw : i.val < word.val.length := by omega
    have hib : i.val < bytes.val.length := by omega
    have hlt : decide (i < Slice.len word) = true := by
      rw [decide_eq_true_eq]
      change i.val < (Slice.len word).val
      simpa [Slice.len] using hiw
    have hi1 : (core.num.Usize.wrapping_add i 1#usize).val = i.val + 1 :=
      wadd_val _ _ (by simp; omega)
    obtain ⟨lo, hlo, hlov⟩ := lower_spec bytes.val[i.val]
    rw [http1.class.same_loop]
    simp only [hlt, Bool.and_self, ↓reduceIte, at_lt bytes i hib, at_lt word i hiw, bind_ok, lift,
      cast8_cast16, hlo]
    rw [← List.getElem_cons_drop hib, ← List.getElem_cons_drop hiw]
    have hcons : ∀ (x y : U8) (a b : List U8),
        (Http1Spec.lowerBytes (specBytes (x :: a)) = specBytes (y :: b)) ↔
          (Http1Spec.lowerByte (specByte x) = specByte y ∧
            Http1Spec.lowerBytes (specBytes a) = specBytes b) := by
      intro x y a b
      simp [specBytes, Http1Spec.lowerBytes]
    by_cases heq : lo = word.val[i.val]
    · have hc : decide ((UScalar.cast .U16 lo : U16) = UScalar.cast .U16 word.val[i.val]) = true := by
        rw [heq]
        simp
      rw [hc, ih _ (by rw [hi1]; omega) (by rw [hi1]; omega), hi1]
      congr 1
      rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff, hcons, ← hlov, heq]
      simp
    · have hc : decide ((UScalar.cast .U16 lo : U16) = UScalar.cast .U16 word.val[i.val]) =
          false := by
        rw [decide_eq_false_iff_not]
        exact fun h => heq (cast16_inj h)
      rw [hc, same_loop_stop]
      congr 1
      symm
      rw [decide_eq_false_iff_not, hcons, ← hlov]
      exact fun h => heq (Http1ChunkLine.specByte_inj h.1)
/-- `class::same`: whether the octets of `bytes`, in lower case, are those of
`word`. For a `word` given in lower case this is `ciEq`. -/
theorem same_spec (bytes word : Slice U8) :
    http1.class.same bytes word =
      ok (decide (Http1Spec.lowerBytes (sb bytes) = sb word)) := by
  unfold http1.class.same
  by_cases hl : bytes.val.length = word.val.length
  · have hne : ¬ (Slice.len bytes != Slice.len word) = true := by
      simp only [bne_iff_ne, ne_eq, Decidable.not_not]
      apply UScalar.eq_of_val_eq
      simpa [Slice.len] using hl
    simp only [hne]
    rw [same_loop_spec bytes word hl _ 0#usize (by simp) rfl]
    simp
  · have hne : (Slice.len bytes != Slice.len word) = true := by
      simp only [bne_iff_ne, ne_eq]
      intro h
      have := congrArg UScalar.val h
      simp [Slice.len] at this
      exact hl this
    rw [if_t hne]
    congr 1
    symm
    rw [decide_eq_false_iff_not]
    intro h
    have := congrArg List.length h
    simp [Http1Spec.lowerBytes, specBytes] at this
    exact hl this

#print axioms at_spec
#print axioms is_hex_spec
#print axioms lower_spec
#print axioms is_name_byte_spec
#print axioms is_path_byte_spec
#print axioms part_spec
#print axioms keep_spec
#print axioms scan_spec
#print axioms spaces_spec
#print axioms trimmed_spec
#print axioms exact_spec
#print axioms same_spec

end Http1Bridge
