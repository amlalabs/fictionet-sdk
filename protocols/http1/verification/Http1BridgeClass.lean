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

/-- The octet of value `n`, as a translated octet. -/
theorem u8_of_val (b : U8) : (⟨BitVec.ofNat 8 b.val⟩ : U8) = b := by
  have hb : b.val < 256 := by scalar_tac
  apply UScalar.eq_of_val_eq
  show (BitVec.ofNat 8 b.val).toNat = b.val
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt hb

theorem u8_cast_usize (b : U8) : (UScalar.cast .Usize b).val = b.val := by
  apply UScalar.cast_val_mod_pow_greater_numBits_eq
  simp only [UScalarTy.numBits]
  cases System.Platform.numBits_eq <;> simp_all

/-- unreserved / sub-delims. -/
def nameByte (x : Http1Spec.Byte) : Bool := Http1Spec.isUnreserved x || Http1Spec.isSubDelim x

/-- The name table holds `nameByte` at each of the 256 octets, checked one
octet at a time. -/
theorem name_table : ∀ n : Fin 256,
    http1.class.NAME.val[n.val]? = some (nameByte (specByte ⟨BitVec.ofNat 8 n.val⟩)) := by
  decide +kernel

theorem is_name_byte_spec (b : U8) :
    http1.class.is_name_byte b = ok (nameByte (specByte b)) := by
  have hb : b.val < 256 := by scalar_tac
  have ht := name_table ⟨b.val, hb⟩
  simp only [u8_of_val] at ht
  simp only [http1.class.is_name_byte, lift, bind_ok, Array.index_usize,
    Array.getElem?_Usize_eq, u8_cast_usize, ht]

/-- The single octets of a path: unreserved / sub-delims / ":" / "@" / "/". -/
def pathByte (x : Http1Spec.Byte) : Bool :=
  Http1Spec.isUnreserved x || Http1Spec.isSubDelim x || x == Http1Spec.bColon ||
    x == Http1Spec.bAt || x == Http1Spec.bSlash

/-- The path table holds `pathByte` at each of the 256 octets. -/
theorem path_table : ∀ n : Fin 256,
    http1.class.PATH.val[n.val]? = some (pathByte (specByte ⟨BitVec.ofNat 8 n.val⟩)) := by
  decide +kernel

theorem is_path_byte_spec (b : U8) :
    http1.class.is_path_byte b = ok (pathByte (specByte b)) := by
  have hb : b.val < 256 := by scalar_tac
  have ht := path_table ⟨b.val, hb⟩
  simp only [u8_of_val] at ht
  simp only [http1.class.is_path_byte, lift, bind_ok, Array.index_usize,
    Array.getElem?_Usize_eq, u8_cast_usize, ht]

/-- The single octets of a query: those of a path, and "?". -/
def queryByte (x : Http1Spec.Byte) : Bool := pathByte x || x == Http1Spec.bQuestion

theorem FieldByte_has (b : U8) :
    http1.class.FieldByte.Insts.Fictionet_codecAsciiClass.has b = ok (fieldByte (specByte b)) :=
  is_field_byte_spec b

theorem PathByte_has (b : U8) :
    http1.class.PathByte.Insts.Fictionet_codecAsciiClass.has b = ok (pathByte (specByte b)) :=
  is_path_byte_spec b

/-- The query table holds `queryByte` at each of the 256 octets. -/
theorem query_table : ∀ n : Fin 256,
    http1.class.QUERY.val[n.val]? = some (queryByte (specByte ⟨BitVec.ofNat 8 n.val⟩)) := by
  decide +kernel

theorem QueryByte_has (b : U8) :
    http1.class.QueryByte.Insts.Fictionet_codecAsciiClass.has b = ok (queryByte (specByte b)) := by
  have hb : b.val < 256 := by scalar_tac
  have ht := query_table ⟨b.val, hb⟩
  simp only [u8_of_val] at ht
  simp only [http1.class.QueryByte.Insts.Fictionet_codecAsciiClass.has, lift, bind_ok,
    Array.index_usize, Array.getElem?_Usize_eq, u8_cast_usize, ht]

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

/-! ## Lanes -/

section Lanes

variable (pc : U8 → Bool)

/-- The count of the first `k` octets is the count, cut at `k`. -/
theorem cnt_take (l : List U8) (k : Nat) : cnt pc (l.take k) = min k (cnt pc l) := by
  induction l generalizing k with
  | nil => simp [cnt_nil]
  | cons b t ih =>
    cases k with
    | zero => simp [cnt_nil]
    | succ k =>
      rw [List.take_succ_cons, cnt_cons, cnt_cons, ih]
      cases pc b <;> simp

/-- Octets known to be in the class split off the front of the count. -/
theorem cnt_split (l : List U8) (k : Nat) (h : k ≤ cnt pc l) :
    cnt pc l = k + cnt pc (l.drop k) := by
  induction l generalizing k with
  | nil =>
    rw [cnt_nil] at h
    have : k = 0 := by omega
    subst this
    simp [cnt_nil]
  | cons b t ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [cnt_cons] at h ⊢
      by_cases hb : pc b = true
      · simp only [hb, ↓reduceIte] at h ⊢
        rw [List.drop_succ_cons, ih k (by omega)]
        omega
      · simp only [hb, Bool.false_eq_true, ↓reduceIte] at h
        omega

/-- A list is all in the class when its head is and its tail is. -/
theorem cnt_full_cons (b : U8) (t : List U8) :
    (cnt pc (b :: t) = (b :: t).length) ↔ (pc b = true ∧ cnt pc t = t.length) := by
  rw [cnt_cons]
  have := cnt_le pc t
  by_cases hb : pc b = true
  · simp only [hb, ↓reduceIte, List.length_cons, true_and]
    omega
  · simp only [hb, Bool.false_eq_true, ↓reduceIte, List.length_cons, false_and, iff_false]
    omega

end Lanes

theorem lane_const : http1.class.LANE = 16#usize := by
  unfold http1.class.LANE
  rfl

/-- `class::in_lane` on an octet of the window: whether it is in the class. -/
theorem in_lane_lt {C : Type} (CI : ascii.Class C) (pc : U8 → Bool)
    (hC : ∀ b, CI.has b = ok (pc b)) (window : Array U8 16#usize) (i : Usize)
    (hi : i.val < 16) :
    http1.class.in_lane CI window i = ok (pc (window.val[i.val]'(by simp; omega))) := by
  have hlen : window.val.length = 16 := by simp
  have hget : window.val[i.val]? = some (window.val[i.val]'(by omega)) := by
    simp [hlen, hi]
  unfold http1.class.in_lane
  simp only [lift, bind_ok, core.slice.Slice.get, core.slice.index.Usize.get,
    Slice.getElem?_Usize_eq, Array.to_slice, Slice.from_val, hget, hC]

/-- `class::lane`'s octet-by-octet loop: the count of leading octets of the
window from `i`. -/
theorem lane_loop_spec {C : Type} (CI : ascii.Class C) (pc : U8 → Bool)
    (hC : ∀ b, CI.has b = ok (pc b)) (window : Array U8 16#usize) (i : Usize)
    (hi : i.val ≤ 16) :
    ∃ j, http1.class.lane_loop1 CI window i = ok j ∧
      j.val = i.val + cnt pc (window.val.drop i.val) := by
  generalize hk : 16 - i.val = k
  induction k using Nat.strong_induction_on generalizing i with
  | _ k ih =>
    have hlen : window.val.length = 16 := by simp
    have step :
        http1.class.lane_loop1 CI window i =
          (match window.val[i.val]? with
          | none => ok i
          | some b => if pc b then http1.class.lane_loop1 CI window
              (core.num.Usize.wrapping_add i 1#usize) else ok i) := by
      rw [http1.class.lane_loop1]
      simp only [http1.class.in_lane, lift, bind_ok, core.slice.Slice.get,
        core.slice.index.Usize.get, Slice.getElem?_Usize_eq, Array.to_slice, Slice.from_val]
      cases window.val[i.val]? <;> simp [hC]
    by_cases hlt : i.val < 16
    · have hget : window.val[i.val]? = some window.val[i.val] := by simp [hlen, hlt]
      have hdrop : window.val.drop i.val = window.val[i.val] :: window.val.drop (i.val + 1) := by
        simp
      by_cases hb : pc window.val[i.val] = true
      · have hv : (core.num.Usize.wrapping_add i 1#usize).val = i.val + 1 := by
          rw [wadd_val i 1#usize (by scalar_tac)]
          simp
        obtain ⟨j, hj, hjv⟩ := ih (16 - (i.val + 1)) (by omega)
          (core.num.Usize.wrapping_add i 1#usize) (by omega) (by omega)
        refine ⟨j, by simpa [step, hget, hb] using hj, ?_⟩
        rw [hjv, hv, hdrop, cnt_cons]
        simp only [hb, ↓reduceIte]
        omega
      · refine ⟨i, by simp [step, hget, hb], ?_⟩
        rw [hdrop, cnt_cons]
        simp [hb]
    · have hget : window.val[i.val]? = none := by
        simp only [List.getElem?_eq_none_iff, hlen]
        omega
      refine ⟨i, by simp [step, hget], ?_⟩
      have : window.val.drop i.val = [] := by
        simp only [List.drop_eq_nil_iff, hlen]
        omega
      simp [this, cnt_nil]

/-! ### Masked lanes -/

/-- A lane's mask as a number: bit `j` is set when octet `j` is in the
class. -/
def maskL (pc : U8 → Bool) : List U8 → Nat
  | [] => 0
  | b :: t => (if pc b then 1 else 0) + 2 * maskL pc t

theorem maskL_lt (pc : U8 → Bool) (l : List U8) : maskL pc l < 2 ^ l.length := by
  induction l with
  | nil => simp [maskL]
  | cons b t ih =>
    simp only [maskL, List.length_cons, Nat.pow_succ]
    split <;> omega

/-- The mask's bits up to the first octet not in the class: the leading
ones, then a clear bit. -/
theorem maskL_mod (pc : U8 → Bool) (l : List U8) :
    maskL pc l % 2 ^ (cnt pc l + 1) = 2 ^ cnt pc l - 1 := by
  induction l with
  | nil => simp [maskL, cnt_nil]
  | cons b t ih =>
    rw [cnt_cons]
    by_cases hb : pc b = true
    · simp only [maskL, hb, ↓reduceIte]
      generalize hc : cnt pc t = c at ih
      generalize hm : maskL pc t = m at ih
      have hpos : 0 < 2 ^ (c + 1) := Nat.two_pow_pos _
      have hdm := Nat.div_add_mod m (2 ^ (c + 1))
      have hk : 2 ^ (c + 1 + 1) = 2 * 2 ^ (c + 1) := by
        rw [Nat.pow_succ]
        omega
      have hone := Nat.one_le_two_pow (n := c)
      have hc1 : 2 ^ (c + 1) = 2 * 2 ^ c := by rw [Nat.pow_succ]; omega
      rw [hk]
      have hsplit : 1 + 2 * m = (1 + 2 * (m % 2 ^ (c + 1))) +
          (2 * 2 ^ (c + 1)) * (m / 2 ^ (c + 1)) := by
        rw [Nat.mul_assoc]
        omega
      rw [hsplit, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by rw [ih]; omega), ih]
      omega
    · simp only [maskL, hb, Bool.false_eq_true, ↓reduceIte]
      simp

/-- With the leading ones of `x` below bit `c` and bit `c` clear, the run
of ones below the lowest clear bit, `x & !(x + 1)`, is `2^c - 1`. -/
theorem below_lowest_clear (x c : Nat) (x32 : x + 1 < 2 ^ 32) (c32 : c < 32)
    (low : x % 2 ^ (c + 1) = 2 ^ c - 1) :
    x &&& (2 ^ 32 - ((x + 1) + 1)) = 2 ^ c - 1 := by
  have split : x = 2 ^ (c + 1) * (x / 2 ^ (c + 1)) + (2 ^ c - 1) := by
    have := Nat.div_add_mod x (2 ^ (c + 1))
    omega
  generalize x / 2 ^ (c + 1) = q at split
  have hpos := Nat.one_le_two_pow (n := c)
  have kpos : 2 ^ c - 1 < 2 ^ (c + 1) := by
    rw [Nat.pow_succ]; omega
  have kone : 2 ^ c < 2 ^ (c + 1) := Nat.pow_lt_pow_right (by omega) (by omega)
  have succ : x + 1 = 2 ^ (c + 1) * q + 2 ^ c := by omega
  apply Nat.eq_of_testBit_eq
  intro i
  have xbit : x.testBit i = if i < c + 1 then decide (i < c) else q.testBit (i - (c + 1)) := by
    rw [split, Nat.testBit_two_pow_mul_add q kpos, Nat.testBit_two_pow_sub_one]
  have sbit : (x + 1).testBit i =
      if i < c + 1 then decide (i = c) else q.testBit (i - (c + 1)) := by
    rw [succ, Nat.testBit_two_pow_mul_add q kone, Nat.testBit_two_pow]
    split <;> simp [eq_comm]
  rw [Nat.testBit_and, Nat.testBit_two_pow_sub_succ x32, Nat.testBit_two_pow_sub_one, xbit, sbit]
  by_cases hi : i < c
  · simp [hi, show i < c + 1 by omega, show i ≠ c by omega, show i < 32 by omega]
  · by_cases hk : i = c
    · subst hk; simp
    · simp only [show ¬ i < c + 1 by omega, hi, ↓reduceIte, decide_false]
      cases q.testBit (i - (c + 1)) <;> simp

/-- A word of `k` low ones has `32 - k` leading zeros. -/
theorem leading_zeros_low_ones32 (y : U32) (k : Nat) (k32 : k ≤ 32) (hy : y.val = 2 ^ k - 1) :
    (core.num.U32.leading_zeros y).val = 32 - k := by
  have lz : (core.num.U32.leading_zeros y).val = BitVec.leadingZeros y.bv % 2 ^ 32 := by
    unfold core.num.U32.leading_zeros
    simp only [UScalar.val]
    rfl
  have v : y.bv.toNat = 2 ^ k - 1 := hy
  have lzle : BitVec.leadingZeros y.bv ≤ 32 := by
    unfold BitVec.leadingZeros
    split <;> omega
  rw [lz, Nat.mod_eq_of_lt (by omega)]
  unfold BitVec.leadingZeros
  by_cases k0 : k = 0
  · subst k0
    have : y.bv = 0 := by apply BitVec.eq_of_toNat_eq; simpa using v
    simp [this]
  · have ne : y.bv ≠ 0 := by
      intro e
      rw [e] at v
      have := Nat.one_lt_two_pow k0
      simp at v
      omega
    have log : Nat.log 2 y.bv.toNat = k - 1 := by
      rw [v]
      apply Nat.log_eq_of_pow_le_of_lt_pow
      · have : 2 ^ (k - 1) * 2 = 2 ^ k := by rw [← Nat.pow_succ]; congr 1; omega
        have := Nat.two_pow_pos (k - 1)
        omega
      · rw [show k - 1 + 1 = k by omega]
        have := Nat.two_pow_pos k
        omega
    simp only [ne, ↓reduceIte, log]
    omega

/-- `class::lane`'s masked loop: from `i`, the mask of the octets from `i`
moved up to bit `i`, added to the bits below. -/
theorem lane_mask_loop_spec {C : Type} (CI : ascii.Class C) (pc : U8 → Bool)
    (hC : ∀ b, CI.has b = ok (pc b)) (window : Array U8 16#usize) (ins : U32) (i : Usize)
    (hi : i.val ≤ 16) (hins : ins.val < 2 ^ i.val) :
    ∃ r, http1.class.lane_loop0 CI window ins i = ok r ∧
      r.val = ins.val + 2 ^ i.val * maskL pc (window.val.drop i.val) := by
  generalize hk : 16 - i.val = k
  induction k using Nat.strong_induction_on generalizing i ins with
  | _ k ih =>
    have hlen : window.val.length = 16 := by simp
    have size : U32.size = 2 ^ 32 := by simp [U32.size, U32.numBits]
    rw [http1.class.lane_loop0]
    by_cases hlt : i.val < 16
    · have hlt' : i < http1.class.LANE := by
        have : i.val < http1.class.LANE.val := by rw [lane_const]; simpa using hlt
        exact this
      have hdrop : window.val.drop i.val =
          (window.val[i.val]'(by omega)) :: window.val.drop (i.val + 1) := by
        simp
      simp only [hlt', ↓reduceIte, in_lane_lt CI pc hC window i hlt, bind_ok, lift]
      generalize hb : pc (window.val[i.val]'(by simp; omega)) = b
      have hbit : (core.convert.num.FromU32Bool.from b).val = if b then 1 else 0 := by
        cases b <;> rfl
      have hp : 2 ^ i.val ≤ 2 ^ 16 := Nat.pow_le_pow_right (by omega) hi
      obtain ⟨z, hz, hzv, _⟩ := Library.ok_of_spec (U32.ShiftLeft_spec
        (core.convert.num.FromU32Bool.from b) i (by scalar_tac))
      have hzv' : z.val = (if b then 1 else 0) * 2 ^ i.val := by
        rw [hzv, hbit, Nat.shiftLeft_eq, size]
        apply Nat.mod_eq_of_lt
        split <;> omega
      rw [hz]
      simp only [bind_ok]
      have hor : (ins ||| z).val = ins.val + (if b then 1 else 0) * 2 ^ i.val := by
        rw [UScalar.val_or, hzv']
        cases b
        · simp
        · simp only [↓reduceIte, Nat.one_mul]
          exact Nat.or_two_pow_eq_add_of_lt hins
      have hv : (core.num.Usize.wrapping_add i 1#usize).val = i.val + 1 := by
        rw [wadd_val i 1#usize (by scalar_tac)]
        simp
      have hins' : (ins ||| z).val < 2 ^ (i.val + 1) := by
        rw [hor, Nat.pow_succ]
        split <;> omega
      obtain ⟨r, hr, hrv⟩ := ih (16 - (i.val + 1)) (by omega) (ins ||| z)
        (core.num.Usize.wrapping_add i 1#usize) (by omega) (by rw [hv]; exact hins') (by omega)
      refine ⟨r, hr, ?_⟩
      rw [hrv, hor, hv, hdrop]
      simp only [maskL, hb, Nat.pow_succ]
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [Nat.mul_add, Nat.mul_assoc]
        omega
      · simp only [↓reduceIte]
        rw [Nat.mul_add, Nat.mul_assoc]
        omega
    · have hge : ¬ i < http1.class.LANE := by
        have : ¬ i.val < http1.class.LANE.val := by rw [lane_const]; simpa using hlt
        exact this
      simp only [hge, ↓reduceIte]
      have : window.val.drop i.val = [] := by
        simp only [List.drop_eq_nil_iff, hlen]
        omega
      refine ⟨ins, rfl, ?_⟩
      simp [this, maskL]

/-- The count a masked lane reads off its mask: the leading ones. -/
theorem lane_mask_count (ins : U32) (l : List U8) (pc : U8 → Bool) (hl : l.length = 16)
    (hins : ins.val = maskL pc l) :
    ∃ c, (do
        let i4 ← 32#u32 - core.num.U32.leading_zeros
          (ins &&& ~~~core.num.U32.wrapping_add ins 1#u32)
        ok (UScalar.cast .Usize i4) : Result Usize) = ok c ∧ c.val = cnt pc l := by
  have hlt := maskL_lt pc l
  rw [hl] at hlt
  have hc := cnt_le pc l
  rw [hl] at hc
  have h1 : (core.num.U32.wrapping_add ins 1#u32).val = ins.val + 1 := by
    rw [core.num.U32.wrapping_add_val_eq]
    simp only [UScalar.ofNatCore_val_eq, UScalar.size_def, UScalarTy.numBits]
    exact Nat.mod_eq_of_lt (by omega)
  have hnot : (~~~ (core.num.U32.wrapping_add ins 1#u32)).val = 2 ^ 32 - ((ins.val + 1) + 1) := by
    have h : (~~~ (core.num.U32.wrapping_add ins 1#u32)).bv.toNat =
        2 ^ 32 - 1 - (core.num.U32.wrapping_add ins 1#u32).bv.toNat := by
      simp [UScalar.bv_not, BitVec.toNat_not]
    change (~~~ (core.num.U32.wrapping_add ins 1#u32)).bv.toNat = _
    rw [h]
    change 2 ^ 32 - 1 - (core.num.U32.wrapping_add ins 1#u32).val = _
    rw [h1]
    omega
  have hbelow : (ins &&& ~~~ (core.num.U32.wrapping_add ins 1#u32)).val = 2 ^ cnt pc l - 1 := by
    rw [UScalar.val_and, hnot, hins]
    exact below_lowest_clear _ _ (by omega) (by omega) (maskL_mod pc l)
  have hlz := leading_zeros_low_ones32 _ (cnt pc l) (by omega) hbelow
  obtain ⟨z, hz, hzv, _⟩ := Library.ok_of_spec (U32.sub_spec (x := 32#u32)
    (y := core.num.U32.leading_zeros (ins &&& ~~~ (core.num.U32.wrapping_add ins 1#u32)))
    (by rw [hlz]; simp))
  refine ⟨UScalar.cast .Usize z, ?_, ?_⟩
  · simp only [hz, bind_ok]
  · rw [U32.cast_Usize_val_eq, hzv, hlz]
    have h32 : (32#u32 : U32).val = 32 := by simp
    rw [h32]
    omega

/-- `class::lane`: the count of leading octets in the class among the 16
from `frm`, when there are 16, with either way of reading the lane. -/
theorem lane_spec {C : Type} (CI : ascii.Class C) (pc : U8 → Bool)
    (hC : ∀ b, CI.has b = ok (pc b)) (bytes : Slice U8) (frm : Usize)
    (lanes : http1.class.Lanes)
    (h : frm.val + 16 ≤ bytes.val.length) :
    ∃ c, http1.class.lane CI bytes frm lanes = ok c ∧
      c.val = cnt pc ((bytes.val.drop frm.val).take 16) := by
  have hmax : bytes.val.length ≤ Usize.max := by scalar_tac
  have he : (core.num.Usize.wrapping_add frm http1.class.LANE).val = frm.val + 16 := by
    rw [lane_const, wadd_val frm 16#usize (by simp; omega)]
    simp
  obtain ⟨part, hp, hpv⟩ := part_spec bytes frm (core.num.Usize.wrapping_add frm http1.class.LANE)
  have hpart : part.val = (bytes.val.drop frm.val).take 16 := by
    rw [hpv, he]
    simp only [range]
    rw [if_t (⟨by omega, h⟩ : frm.val ≤ frm.val + 16 ∧ frm.val + 16 ≤ bytes.val.length), List.drop_take]
    congr 1
    omega
  have hplen : part.val.length = 16 := by
    rw [hpart, List.length_take, List.length_drop]
    omega
  let window : Array U8 16#usize := Array.repeat 16#usize 0#u8
  have hcopy : core.slice.Slice.copy_from_slice core.marker.CopyU8 (Array.to_slice window) part
      = ok part := by
    obtain ⟨v, hv, hveq⟩ := Library.ok_of_spec
      (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 (Array.to_slice window) part
        (by simp [Array.to_slice, Slice.length, hplen, window]))
    rw [hv, hveq]
  have hwin : (Array.from_slice window part).val = part.val :=
    Array.from_slice_val window part (by simp [hplen])
  cases lanes with
  | Listed =>
    obtain ⟨c, hc, hcv⟩ := lane_loop_spec CI pc hC (Array.from_slice window part) 0#usize (by simp)
    refine ⟨c, ?_, ?_⟩
    · unfold http1.class.lane
      simp only [lift, bind_ok, hp, Array.to_slice_mut]
      change (do
        let s1 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 (Array.to_slice window) part
        http1.class.lane_loop1 CI (Array.from_slice window s1) 0#usize) = ok c
      simp [hcopy, hc]
    · rw [hcv, hwin, hpart]
      simp
  | Masked =>
    obtain ⟨ins, hins, hinsv⟩ := lane_mask_loop_spec CI pc hC (Array.from_slice window part)
      0#u32 0#usize (by simp) (by simp)
    have hinsv' : ins.val = maskL pc part.val := by
      rw [hinsv, hwin]
      simp
    obtain ⟨c, hc, hcv⟩ := lane_mask_count ins part.val pc hplen hinsv'
    refine ⟨c, ?_, ?_⟩
    · unfold http1.class.lane
      simp only [lift, bind_ok, hp, Array.to_slice_mut]
      change (do
        let s1 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 (Array.to_slice window) part
        let ins ← http1.class.lane_loop0 CI (Array.from_slice window s1) 0#u32 0#usize
        let i4 ← 32#u32 - core.num.U32.leading_zeros
          (ins &&& ~~~core.num.U32.wrapping_add ins 1#u32)
        ok (UScalar.cast .Usize i4)) = ok c
      simp only [hcopy, bind_ok, hins]
      exact hc
    · rw [hcv, hpart]

/-- `class::in_lanes`'s loop: with `last + 16` octets in `rest` and the first
`n` of them known to be in the class, the count. -/
theorem scan_loop_spec {C : Type} (CI : ascii.Class C) (pc : U8 → Bool)
    (hC : ∀ b, CI.has b = ok (pc b)) (lanes : http1.class.Lanes) (rest : Slice U8)
    (last n : Usize)
    (hlast : last.val + 16 = rest.val.length) (hn : n.val ≤ cnt pc rest.val) :
    ∃ m, http1.class.in_lanes_loop CI rest lanes last n = ok m ∧ m.val = cnt pc rest.val := by
  generalize hk : rest.val.length - n.val = k
  induction k using Nat.strong_induction_on generalizing n with
  | _ k ih =>
    have hle := cnt_le pc rest.val
    have hmax : rest.val.length ≤ Usize.max := by scalar_tac
    rw [http1.class.in_lanes_loop]
    by_cases hlt : n < last
    · have hlt' : n.val < last.val := hlt
      obtain ⟨c, hc, hcv⟩ := lane_spec CI pc hC rest n lanes (by omega)
      rw [cnt_take] at hcv
      have hsplit := cnt_split pc rest.val n.val hn
      simp only [hlt, ↓reduceIte, hc, bind_ok]
      by_cases hcl : c < http1.class.LANE
      · have hcl' : c.val < 16 := by
          have : c.val < http1.class.LANE.val := hcl
          rw [lane_const] at this
          simpa using this
        simp only [hcl, ↓reduceIte, lift]
        refine ⟨_, rfl, ?_⟩
        rw [wadd_val n c (by omega)]
        omega
      · have hcl' : ¬ c.val < 16 := by
          have : ¬ c.val < http1.class.LANE.val := hcl
          rw [lane_const] at this
          simpa using this
        have hv : (core.num.Usize.wrapping_add n http1.class.LANE).val = n.val + 16 := by
          rw [lane_const, wadd_val n 16#usize (by simp; omega)]
          simp
        simp only [hcl, ↓reduceIte, lift, bind_ok]
        exact ih (rest.val.length - (n.val + 16)) (by omega)
          (core.num.Usize.wrapping_add n http1.class.LANE) (by omega) (by omega)
    · have hge : last.val ≤ n.val := by
        have : ¬ n.val < last.val := hlt
        omega
      obtain ⟨c, hc, hcv⟩ := lane_spec CI pc hC rest last lanes (by omega)
      rw [cnt_take] at hcv
      have hsplit := cnt_split pc rest.val last.val (by omega)
      have hdl : (rest.val.drop last.val).length = 16 := by
        simp only [List.length_drop]
        omega
      have hle2 := cnt_le pc (rest.val.drop last.val)
      simp only [hlt, ↓reduceIte, hc, bind_ok, lift]
      refine ⟨_, rfl, ?_⟩
      rw [wadd_val last c (by omega)]
      omega

/-- `class::in_lanes`: the count of leading octets of `rest`, which has at
least 16, in the class. -/
theorem in_lanes_spec {C : Type} (CI : ascii.Class C) (pc : U8 → Bool)
    (hC : ∀ b, CI.has b = ok (pc b)) (rest : Slice U8) (lanes : http1.class.Lanes)
    (h16 : 16 ≤ rest.val.length) :
    ∃ m, http1.class.in_lanes CI rest lanes = ok m ∧ m.val = cnt pc rest.val := by
  have hlen : (Slice.len rest).val = rest.val.length := by simp [Slice.len]
  have hlast : (core.num.Usize.wrapping_sub (Slice.len rest) http1.class.LANE).val + 16 =
      rest.val.length := by
    rw [wsub_val _ _ (by rw [lane_const, hlen]; simp; omega), hlen, lane_const]
    simp
    omega
  unfold http1.class.in_lanes
  simp only [lift, bind_ok]
  exact scan_loop_spec CI pc hC lanes rest _ 0#usize hlast (by simp)

/-- `class::all`'s loop: the flag so far, and whether every octet from `i`
is in the class. -/
theorem all_loop_spec {C : Type} (CI : ascii.Class C) (pc : U8 → Bool)
    (hC : ∀ b, CI.has b = ok (pc b)) (bytes : Slice U8) (acc : Bool) (i : Usize)
    (hi : i.val ≤ bytes.val.length) :
    http1.class.all_loop CI bytes acc i =
      ok (acc && decide (cnt pc (bytes.val.drop i.val) = (bytes.val.drop i.val).length)) := by
  generalize hk : bytes.val.length - i.val = k
  induction k using Nat.strong_induction_on generalizing i acc with
  | _ k ih =>
    have hmax : bytes.val.length ≤ Usize.max := by scalar_tac
    have hlen : (Slice.len bytes).val = bytes.val.length := by simp [Slice.len]
    rw [http1.class.all_loop]
    by_cases hlt : i < Slice.len bytes
    · have hlt' : i.val < bytes.val.length := by
        have : i.val < (Slice.len bytes).val := hlt
        omega
      have hv : (core.num.Usize.wrapping_add i 1#usize).val = i.val + 1 := by
        rw [wadd_val i 1#usize (by scalar_tac)]
        simp
      have hdrop : bytes.val.drop i.val = bytes.val[i.val] :: bytes.val.drop (i.val + 1) := by
        simp
      simp only [hlt, ↓reduceIte, at_lt bytes i hlt', lift, bind_ok, cast8_cast16, hC,
        cast16_lt]
      rw [ih (bytes.val.length - (i.val + 1)) (by omega) _ _ (by omega) (by omega), hv, hdrop]
      have hfull := cnt_full_cons pc bytes.val[i.val] (bytes.val.drop (i.val + 1))
      cases acc <;> cases hb : pc bytes.val[i.val] <;> simp_all
    · have hge : bytes.val.length ≤ i.val := by
        have : ¬ i.val < (Slice.len bytes).val := hlt
        omega
      have hnil : bytes.val.drop i.val = [] := by
        simp only [List.drop_eq_nil_iff]
        omega
      simp only [hlt, ↓reduceIte, hnil, cnt_nil, List.length_nil, decide_true, Bool.and_true]

/-- `class::all`: whether every octet of `bytes` is in the class. -/
theorem all_spec {C : Type} (CI : ascii.Class C) (pc : U8 → Bool)
    (hC : ∀ b, CI.has b = ok (pc b)) (bytes : Slice U8) :
    http1.class.all CI bytes = ok (decide (cnt pc bytes.val = bytes.val.length)) := by
  unfold http1.class.all
  rw [all_loop_spec CI pc hC bytes true 0#usize (by simp)]
  simp

/-! ## Scans -/

/-- `class::scan_by`: the count of leading octets of `bytes[from..]` in a
class, with either way of reading lanes. -/
theorem scan_by_spec {C : Type} (CI : ascii.Class C) (pc : U8 → Bool)
    (hC : ∀ b, CI.has b = ok (pc b)) (bytes : Slice U8) (frm : Usize)
    (lanes : http1.class.Lanes) :
    ∃ n, http1.class.scan_by CI bytes frm lanes = ok n ∧
      n.val = cnt pc (bytes.val.drop frm.val) := by
  unfold http1.class.scan_by
  obtain ⟨rest, hrest, hrv⟩ := tail_spec bytes frm
  simp only [hrest, bind_ok]
  rw [← hrv]
  have hlen : (Slice.len rest).val = rest.val.length := by simp [Slice.len]
  have hblock : http1.class.BLOCK = 64#usize := by
    unfold http1.class.BLOCK
    rfl
  by_cases hbig : Slice.len rest >= http1.class.BLOCK
  · simp only [hbig, ↓reduceIte]
    have hge : 64 ≤ rest.val.length := by
      have : http1.class.BLOCK.val ≤ (Slice.len rest).val := hbig
      rw [hblock, hlen] at this
      simpa using this
    have hmax : rest.val.length ≤ Usize.max := by scalar_tac
    cases lanes with
    | Listed =>
      simp only [bind_ok, ↓reduceIte]
      exact leading_spec CI pc hC rest
    | Masked =>
      simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨s, hs, hsv⟩ := part_spec rest 0#usize http1.class.BLOCK
      have hsv' : s.val = rest.val.take 64 := by
        rw [hsv, hblock]
        unfold range
        split
        · simp
        · rename_i hc
          simp at hc
          omega
      have hs16 : 16 ≤ s.val.length := by
        rw [hsv']
        simp
        omega
      obtain ⟨first, hf, hfv⟩ := in_lanes_spec CI pc hC s .Masked hs16
      rw [hsv', cnt_take] at hfv
      simp only [hs, bind_ok, hf]
      by_cases hfl : first < http1.class.BLOCK
      · have hfl' : first.val < 64 := by
          have : first.val < http1.class.BLOCK.val := hfl
          rw [hblock] at this
          simpa using this
        simp only [hfl, ↓reduceIte]
        refine ⟨first, rfl, ?_⟩
        omega
      · have hfl' : ¬ first.val < 64 := by
          have : ¬ first.val < http1.class.BLOCK.val := hfl
          rw [hblock] at this
          simpa using this
        simp only [hfl, ↓reduceIte]
        obtain ⟨s1, hs1, hs1v⟩ := tail_spec rest http1.class.BLOCK
        have hs1v' : s1.val = rest.val.drop 64 := by
          rw [hs1v, hblock]
          simp
        obtain ⟨i1, hi1, hi1v⟩ := leading_spec CI pc hC s1
        simp only [hs1, bind_ok, hi1]
        refine ⟨_, rfl, ?_⟩
        have hsplit := cnt_split pc rest.val 64 (by omega)
        have hle := cnt_le pc (rest.val.drop 64)
        have hdl : (rest.val.drop 64).length = rest.val.length - 64 := by simp
        have hi1v' : i1.val = cnt pc (rest.val.drop 64) := by rw [hi1v, hs1v']
        rw [hblock, wadd_val 64#usize i1 (by simp; omega)]
        simp
        omega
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
    · simp only [hone, ↓reduceIte]
      by_cases hshort : Slice.len rest < http1.class.LANE
      · simp only [hshort, ↓reduceIte]
        exact leading_short_spec CI pc hC rest
      · have hl16 : 16 ≤ rest.val.length := by
          have : ¬ ((Slice.len rest).val < http1.class.LANE.val) := hshort
          rw [lane_const, hlen] at this
          simp at this
          omega
        simp only [hshort, ↓reduceIte]
        exact in_lanes_spec CI pc hC rest lanes hl16

/-- `class::scan`: the count of leading octets of `bytes[from..]` in a class. -/
theorem scan_spec {C : Type} (CI : ascii.Class C) (pc : U8 → Bool)
    (hC : ∀ b, CI.has b = ok (pc b)) (bytes : Slice U8) (frm : Usize) :
    ∃ n, http1.class.scan CI bytes frm = ok n ∧
      n.val = cnt pc (bytes.val.drop frm.val) := by
  unfold http1.class.scan
  exact scan_by_spec CI pc hC bytes frm _

/-- `class::scan_listed`: the same count as `scan`. -/
theorem scan_listed_spec {C : Type} (CI : ascii.Class C) (pc : U8 → Bool)
    (hC : ∀ b, CI.has b = ok (pc b)) (bytes : Slice U8) (frm : Usize) :
    ∃ n, http1.class.scan_listed CI bytes frm = ok n ∧
      n.val = cnt pc (bytes.val.drop frm.val) := by
  unfold http1.class.scan_listed
  exact scan_by_spec CI pc hC bytes frm _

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
#print axioms scan_listed_spec
#print axioms spaces_spec
#print axioms trimmed_spec
#print axioms exact_spec
#print axioms same_spec

end Http1Bridge
