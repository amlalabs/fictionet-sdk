import FictionetProtoHttp1
import Http1ChunkLine
import CodecMeaning
import CodecMeaning.Pull
import Proofs

/-! # Bridge: `class.rs`

One theorem per translated function of `crates/protocols/http1/src/http1/class.rs`:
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


end Http1Bridge
