import ProtoHttp2Num
import ProtoHttp2Small

/-! # The frame reader's states by their numbers

`Cfg` is a `FrameParser` with every scalar field kept as a number, and
`Cfg.toP` the translated parser it stands for. The functions below say, on
numbers, what each translated step of the reader does; the theorems show the
translated code does exactly that. Nothing here is about RFC 9113 yet: this
is the reader's own behaviour, read off its translation. -/

open Aeneas Aeneas.Std Result fictionet_proto_http2

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false

namespace ProtoHttp2

/-- A frame parser, its scalar fields as numbers. -/
structure Cfg where
  hp : http2.HeaderParser
  seen : http2.FrameHeader
  fields : Nat
  fieldsRead : Nat
  setting : Nat
  settingRead : Nat
  state : http2.State
  read : Nat
  want : Nat
  left : Nat
  pad : Nat
  payload : http2.Payload
  out : Option (core.result.Result (fictionet_codec.parse.Fed http2.Frame) http2.Error)

/-- The translated parser a `Cfg` stands for. -/
def Cfg.toP (c : Cfg) : http2.FrameParser where
  header := c.hp
  seen := c.seen
  fields := u64 c.fields
  fields_read := uz c.fieldsRead
  setting := u64 c.setting
  setting_read := u8 c.settingRead
  state := c.state
  read := uz c.read
  want := uz c.want
  left := uz c.left
  pad := uz c.pad
  payload := c.payload
  out := c.out

/-- Every number fits its field. -/
structure Cfg.Fits (c : Cfg) : Prop where
  fields : c.fields < 2 ^ 64
  fieldsRead : c.fieldsRead ≤ Usize.max
  setting : c.setting < 2 ^ 64
  settingRead : c.settingRead < 2 ^ 8
  read : c.read ≤ Usize.max
  want : c.want ≤ Usize.max
  left : c.left ≤ Usize.max
  pad : c.pad ≤ Usize.max

/-- The header parser before any octet. -/
def hp0 : http2.HeaderParser :=
  { header := { length := 0#u32, kind := 0#u8, flags := 0#u8, stream := 0#u32 },
    read := 0#u8, given := false, out := none }

/-- The frame parser before any octet. -/
def c0 : Cfg :=
  { hp := hp0, seen := { length := 0#u32, kind := 0#u8, flags := 0#u8, stream := 0#u32 },
    fields := 0, fieldsRead := 0, setting := 0, settingRead := 0, state := .Header,
    read := 0, want := 0, left := 0, pad := 0,
    payload := .Ping (Array.repeat 8#usize 0#u8), out := none }

theorem parser_eq : http2.Frame.parser = ok c0.toP := by
  simp only [http2.Frame.parser, http2.FrameHeader.parser, bind_ok, Cfg.toP, c0, hp0]
  congr

/-- A parser that holds the refusal `e` alone. -/
def refusal (e : http2.Error) : Cfg := { c0 with state := .Given, out := some (.Err e) }

/-! ## The header parser -/

/-- What the header parser does with one octet, after `k ≤ 8` of them. -/
def hpStep (hp : http2.HeaderParser) (b : U8) : http2.HeaderParser :=
  let k := hp.read.val
  let h := hp.header
  let h1 : http2.FrameHeader :=
    if k ≤ 2 then { h with length := u32 (h.length.val * 256 + b.val) }
    else if k = 3 then { h with kind := b }
    else if k = 4 then { h with flags := b }
    else { h with stream := u32 (h.stream.val * 256 + b.val) }
  if k = 8 then
    let H : http2.FrameHeader := { h1 with stream := u32 (h1.stream.val % 2 ^ 31) }
    { header := H, read := u8 9, given := true, out := some (.Ok (.Last H)) }
  else { hp with header := h1, read := u8 (k + 1) }

theorem header_len_u8 : UScalar.cast .U8 http2.HEADER_LEN = u8 9 := by
  apply UScalar.eq_of_val_eq
  simp [UScalar.cast_val_eq, http2.HEADER_LEN, u8_val]

theorem hp_advance (hp : http2.HeaderParser) (b : U8) (hk : hp.read.val ≤ 8) :
    http2.HeaderParser.advance_byte hp b = ok (hpStep hp b) := by
  obtain ⟨⟨len, kind, flags, stream⟩, read, given, out⟩ := hp
  simp only at hk
  have hr : read = u8 read.val := u8_eq read
  generalize read.val = k at hr hk
  subst hr
  have hsat : core.num.U8.saturating_add (u8 k) 1#u8 = u8 (k + 1) := by
    rw [u8_sat_add _ (by rw [u8_val]; omega), u8_val, Nat.mod_eq_of_lt (by omega)]
  have hkv : (u8 k).val = k := by rw [u8_val]; omega
  have h0 : (0#u8 : U8) ≤ u8 k := by
    show (0#u8 : U8).val ≤ (u8 k).val
    rw [hkv]; exact Nat.zero_le _
  have e9 : (u8 (k + 1) = u8 9) ↔ k = 8 := by
    constructor
    · intro h
      have := congrArg UScalar.val h
      rw [u8_val, u8_val] at this
      omega
    · intro h; rw [h]
  unfold http2.HeaderParser.advance_byte hpStep
  simp only [h0, ↓reduceIte, lift, bind_ok, hsat, header_len_u8, hkv]
  obtain ⟨hl1, hl2⟩ := shl8_or_u32 len b
  obtain ⟨hs1, hs2⟩ := shl8_or_u32 stream b
  by_cases h2 : k ≤ 2
  · have hle : u8 k ≤ 2#u8 := by show (u8 k).val ≤ (2#u8 : U8).val; rw [hkv]; exact h2
    have hn8 : ¬ k = 8 := by omega
    simp [hle, hl1, hl2, h2, e9, hn8]
  · have hle : ¬ u8 k ≤ 2#u8 := by
      show ¬ (u8 k).val ≤ (2#u8 : U8).val; rw [hkv]; exact h2
    simp only [hle, ↓reduceIte, h2]
    split
    · rename_i heq
      have h3 : k = 3 := by have := congrArg UScalar.val heq; rw [hkv] at this; exact this
      subst h3
      simp [e9]
    · rename_i heq
      have h4 : k = 4 := by have := congrArg UScalar.val heq; rw [hkv] at this; exact this
      subst h4
      simp [e9]
    · rename_i n3 n4
      have h3 : ¬ k = 3 := fun h => n3 (by subst h; rfl)
      have h4 : ¬ k = 4 := fun h => n4 (by subst h; rfl)
      by_cases h8 : k = 8
      · subst h8
        simp [hs1, hs2, mask31]
      · simp [hs1, hs2, h3, h4, h8, e9]

/-! ## A frame header's fixed fields -/

/-- Bit `i` of a number. -/
def bitN (n i : Nat) : Bool := n / 2 ^ i % 2 = 1

/-- `padded`: whether a frame of type `kind` with `flags` has a Pad Length
octet. -/
def paddedN (kind flags : Nat) : Bool := (kind = 0 ∨ kind = 1 ∨ kind = 5) ∧ bitN flags 3

/-- `stream_allowed`. -/
def streamOkN (kind stream : Nat) : Bool :=
  if kind = 0 ∨ kind = 1 ∨ kind = 2 ∨ kind = 3 ∨ kind = 5 ∨ kind = 9 then stream ≠ 0
  else if kind = 4 ∨ kind = 6 ∨ kind = 7 then stream = 0
  else true

/-- `length_allowed`. -/
def lengthOkN (kind flags len : Nat) : Bool :=
  if kind = 2 then len = 5
  else if kind = 3 ∨ kind = 8 then len = 4
  else if kind = 4 then (if bitN flags 0 then len = 0 else len % 6 = 0)
  else if kind = 6 then len = 8
  else if kind = 7 then 8 ≤ len
  else true

/-- `fixed_fields`. -/
def fixedN (kind flags : Nat) : Nat :=
  if kind = 0 then (if paddedN kind flags then 1 else 0)
  else if kind = 1 then (if paddedN kind flags then 1 else 0) + (if bitN flags 5 then 5 else 0)
  else if kind = 2 then 5
  else if kind = 3 ∨ kind = 8 then 4
  else if kind = 5 then (if paddedN kind flags then 1 else 0) + 4
  else if kind = 6 ∨ kind = 7 then 8
  else 0

/-- `FrameHeader::fields`: the octets of fixed fields a frame header
promises, the Pad Length octet included, or the refusal of the header. -/
def fieldsN (len kind flags stream : Nat) : core.result.Result Nat http2.Error :=
  if 2147483647 < stream then .Err .Stream
  else if ¬ streamOkN kind stream then .Err .Stream
  else if ¬ lengthOkN kind flags len then .Err .Length
  else if 16777215 < len then .Err .Length
  else if len < (if paddedN kind flags then 1 else fixedN kind flags) then .Err .Length
  else .Ok (fixedN kind flags)

theorem and_bit (x : U8) (i : Nat) (hi : i < 8) :
    (x &&& u8 (2 ^ i) = 0#u8) ↔ ¬ bitN x.val i := by
  constructor
  · intro h hb
    have := congrArg UScalar.val h
    rw [UScalar.val_and, u8_val, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) hi)] at this
    simp only [bitN, decide_eq_true_eq] at hb
    have ht : (x.val &&& 2 ^ i).testBit i = true := by
      rw [Nat.testBit_and, Nat.testBit_two_pow_self, Bool.and_true, Nat.testBit_eq_decide_div_mod_eq]
      simp [hb]
    rw [this] at ht
    simp at ht
  · intro hb
    apply UScalar.eq_of_val_eq
    rw [UScalar.val_and, u8_val, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) hi)]
    show _ = 0
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
    by_cases hj : i = j
    · subst hj
      simp only [decide_true, Bool.and_true]
      rw [Nat.testBit_eq_decide_div_mod_eq]
      simp only [bitN, decide_eq_true_eq] at hb
      simp [hb]
    · simp [hj]

theorem bne_bit (x : U8) (i : Nat) (hi : i < 8) :
    (x &&& u8 (2 ^ i) != 0#u8) = bitN x.val i := by
  have := and_bit x i hi
  by_cases h : x &&& u8 (2 ^ i) = 0#u8
  · have hb : bitN x.val i = false := by simpa [h] using this
    simp [h, hb]
  · have hb : bitN x.val i = true := by simpa [h] using this
    simp [h, hb]

theorem bne8 (x : U8) : (x &&& 8#u8 != 0#u8) = bitN x.val 3 := bne_bit x 3 (by decide)
theorem bne1 (x : U8) : (x &&& 1#u8 != 0#u8) = bitN x.val 0 := bne_bit x 0 (by decide)
theorem bne32 (x : U8) : (x &&& 32#u8 != 0#u8) = bitN x.val 5 := bne_bit x 5 (by decide)

theorem land_bit (n i : Nat) : (n &&& 2 ^ i = 0) ↔ ¬ bitN n i := by
  constructor
  · intro h hb
    simp only [bitN, decide_eq_true_eq] at hb
    have ht : (n &&& 2 ^ i).testBit i = true := by
      rw [Nat.testBit_and, Nat.testBit_two_pow_self, Bool.and_true, Nat.testBit_eq_decide_div_mod_eq]
      simp [hb]
    rw [h] at ht
    simp at ht
  · intro hb
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
    by_cases hj : i = j
    · subst hj
      simp only [decide_true, Bool.and_true]
      rw [Nat.testBit_eq_decide_div_mod_eq]
      simp only [bitN, decide_eq_true_eq] at hb
      simp [hb]
    · simp [hj]

theorem land32 (n : Nat) : (n &&& 32 = 0) ↔ ¬ bitN n 5 := land_bit n 5
theorem land8 (n : Nat) : (n &&& 8 = 0) ↔ ¬ bitN n 3 := land_bit n 3

theorem bit0_eq (n : Nat) : bitN n 0 = decide (n % 2 = 1) := by simp [bitN]

theorem bne_u32 (x : U32) : (x != 0#u32) = !decide (x.val = 0) := by
  by_cases h : x.val = 0
  · have : x = 0#u32 := UScalar.eq_of_val_eq (by rw [h]; rfl)
    simp [this]
  · have : x ≠ 0#u32 := fun e => h (by rw [e]; rfl)
    simp [this, h]

theorem eq_u32_dec (x : U32) (n : Nat) (y : U32) (hy : y.val = n) :
    decide (x = y) = decide (x.val = n) := by
  rw [← hy]
  by_cases h : x = y
  · simp [h]
  · have : x.val ≠ y.val := fun e => h (UScalar.eq_of_val_eq e)
    simp [h, this]

theorem lit_uz {n : Nat} (x : Usize) (hx : x.val = n) (hn : n < 2 ^ 32) : x = uz n := by
  apply UScalar.eq_of_val_eq; rw [hx, uz_val_lt _ hn]

theorem uz_add (a b : Nat) (hab : a + b < 2 ^ 32) : uz a + uz b = ok (uz (a + b)) := by
  have := Usize.add_spec (x := uz a) (y := uz b) (by
    rw [uz_val_lt _ (by omega), uz_val_lt _ (by omega), usize_max_eq]; have := usize_big; omega)
  obtain ⟨z, hz, hzv⟩ := Library.ok_of_spec this
  rw [hz, lit_uz z (by rw [hzv, uz_val_lt _ (by omega), uz_val_lt _ (by omega)]) hab]

theorem padded_eq (kind flags : U8) :
    http2.padded kind flags = ok (paddedN kind.val flags.val) := by
  unfold http2.padded paddedN
  split <;> simp_all [UScalar.eq_equiv, CodecMeaning.uscalar_mk_val, lift, bne8]

theorem stream_allowed_eq (kind : U8) (stream : U32) :
    http2.stream_allowed kind stream = ok (streamOkN kind.val stream.val) := by
  unfold http2.stream_allowed streamOkN
  split <;> simp_all [UScalar.eq_equiv, CodecMeaning.uscalar_mk_val, bne_u32]

theorem length_allowed_eq (kind flags : U8) (len : U32) :
    http2.length_allowed kind flags len = ok (lengthOkN kind.val flags.val len.val) := by
  unfold http2.length_allowed lengthOkN
  split
  case h_4 =>
    simp only [lift, bind_ok, bne1]
    by_cases hb : bitN flags.val 0 = true
    · simp [hb, UScalar.eq_equiv, CodecMeaning.uscalar_mk_val]
    · simp only [hb, Bool.false_eq_true, ↓reduceIte, core.num.U32.is_multiple_of,
        UScalar.is_multiple_of, CodecMeaning.uscalar_mk_val]
      by_cases h6 : len.val % 6 = 0 <;> simp [h6]
  all_goals simp_all [UScalar.eq_equiv, UScalar.le_equiv, CodecMeaning.uscalar_mk_val]

theorem fixed_fields_eq (kind flags : U8) :
    http2.fixed_fields kind flags = ok (uz (fixedN kind.val flags.val)) := by
  have h1 : (1#usize : Usize) = uz 1 := lit_uz _ (by simp) (by decide)
  have h0 : (0#usize : Usize) = uz 0 := rfl
  have h4 : (4#usize : Usize) = uz 4 := lit_uz _ (by simp) (by decide)
  have h5 : (5#usize : Usize) = uz 5 := lit_uz _ (by simp) (by decide)
  have h8 : (8#usize : Usize) = uz 8 := lit_uz _ (by simp) (by decide)
  unfold http2.fixed_fields fixedN
  rw [padded_eq]
  simp only [h1, h0, h4, h5, h8]
  split <;> simp_all [UScalar.eq_equiv, CodecMeaning.uscalar_mk_val, lift, land32] <;>
    split_ifs <;> simp_all [uz_add]

/-- What `FrameHeader::fields` gives, as a translated result. -/
def fieldsR (len kind flags stream : Nat) : core.result.Result Usize http2.Error :=
  match fieldsN len kind flags stream with
  | .Ok n => .Ok (uz n)
  | .Err e => .Err e

theorem fixedN_le (kind flags : Nat) : fixedN kind flags ≤ 8 := by
  unfold fixedN; split_ifs <;> omega

theorem fields_eq (H : http2.FrameHeader) :
    http2.FrameHeader.fields H = ok (fieldsR H.length.val H.kind.val H.flags.val H.stream.val) := by
  obtain ⟨len, kind, flags, stream⟩ := H
  have hl := u32_lt len
  have cmax : UScalar.cast .U32 http2.MAX_FRAME_SIZE = u32 16777215 := by
    unfold http2.MAX_FRAME_SIZE
    apply UScalar.eq_of_val_eq; rw [u32_val]; simp [UScalar.cast_val_eq]
  have clen : UScalar.cast .Usize len = uz len.val := by
    apply UScalar.eq_of_val_eq; rw [UScalar.cast_val_eq, uz_val_lt _ hl]
    exact Nat.mod_eq_of_lt (lt_of_lt_of_le hl usize_big)
  have h1 : (1#usize : Usize) = uz 1 := lit_uz _ (by simp) (by decide)
  have hmw : (http2.MAX_WINDOW).val = 2147483647 := by simp [http2.MAX_WINDOW]
  have hlz : (uz len.val).val = len.val := uz_val_lt _ hl
  have h1z : (uz 1).val = 1 := uz_val_lt _ (by decide)
  have hfz : (uz (fixedN kind.val flags.val)).val = fixedN kind.val flags.val :=
    uz_val_lt _ (by have := fixedN_le kind.val flags.val; omega)
  have hfx := fixedN_le kind.val flags.val
  unfold http2.FrameHeader.fields fieldsR fieldsN
  simp only [stream_allowed_eq, length_allowed_eq, fixed_fields_eq, padded_eq, cmax, clen, lift,
    bind_ok]
  by_cases a : 2147483647 < stream.val
  · have : stream > http2.MAX_WINDOW := by
      show http2.MAX_WINDOW.val < stream.val; omega
    simp [this, a]
  · have : ¬ stream > http2.MAX_WINDOW := by
      show ¬ http2.MAX_WINDOW.val < stream.val; omega
    simp only [this, ↓reduceIte, a]
    by_cases b : streamOkN kind.val stream.val = true
    · simp only [b, ↓reduceIte, not_true_eq_false]
      by_cases c : lengthOkN kind.val flags.val len.val = true
      · simp only [c, ↓reduceIte, not_true_eq_false]
        by_cases d : 16777215 < len.val
        · have : len > u32 16777215 := by
            show (u32 16777215).val < len.val; rw [u32_val]; omega
          simp [this, d]
        · have : ¬ len > u32 16777215 := by
            show ¬ (u32 16777215).val < len.val; rw [u32_val]; omega
          simp only [this, ↓reduceIte, d]
          by_cases p : paddedN kind.val flags.val = true
          · simp only [p, ↓reduceIte, h1]
            by_cases e : len.val < 1
            · simp [e, hlz, h1z]
            · simp [e, hlz, h1z]
          · simp only [p, Bool.false_eq_true, ↓reduceIte]
            by_cases e : len.val < fixedN kind.val flags.val
            · simp [e, hlz, hfz]
            · simp [e, hlz, hfz]
      · simp [c]
    · simp [b]

end ProtoHttp2
