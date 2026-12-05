import Http2Proofs.Effect.Constants

/-! # Pure effect lemmas for the frame header parser, validator, and emitter

`Cfg` keeps the scalar fields of `FrameParser` as natural numbers. This module
owns `Frame::parser`, `FrameHeader::parser`, `HeaderParser::advance_byte`,
`HeaderParser::next`, `padded`, `stream_allowed`, `length_allowed`,
`fixed_fields`, `FrameHeader::fields`, and `FrameHeader::emitter`.
No RFC specifications are imported here. -/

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
  /-- The receiver's SETTINGS_MAX_FRAME_SIZE, `payload_bytes_max`. -/
  mx : U32

/-- The translated parser a `Cfg` stands for. -/
def Cfg.toP (c : Cfg) : http2.FrameParser :=
  http2.FrameParser.mk c.hp c.seen (u64 c.fields) (uz c.fieldsRead) (u64 c.setting)
    (u8 c.settingRead) c.state (uz c.read) (uz c.want) (uz c.left) (uz c.pad)
    c.payload c.out c.mx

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
  http2.HeaderParser.mk (http2.FrameHeader.mk 0#u32 0#u8 0#u8 0#u32) 0#u8 false none

/-- The frame parser with limit `mx` before any octet. -/
def c0 (mx : U32) : Cfg :=
  { hp := hp0, seen := http2.FrameHeader.mk 0#u32 0#u8 0#u8 0#u32,
    fields := 0, fieldsRead := 0, setting := 0, settingRead := 0, state := .Header,
    read := 0, want := 0, left := 0, pad := 0,
    payload := .Ping (Array.repeat 8#usize 0#u8), out := none, mx := mx }

theorem parser_eq (mx : U32) : http2.Frame.parser mx = ok (c0 mx).toP := by
  simp only [http2.Frame.parser, http2.FrameHeader.parser, bind_ok, Cfg.toP, c0, hp0]
  congr

@[simp] theorem c0_mx (mx : U32) : (c0 mx).mx = mx := rfl

/-- A parser with limit `mx` that holds the refusal `e` alone. -/
def refusal (mx : U32) (e : http2.Error) : Cfg :=
  { c0 mx with state := .Given, out := some (.Err e) }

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
    http2.HeaderParser.mk H (u8 9) true (some (.Ok (.Last H)))
  else { hp with header := h1, read := u8 (k + 1) }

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

theorem hp_next (hp : http2.HeaderParser) :
    http2.HeaderParser.Insts.Fictionet_codecMachineSourceResultFedFrameHeaderError.next hp =
      ok (hp.out, { hp with out := none }) := rfl

/-! ## A frame header's fixed fields -/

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

/-- `FrameHeader::fields` with limit `mx`: the octets of fixed fields a
frame header promises, the Pad Length octet included, or the refusal of the
header. -/
def fieldsN (mx len kind flags stream : Nat) : core.result.Result Nat http2.Error :=
  if 2147483647 < stream then .Err .Stream
  else if ¬ streamOkN kind stream then .Err .Stream
  else if ¬ lengthOkN kind flags len then .Err .Length
  else if mx < len then .Err .Length
  else if len < (if paddedN kind flags then 1 else fixedN kind flags) then .Err .Length
  else .Ok (fixedN kind flags)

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
def fieldsR (mx len kind flags stream : Nat) : core.result.Result Usize http2.Error :=
  match fieldsN mx len kind flags stream with
  | .Ok n => .Ok (uz n)
  | .Err e => .Err e

theorem fixedN_le (kind flags : Nat) : fixedN kind flags ≤ 8 := by
  unfold fixedN; split_ifs <;> omega

theorem fieldsN_le {mx len kind flags stream w : Nat}
    (h : fieldsN mx len kind flags stream = .Ok w) : w ≤ 8 := by
  unfold fieldsN at h
  split_ifs at h <;> simp at h <;> (rw [← h]; exact fixedN_le kind flags)

theorem fields_eq (H : http2.FrameHeader) (mx : U32) :
    http2.FrameHeader.fields H mx =
      ok (fieldsR mx.val H.length.val H.kind.val H.flags.val H.stream.val) := by
  obtain ⟨len, kind, flags, stream⟩ := H
  have hl := u32_lt len
  have clen : UScalar.cast .Usize len = uz len.val := by
    apply UScalar.eq_of_val_eq; rw [UScalar.cast_val_eq, uz_val_lt _ hl]
    exact Nat.mod_eq_of_lt (lt_of_lt_of_le hl usize_big)
  have h1 : (1#usize : Usize) = uz 1 := lit_uz _ (by simp) (by decide)
  have hmw := max_window_val
  have hlz : (uz len.val).val = len.val := uz_val_lt _ hl
  have h1z : (uz 1).val = 1 := uz_val_lt _ (by decide)
  have hfz : (uz (fixedN kind.val flags.val)).val = fixedN kind.val flags.val :=
    uz_val_lt _ (by have := fixedN_le kind.val flags.val; omega)
  have hfx := fixedN_le kind.val flags.val
  unfold http2.FrameHeader.fields fieldsR fieldsN
  simp only [stream_allowed_eq, length_allowed_eq, fixed_fields_eq, padded_eq, clen, lift,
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
        by_cases d : mx.val < len.val
        · have : len > mx := d
          simp [this, d]
        · have : ¬ len > mx := d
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

/-! ## The frame header emitter -/

/-- Pure acceptance predicate of `FrameHeader::emitter`. -/
def hdrEmitOk (l k f s : Nat) : Bool :=
  decide (l ≤ 16777215) && decide (s ≤ 2147483647) && (f &&& (255 - definedN k) == 0)

/-- The nine wire bytes of a frame header. -/
def hdrWireBytes (len : Nat) (kind flags : U8) (stream : Nat) : List U8 :=
  Wire.beBytes 3 len ++ [kind, flags] ++ Wire.beBytes 4 stream

/-- Pure effect of `FrameHeader::emitter`. -/
theorem header_emitter_effect (h : http2.FrameHeader) :
    ∃ r, http2.FrameHeader.emitter h = ok r ∧
      match r with
      | .Ok put =>
        hdrEmitOk h.length.val h.kind.val h.flags.val h.stream.val = true ∧
        put.at.val = 0 ∧
        put.bytes.val = hdrWireBytes h.length.val h.kind h.flags h.stream.val
      | .Err _ =>
        hdrEmitOk h.length.val h.kind.val h.flags.val h.stream.val = false := by
  obtain ⟨len, kind, flags, stream⟩ := h
  have hk := u8_lt kind
  have hf := u8_lt flags
  have hl := u32_lt len
  have hs := u32_lt stream
  have cmax := max_frame_cast_u32
  have hmw := max_window_val
  have hlm : (u32 16777215).val = 16777215 := by rw [u32_val]; decide
  unfold http2.FrameHeader.emitter
  simp only [lift, bind_ok, cmax]
  by_cases a : 16777215 < len.val
  · have : len > u32 16777215 := by show (u32 16777215).val < len.val; rw [hlm]; exact a
    refine ⟨.Err .Length, by simp [this], ?_⟩
    simp [hdrEmitOk]; omega
  have : ¬ len > u32 16777215 := by show ¬ (u32 16777215).val < len.val; rw [hlm]; exact a
  simp only [this, ↓reduceIte]
  by_cases b : 2147483647 < stream.val
  · have : stream > http2.MAX_WINDOW := by show http2.MAX_WINDOW.val < stream.val; omega
    refine ⟨.Err .Stream, by simp [this], ?_⟩
    simp [hdrEmitOk]; omega
  have : ¬ stream > http2.MAX_WINDOW := by show ¬ http2.MAX_WINDOW.val < stream.val; omega
  simp only [this, ↓reduceIte, defined_flags_eq, bind_ok]
  have hd : definedN kind.val < 256 := by unfold definedN; split_ifs <;> omega
  rw [not_u8 _ hd]
  have hand : (flags &&& u8 (255 - definedN kind.val)).val =
      flags.val &&& (255 - definedN kind.val) := by
    rw [UScalar.val_and, u8_val, Nat.mod_eq_of_lt (by omega)]
  by_cases c : flags.val &&& (255 - definedN kind.val) = 0
  · have : ¬ (flags &&& u8 (255 - definedN kind.val) != 0#u8) = true := by
      have e : flags &&& u8 (255 - definedN kind.val) = 0#u8 :=
        UScalar.eq_of_val_eq (by rw [hand, c]; rfl)
      simp [e]
    simp only [this, Bool.false_eq_true, ↓reduceIte]
    have hlb := CodecMeaning.u32_to_be_bytes len
    have hsb := CodecMeaning.u32_to_be_bytes stream
    obtain ⟨l, hlv⟩ : ∃ l, (core.num.U32.to_be_bytes len).val = l := ⟨_, rfl⟩
    obtain ⟨m, hmv⟩ : ∃ m, (core.num.U32.to_be_bytes stream).val = m := ⟨_, rfl⟩
    have hll : l.length = 4 := by rw [← hlv]; simp
    have hml : m.length = 4 := by rw [← hmv]; simp
    match l, hll, m, hml with
    | [l0, l1, l2, l3], _, [s0, s1, s2, s3], _ =>
      have ix : ∀ (arr : Std.Array U8 4#usize) (x0 x1 x2 x3 : U8), arr.val = [x0, x1, x2, x3] →
          Std.Array.index_usize arr 0#usize = ok x0 ∧ Std.Array.index_usize arr 1#usize = ok x1 ∧
          Std.Array.index_usize arr 2#usize = ok x2 ∧ Std.Array.index_usize arr 3#usize = ok x3 := by
        intro arr x0 x1 x2 x3 hv
        refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [Pz.arr_index _ _ (by decide), hv] <;> rfl
      obtain ⟨-, i1, i2, i3⟩ := ix _ _ _ _ _ hlv
      obtain ⟨j0, j1, j2, j3⟩ := ix _ _ _ _ _ hmv
      exists .Ok (fictionet_codec.emit.PutArray.mk
          (Std.Array.make 9#usize [l1, l2, l3, kind, flags, s0, s1, s2, s3]) 0#usize)
      refine ⟨by simp [i1, i2, i3, j0, j1, j2, j3, putArray_new_eq], ?_, rfl, ?_⟩
      · simp [hdrEmitOk]; omega
      · rw [hlv] at hlb
        rw [hmv] at hsb
        have h3 : Wire.beBytes 3 len.val = [l1, l2, l3] := by
          have : Wire.beBytes 3 len.val = (Wire.beBytes 4 len.val).drop 1 := rfl
          rw [this, ← hlb]
          rfl
        simp only [hdrWireBytes, h3, ← hsb, List.cons_append, List.nil_append]
        simp [Std.Array.make]
  · have : (flags &&& u8 (255 - definedN kind.val) != 0#u8) = true := by
      have e : flags &&& u8 (255 - definedN kind.val) ≠ 0#u8 := fun h =>
        c (by have := congrArg UScalar.val h; rw [hand] at this; exact this)
      simp [e]
    refine ⟨.Err .Flags, by simp [this], ?_⟩
    simp [hdrEmitOk, c]

end ProtoHttp2
