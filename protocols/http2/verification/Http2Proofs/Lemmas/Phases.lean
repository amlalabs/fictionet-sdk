import Http2Proofs.Lemmas.Step

/-! # The reader's phases, octet by octet

What `byteC` (the translated `Bytewise::byte`, by `byte_eq`) does in each
phase of a frame: the nine header octets, the fixed fields (the Pad Length
octet first in a padded frame), the content, and the padding. -/

open Aeneas Aeneas.Std Result fictionet_proto_http2

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false

namespace ProtoHttp2

/-! ## The header -/

/-- The header the header parser holds after the octets `pre`, at most nine. -/
def hdrOf : List U8 → http2.FrameHeader
  | [] => http2.FrameHeader.mk 0#u32 0#u8 0#u8 0#u32
  | [a] => http2.FrameHeader.mk (u32 a.val) 0#u8 0#u8 0#u32
  | [a, b] => http2.FrameHeader.mk (u32 (a.val * 256 + b.val)) 0#u8 0#u8 0#u32
  | [a, b, c] => http2.FrameHeader.mk (u32 ((a.val * 256 + b.val) * 256 + c.val)) 0#u8 0#u8 0#u32
  | [a, b, c, t] => http2.FrameHeader.mk (u32 ((a.val * 256 + b.val) * 256 + c.val)) t 0#u8 0#u32
  | [a, b, c, t, f] => http2.FrameHeader.mk (u32 ((a.val * 256 + b.val) * 256 + c.val)) t f 0#u32
  | [a, b, c, t, f, s0] =>
    http2.FrameHeader.mk (u32 ((a.val * 256 + b.val) * 256 + c.val)) t f (u32 s0.val)
  | [a, b, c, t, f, s0, s1] =>
    http2.FrameHeader.mk (u32 ((a.val * 256 + b.val) * 256 + c.val)) t f (u32 (s0.val * 256 + s1.val))
  | [a, b, c, t, f, s0, s1, s2] =>
    http2.FrameHeader.mk (u32 ((a.val * 256 + b.val) * 256 + c.val)) t f
      (u32 ((s0.val * 256 + s1.val) * 256 + s2.val))
  | [a, b, c, t, f, s0, s1, s2, s3] =>
    http2.FrameHeader.mk (u32 ((a.val * 256 + b.val) * 256 + c.val)) t f
      (u32 ((((s0.val * 256 + s1.val) * 256 + s2.val) * 256 + s3.val) % 2 ^ 31))
  | _ => http2.FrameHeader.mk 0#u32 0#u8 0#u8 0#u32

/-- The header parser after the octets `pre`, before the ninth. -/
def hpOf (pre : List U8) : http2.HeaderParser :=
  http2.HeaderParser.mk (hdrOf pre) (u8 pre.length) false none

/-- The header parser once the nine octets `h9` are read and its header taken. -/
def hp9 (h9 : List U8) : http2.HeaderParser :=
  http2.HeaderParser.mk (hdrOf h9) (u8 9) true none

theorem hp0_eq : hp0 = hpOf [] := rfl

theorem u32_small (n : Nat) (h : n < 2 ^ 32) : (u32 n).val = n := by
  rw [u32_val, Nat.mod_eq_of_lt h]

theorem hpStep_hpOf (pre : List U8) (hk : pre.length ≤ 7) (b : U8) :
    hpStep (hpOf pre) b = hpOf (pre ++ [b]) := by
  have hb := u8_lt b
  match pre, hk with
  | [], _ => simp [hpStep, hpOf, hdrOf, u8_val, u32_val]
  | [a], _ =>
    have := u8_lt a
    simp [hpStep, hpOf, hdrOf, u8_val, u32_small _ (show a.val < 2 ^ 32 by omega)]
  | [a, b'], _ =>
    have := u8_lt a; have := u8_lt b'
    simp [hpStep, hpOf, hdrOf, u8_val, u32_small _ (show a.val * 256 + b'.val < 2 ^ 32 by omega)]
  | [a, b', c], _ => simp [hpStep, hpOf, hdrOf, u8_val]
  | [a, b', c, t], _ => simp [hpStep, hpOf, hdrOf, u8_val]
  | [a, b', c, t, f], _ =>
    simp [hpStep, hpOf, hdrOf, u8_val]
  | [a, b', c, t, f, s0], _ =>
    have := u8_lt s0
    simp [hpStep, hpOf, hdrOf, u8_val, u32_small _ (show s0.val < 2 ^ 32 by omega)]
  | [a, b', c, t, f, s0, s1], _ =>
    have := u8_lt s0; have := u8_lt s1
    simp [hpStep, hpOf, hdrOf, u8_val,
      u32_small _ (show s0.val * 256 + s1.val < 2 ^ 32 by omega)]

theorem hpStep_last (pre : List U8) (hk : pre.length = 8) (b : U8) :
    hpStep (hpOf pre) b =
      http2.HeaderParser.mk (hdrOf (pre ++ [b])) (u8 9) true
        (some (.Ok (.Last (hdrOf (pre ++ [b]))))) := by
  match pre, hk with
  | [a, b', c, t, f, s0, s1, s2], _ =>
    have := u8_lt s0; have := u8_lt s1; have := u8_lt s2
    have hs : (u32 ((s0.val * 256 + s1.val) * 256 + s2.val)).val =
        (s0.val * 256 + s1.val) * 256 + s2.val := u32_small _ (by omega)
    simp [hpStep, hpOf, hdrOf, u8_val, hs]
    have hb := u8_lt b
    rw [u32_val, Nat.mod_mod_of_dvd _ (by decide)]

/-- A parser that has read the header octets `pre`, at most eight. -/
def hdrCfg (mx : U32) (pre : List U8) : Cfg := { c0 mx with hp := hpOf pre, read := pre.length }

theorem hdrCfg_nil (mx : U32) : hdrCfg mx [] = c0 mx := rfl

theorem fullC_hdr (mx : U32) (pre : List U8) : fullC (hdrCfg mx pre) = false := rfl

theorem hdr_step (mx : U32) (pre : List U8) (hk : pre.length ≤ 7) (b : U8) :
    byteC (hdrCfg mx pre) b = hdrCfg mx (pre ++ [b]) := by
  have := max_big
  have hn : ¬ Usize.max < pre.length + 1 := by omega
  simp only [byteC, fullC_hdr, Bool.false_eq_true, ↓reduceIte]
  have e := hpStep_hpOf pre hk b
  simp only [hpOf] at e
  simp only [advByteC, hdrCfg, c0, hpOf]
  simp only [hn, ↓reduceIte, e]
  simp [advanceC, tailC, List.length_append]

/-- The nine header octets as the frame header the parser reads. -/
def hdrFull (h9 : List U8) : http2.FrameHeader := hdrOf h9

theorem hdr_last (mx : U32) (pre : List U8) (hk : pre.length = 8) (b : U8) :
    byteC (hdrCfg mx pre) b =
      match fieldsN mx.val (hdrOf (pre ++ [b])).length.val (hdrOf (pre ++ [b])).kind.val
          (hdrOf (pre ++ [b])).flags.val (hdrOf (pre ++ [b])).stream.val with
      | .Err e => refusal mx e
      | .Ok w =>
        settleC mx (advanceC { c0 mx with hp := hp9 (pre ++ [b]), seen := hdrOf (pre ++ [b]), state := .Fields, read := 9, want := w }) := by
  have := max_big
  have hn : ¬ Usize.max < pre.length + 1 := by omega
  simp only [byteC, fullC_hdr, Bool.false_eq_true, ↓reduceIte]
  have e := hpStep_last pre hk b
  simp only [hpOf] at e
  simp only [advByteC, hdrCfg, c0, hpOf]
  simp only [hn, ↓reduceIte, e, fedFound]
  cases fieldsN mx.val (hdrOf (pre ++ [b])).length.val (hdrOf (pre ++ [b])).kind.val
      (hdrOf (pre ++ [b])).flags.val (hdrOf (pre ++ [b])).stream.val with
  | Err e => rfl
  | Ok w => simp [hp9, hk]

/-! ## The fixed fields, the content and the padding -/

theorem fullC_open (c : Cfg) (hs : c.state ≠ .Given) (ho : c.out = none) : fullC c = false := by
  unfold fullC; cases h : c.state <;> simp_all

theorem fields_shift (c : Cfg) (hs : c.state = .Fields) (ho : c.out = none)
    (hp : ¬ (c.fieldsRead = 0 ∧ paddedN c.seen.kind.val c.seen.flags.val = true))
    (hr : c.read + 1 ≤ Usize.max) (hf : c.fieldsRead + 1 ≤ Usize.max)
    (hw : c.fieldsRead + 1 ≠ c.want) (b : U8) :
    byteC c b = { c with fields := (c.fields * 256 + b.val) % 2 ^ 64, fieldsRead := c.fieldsRead + 1, read := c.read + 1 } := by
  simp only [byteC, fullC_open c (by rw [hs]; simp) ho, Bool.false_eq_true, ↓reduceIte]
  have hp' : ¬ (c.fieldsRead = 0 ∧ paddedN c.seen.kind.val c.seen.flags.val = true) := hp
  simp only [advByteC, show ¬ Usize.max < c.read + 1 by omega, ↓reduceIte, hs, hp',
    show ¬ Usize.max < c.fieldsRead + 1 by omega]
  simp [advanceC, hw]

theorem fields_shift_last (c : Cfg) (hs : c.state = .Fields) (ho : c.out = none)
    (hp : ¬ (c.fieldsRead = 0 ∧ paddedN c.seen.kind.val c.seen.flags.val = true))
    (hr : c.read + 1 ≤ Usize.max) (hf : c.fieldsRead + 1 ≤ Usize.max) (b : U8) :
    byteC c b = settleC c.mx (advanceC { c with fields := (c.fields * 256 + b.val) % 2 ^ 64, fieldsRead := c.fieldsRead + 1, read := c.read + 1 }) := by
  simp only [byteC, fullC_open c (by rw [hs]; simp) ho, Bool.false_eq_true, ↓reduceIte]
  have hp' : ¬ (c.fieldsRead = 0 ∧ paddedN c.seen.kind.val c.seen.flags.val = true) := hp
  simp only [advByteC, show ¬ Usize.max < c.read + 1 by omega, ↓reduceIte, hs, hp',
    show ¬ Usize.max < c.fieldsRead + 1 by omega]

theorem fields_pad (c : Cfg) (hs : c.state = .Fields) (ho : c.out = none)
    (h0 : c.fieldsRead = 0) (hp : paddedN c.seen.kind.val c.seen.flags.val = true)
    (hr : c.read + 1 ≤ Usize.max) (b : U8) :
    byteC c b = (match padFaultN c.seen.length.val c.want b.val with
      | some e => refusal c.mx e
      | none => settleC c.mx (advanceC { c with fieldsRead := 0 + 1, read := c.read + 1, pad := b.val })) := by
  have := max_big
  simp only [byteC, fullC_open c (by rw [hs]; simp) ho, Bool.false_eq_true, ↓reduceIte]
  simp only [advByteC, show ¬ Usize.max < c.read + 1 by omega, ↓reduceIte, hs, h0, hp, and_self,
    show ¬ Usize.max < 0 + 1 by omega]
  cases padFaultN c.seen.length.val c.want b.val <;> rfl

theorem body_step (c : Cfg) (hs : c.state = .Body) (ho : c.out = none)
    (hk : c.seen.kind.val ≠ 4) (hl : c.left ≠ 0) (hr : c.read + 1 ≤ Usize.max) (b : U8) :
    byteC c b = tailC { c with read := c.read + 1, left := c.left - 1 } := by
  simp only [byteC, fullC_open c (by rw [hs]; simp) ho, Bool.false_eq_true, ↓reduceIte]
  simp only [advByteC, show ¬ Usize.max < c.read + 1 by omega, ↓reduceIte, hs, hk, hl]
  simp [advanceC, hs]

theorem settings_step (c : Cfg) (hs : c.state = .Body) (ho : c.out = none)
    (hk : c.seen.kind.val = 4) (hl : c.left ≠ 0) (hr : c.read + 1 ≤ Usize.max)
    (h5 : c.settingRead < 5) (b : U8) :
    byteC c b = tailC { c with setting := (c.setting * 256 + b.val) % 2 ^ 64, settingRead := c.settingRead + 1, read := c.read + 1, left := c.left - 1 } := by
  simp only [byteC, fullC_open c (by rw [hs]; simp) ho, Bool.false_eq_true, ↓reduceIte]
  have hm : min 255 (c.settingRead + 1) = c.settingRead + 1 := by omega
  simp only [advByteC, show ¬ Usize.max < c.read + 1 by omega, ↓reduceIte, hs, hk, hl, hm,
    show c.settingRead + 1 ≠ 6 by omega]
  simp [advanceC, hs]

theorem settings_last (c : Cfg) (hs : c.state = .Body) (ho : c.out = none)
    (hk : c.seen.kind.val = 4) (hl : c.left ≠ 0) (hr : c.read + 1 ≤ Usize.max)
    (h5 : c.settingRead = 5) (b : U8) :
    byteC c b = (match faultOf ((c.setting * 256 + b.val) % 2 ^ 64 / 2 ^ 32 % 2 ^ 16)
        ((c.setting * 256 + b.val) % 2 ^ 64 % 2 ^ 32) with
      | some e => refusal c.mx e
      | none => tailC { c with setting := 0, settingRead := 0, read := c.read + 1, left := c.left - 1 }) := by
  simp only [byteC, fullC_open c (by rw [hs]; simp) ho, Bool.false_eq_true, ↓reduceIte]
  simp only [advByteC, show ¬ Usize.max < c.read + 1 by omega, ↓reduceIte, hs, hk, h5]
  cases faultOf ((c.setting * 256 + b.val) % 2 ^ 64 / 2 ^ 32 % 2 ^ 16)
      ((c.setting * 256 + b.val) % 2 ^ 64 % 2 ^ 32) with
  | some e => rfl
  | none => simp [advanceC, hs, hl]

theorem pad_step (c : Cfg) (hs : c.state = .Padding) (ho : c.out = none)
    (hp : c.pad ≠ 0) (hr : c.read + 1 ≤ Usize.max) (b : U8) :
    byteC c b = if b.val ≠ 0 then refusal c.mx .PaddingOctets
      else tailC { c with read := c.read + 1, pad := c.pad - 1 } := by
  simp only [byteC, fullC_open c (by rw [hs]; simp) ho, Bool.false_eq_true, ↓reduceIte]
  simp only [advByteC, show ¬ Usize.max < c.read + 1 by omega, ↓reduceIte, hs, hp]
  by_cases hb : b.val = 0
  · simp [hb, advanceC, hs]
  · simp [hb]

end ProtoHttp2
