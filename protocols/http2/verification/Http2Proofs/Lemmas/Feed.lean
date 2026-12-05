import Http2Proofs.Lemmas.Phases
import CodecMeaning.Checksum

/-! # The reader over runs of octets

`feedC`, what the translated reader does with octets one at a time (by
`byte_eq`), over each phase of a frame: the header, the fixed fields, the
content (SETTINGS entries by six), and the padding. -/

open Aeneas Aeneas.Std Result fictionet_proto_http2

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false

namespace ProtoHttp2

theorem ite_t {α : Type} {p : Prop} [Decidable p] (a b : α) (h : p) :
    (if p then a else b) = a := by simp [h]
theorem ite_f {α : Type} {p : Prop} [Decidable p] (a b : α) (h : ¬ p) :
    (if p then a else b) = b := by simp [h]

/-- Octets one at a time, until the reader is full. -/
def feedC (c : Cfg) (l : List U8) : Cfg × List U8 := CodecInputProofs.feed fullC byteC c l

theorem feedC_nil (c : Cfg) : feedC c [] = (c, []) := rfl

theorem feedC_open (c : Cfg) (b : U8) (l : List U8) (h : fullC c = false) :
    feedC c (b :: l) = feedC (byteC c b) l := by
  simp [feedC, CodecInputProofs.feed, h]

theorem feedC_full (c : Cfg) (l : List U8) (h : fullC c = true) : feedC c l = (c, l) :=
  CodecInputProofs.feed_full _ _ c l h

theorem feedC_append (c c1 : Cfg) (a b : List U8) (h : feedC c a = (c1, [])) :
    feedC c (a ++ b) = feedC c1 b :=
  CodecInputProofs.feed_append _ _ c c1 a b h

/-! ## The header -/

theorem feed_hdr_from (mx : U32) (pre suf : List U8) (h : pre.length + suf.length ≤ 8) :
    feedC (hdrCfg mx pre) suf = (hdrCfg mx (pre ++ suf), []) := by
  induction suf generalizing pre with
  | nil => simp [feedC_nil]
  | cons b suf ih =>
    simp only [List.length_cons] at h
    rw [feedC_open _ _ _ (fullC_hdr mx pre), hdr_step mx pre (by omega) b,
      ih (pre ++ [b]) (by simp; omega)]
    simp

theorem feed_hdr (mx : U32) (pre : List U8) (h : pre.length ≤ 8) :
    feedC (c0 mx) pre = (hdrCfg mx pre, []) := by
  rw [← hdrCfg_nil, feed_hdr_from mx [] pre (by simpa using h)]
  rfl

theorem feed_hdr9 (mx : U32) (pre : List U8) (hpre : pre.length = 8) (b : U8) (rest : List U8) :
    feedC (c0 mx) (pre ++ b :: rest) = feedC (byteC (hdrCfg mx pre) b) rest := by
  rw [feedC_append (c0 mx) (hdrCfg mx pre) pre (b :: rest) (feed_hdr mx pre (by omega)),
    feedC_open _ _ _ (fullC_hdr mx pre)]

/-! ## The content of a frame that is not SETTINGS -/

theorem tailC_body_open (c : Cfg) (hs : c.state = .Body) (hl : c.left ≠ 0) : tailC c = c := by
  simp [tailC, hs, hl]

theorem feed_body (c : Cfg) (hs : c.state = .Body) (ho : c.out = none) (hk : c.seen.kind.val ≠ 4)
    (xs : List U8) (hl : xs.length ≤ c.left) (hl0 : c.left ≠ 0)
    (hr : c.read + xs.length ≤ Usize.max) :
    feedC c xs = (if xs.length = c.left then
        tailC { c with read := c.read + xs.length, left := 0 }
      else { c with read := c.read + xs.length, left := c.left - xs.length }, []) := by
  induction xs generalizing c with
  | nil => simp [feedC_nil, hl0]
  | cons b xs ih =>
    simp only [List.length_cons] at hl hr ⊢
    rw [feedC_open _ _ _ (fullC_open c (by rw [hs]; simp) ho), body_step c hs ho hk hl0 (by omega) b]
    by_cases h1 : c.left = 1
    · have hx : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hx
      simp [feedC_nil, h1]
    · rw [tailC_body_open _ (by simp [hs]) (by simp; omega)]
      rw [ih { c with read := c.read + 1, left := c.left - 1 } (by simp [hs]) (by simp [ho])
        (by simp [hk]) (by simp; omega) (by simp; omega) (by simp; omega)]
      simp only
      by_cases h2 : xs.length + 1 = c.left
      · rw [ite_t _ _ ( (show xs.length = c.left - 1 by omega)),
          ite_t _ _ ( h2), show c.read + 1 + xs.length = c.read + (xs.length + 1) by omega]
      · rw [ite_f _ _ ( (show ¬ xs.length = c.left - 1 by omega)),
          ite_f _ _ ( h2), show c.read + 1 + xs.length = c.read + (xs.length + 1) by omega,
          show c.left - 1 - xs.length = c.left - (xs.length + 1) by omega]

/-! ## The padding -/

theorem tailC_pad_open (c : Cfg) (hs : c.state = .Padding) (hp : c.pad ≠ 0) : tailC c = c := by
  simp [tailC, hs, hp]

theorem feed_pad_zero (c : Cfg) (hs : c.state = .Padding) (ho : c.out = none)
    (xs : List U8) (hz : ∀ x ∈ xs, x.val = 0) (hl : xs.length ≤ c.pad) (hp0 : c.pad ≠ 0)
    (hr : c.read + xs.length ≤ Usize.max) :
    feedC c xs = (if xs.length = c.pad then
        tailC { c with read := c.read + xs.length, pad := 0 }
      else { c with read := c.read + xs.length, pad := c.pad - xs.length }, []) := by
  induction xs generalizing c with
  | nil => simp [feedC_nil, hp0]
  | cons b xs ih =>
    simp only [List.length_cons] at hl hr ⊢
    have hb : b.val = 0 := hz b (by simp)
    rw [feedC_open _ _ _ (fullC_open c (by rw [hs]; simp) ho), pad_step c hs ho hp0 (by omega) b]
    simp only [hb, ne_eq, not_true_eq_false, ↓reduceIte]
    by_cases h1 : c.pad = 1
    · have hx : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hx
      simp [feedC_nil, h1]
    · rw [tailC_pad_open _ (by simp [hs]) (by simp; omega)]
      rw [ih { c with read := c.read + 1, pad := c.pad - 1 } (by simp [hs]) (by simp [ho])
        (fun x hx => hz x (by simp [hx])) (by simp; omega) (by simp; omega) (by simp; omega)]
      simp only
      by_cases h2 : xs.length + 1 = c.pad
      · rw [ite_t _ _ ( (show xs.length = c.pad - 1 by omega)),
          ite_t _ _ ( h2), show c.read + 1 + xs.length = c.read + (xs.length + 1) by omega]
      · rw [ite_f _ _ ( (show ¬ xs.length = c.pad - 1 by omega)),
          ite_f _ _ ( h2), show c.read + 1 + xs.length = c.read + (xs.length + 1) by omega,
          show c.pad - 1 - xs.length = c.pad - (xs.length + 1) by omega]

theorem fullC_refusal (mx : U32) (e : http2.Error) : fullC (refusal mx e) = true := rfl

theorem feed_pad_bad (c : Cfg) (hs : c.state = .Padding) (ho : c.out = none)
    (zs : List U8) (b : U8) (rest : List U8) (hz : ∀ x ∈ zs, x.val = 0) (hb : b.val ≠ 0)
    (hl : zs.length + 1 ≤ c.pad) (hr : c.read + zs.length + 1 ≤ Usize.max) :
    feedC c (zs ++ b :: rest) = (refusal c.mx .PaddingOctets, rest) := by
  have hzs := feed_pad_zero c hs ho zs hz (by omega) (by omega) (by omega)
  rw [ite_f _ _ ( (show ¬ zs.length = c.pad by omega))] at hzs
  rw [feedC_append _ _ _ _ hzs]
  rw [feedC_open _ _ _ (fullC_open _ (by simp [hs]) (by simp [ho]))]
  rw [pad_step _ (by simp [hs]) (by simp [ho]) (by simp; omega) (by simp; omega) b]
  simp only [hb, ne_eq, not_false_eq_true, ↓reduceIte]
  exact feedC_full _ _ (fullC_refusal _ _)

/-! ## The fixed fields -/

theorem fields_mod (a b k r : Nat) (_hb : b < 256) :
    ((a * 256 + b) % 2 ^ 64 * 256 ^ k + r) % 2 ^ 64 = (a * 256 ^ (k + 1) + (b * 256 ^ k + r)) % 2 ^ 64 := by
  rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
  congr 1
  ring

theorem feed_fields (c : Cfg) (hs : c.state = .Fields) (ho : c.out = none)
    (hnp : ¬ (c.fieldsRead = 0 ∧ paddedN c.seen.kind.val c.seen.flags.val = true))
    (xs : List U8) (hx : xs ≠ []) (hl : c.fieldsRead + xs.length = c.want)
    (hr : c.read + xs.length ≤ Usize.max) (hf : c.want ≤ Usize.max) :
    feedC c xs = (settleC c.mx (advanceC { c with fields := (c.fields * 256 ^ xs.length + Wire.beNat xs) % 2 ^ 64, fieldsRead := c.want, read := c.read + xs.length }), []) := by
  induction xs generalizing c with
  | nil => exact absurd rfl hx
  | cons b xs ih =>
    simp only [List.length_cons] at hl hr ⊢
    rw [feedC_open _ _ _ (fullC_open c (by rw [hs]; simp) ho)]
    by_cases hxs : xs = []
    · subst hxs
      rw [fields_shift_last c hs ho hnp (by simpa using hr) (by simp at hl; omega) b, feedC_nil]
      simp at hl
      rw [hl]
      simp [Wire.beNat]
    · have hxl : 0 < xs.length := List.length_pos_of_ne_nil hxs
      rw [fields_shift c hs ho hnp (by omega) (by omega) (by omega) b]
      rw [ih { c with fields := (c.fields * 256 + b.val) % 2 ^ 64, fieldsRead := c.fieldsRead + 1, read := c.read + 1 }
        (by simp [hs]) (by simp [ho]) (by simp) hxs (by simp; omega) (by simp; omega) (by simp; exact hf)]
      simp only
      rw [fields_mod _ _ _ _ (u8_lt b), ← Wire.beNat_cons, show c.read + 1 + xs.length = c.read + (xs.length + 1) by omega]

/-! ## SETTINGS entries -/

theorem lt_shift (a : Nat) (k : Nat) (h : a < 256 ^ k) (b : U8) : a * 256 + b.val < 256 ^ (k + 1) := by
  have := u8_lt b
  rw [pow_succ]; nlinarith

theorem feed_entry (c : Cfg) (hs : c.state = .Body) (ho : c.out = none) (hk : c.seen.kind.val = 4)
    (h0 : c.settingRead = 0) (hz : c.setting = 0) (hl : 6 ≤ c.left)
    (hr : c.read + 6 ≤ Usize.max) (e : List U8) (he : e.length = 6) :
    feedC c e = ((match faultOf (Wire.beNat (e.take 2)) (Wire.beNat (e.drop 2)) with
      | some er => refusal c.mx er
      | none => tailC { c with read := c.read + 6, left := c.left - 6 }), []) := by
  match e, he with
  | [e0, e1, e2, e3, e4, e5], _ =>
    have b0 := u8_lt e0; have b1 := u8_lt e1; have b2 := u8_lt e2
    have b3 := u8_lt e3; have b4 := u8_lt e4; have b5 := u8_lt e5
    have op : ∀ (d : Cfg), d.state = .Body → d.left ≠ 0 → tailC d = d :=
      fun d hd hl => tailC_body_open d hd hl
    rw [feedC_open _ _ _ (fullC_open c (by rw [hs]; simp) ho),
      settings_step c hs ho hk (by omega) (by omega) (by omega) e0,
      op _ (by simp [hs]) (by simp; omega)]
    rw [feedC_open _ _ _ (fullC_open _ (by simp [hs]) (by simp [ho])),
      settings_step _ (by simp [hs]) (by simp [ho]) (by simp [hk]) (by simp; omega) (by simp; omega)
        (by simp; omega) e1,
      op _ (by simp [hs]) (by simp; omega)]
    rw [feedC_open _ _ _ (fullC_open _ (by simp [hs]) (by simp [ho])),
      settings_step _ (by simp [hs]) (by simp [ho]) (by simp [hk]) (by simp; omega) (by simp; omega)
        (by simp; omega) e2,
      op _ (by simp [hs]) (by simp; omega)]
    rw [feedC_open _ _ _ (fullC_open _ (by simp [hs]) (by simp [ho])),
      settings_step _ (by simp [hs]) (by simp [ho]) (by simp [hk]) (by simp; omega) (by simp; omega)
        (by simp; omega) e3,
      op _ (by simp [hs]) (by simp; omega)]
    rw [feedC_open _ _ _ (fullC_open _ (by simp [hs]) (by simp [ho])),
      settings_step _ (by simp [hs]) (by simp [ho]) (by simp [hk]) (by simp; omega) (by simp; omega)
        (by simp; omega) e4,
      op _ (by simp [hs]) (by simp; omega)]
    rw [feedC_open _ _ _ (fullC_open _ (by simp [hs]) (by simp [ho])),
      settings_last _ (by simp [hs]) (by simp [ho]) (by simp [hk]) (by simp; omega) (by simp; omega)
        (by simp; omega) e5, feedC_nil]
    simp only [hz, h0]
    have m1 : ∀ x : Nat, x < 2 ^ 64 → x % 2 ^ 64 = x := fun x hx => Nat.mod_eq_of_lt hx
    have v : ((((((0 * 256 + e0.val) % 2 ^ 64 * 256 + e1.val) % 2 ^ 64 * 256 + e2.val) % 2 ^ 64 * 256 +
        e3.val) % 2 ^ 64 * 256 + e4.val) % 2 ^ 64 * 256 + e5.val) % 2 ^ 64 =
        (e0.val * 256 + e1.val) * 2 ^ 32 + (((e2.val * 256 + e3.val) * 256 + e4.val) * 256 + e5.val) := by
      simp only [zero_mul, zero_add]
      rw [m1 e0.val (by omega), m1 (e0.val * 256 + e1.val) (by omega)]
      rw [m1 ((e0.val * 256 + e1.val) * 256 + e2.val) (by omega)]
      rw [m1 (((e0.val * 256 + e1.val) * 256 + e2.val) * 256 + e3.val) (by omega)]
      rw [m1 ((((e0.val * 256 + e1.val) * 256 + e2.val) * 256 + e3.val) * 256 + e4.val) (by omega)]
      rw [m1 _ (by omega)]
      ring
    rw [v]
    have hid : ((e0.val * 256 + e1.val) * 2 ^ 32 + (((e2.val * 256 + e3.val) * 256 + e4.val) * 256 +
        e5.val)) / 2 ^ 32 % 2 ^ 16 = e0.val * 256 + e1.val := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by decide), Nat.div_eq_of_lt (by omega)]
      simp; omega
    have hval : ((e0.val * 256 + e1.val) * 2 ^ 32 + (((e2.val * 256 + e3.val) * 256 + e4.val) * 256 +
        e5.val)) % 2 ^ 32 = ((e2.val * 256 + e3.val) * 256 + e4.val) * 256 + e5.val := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    rw [hid, hval]
    have hb2 : Wire.beNat [e0, e1] = e0.val * 256 + e1.val := by simp [Wire.beNat]
    have hb4 : Wire.beNat [e2, e3, e4, e5] = ((e2.val * 256 + e3.val) * 256 + e4.val) * 256 + e5.val := by
      simp [Wire.beNat]
    simp only [List.take, List.drop, hb2, hb4]
    cases faultOf (e0.val * 256 + e1.val) (((e2.val * 256 + e3.val) * 256 + e4.val) * 256 + e5.val) with
    | some er => rfl
    | none =>
      simp only
      rfl

/-- The first SETTINGS entry, counted from `i`, whose value `setting_fault`
refuses, with the refusal. -/
def firstFault : List U8 → Nat → Option (Nat × http2.Error)
  | e0 :: e1 :: e2 :: e3 :: e4 :: e5 :: rest, i =>
    match faultOf (Wire.beNat [e0, e1]) (Wire.beNat [e2, e3, e4, e5]) with
    | some e => some (i, e)
    | none => firstFault rest (i + 1)
  | _, _ => none

theorem firstFault_ge : ∀ (xs : List U8) (i j : Nat) (e : http2.Error),
    firstFault xs i = some (j, e) → i ≤ j
  | e0 :: e1 :: e2 :: e3 :: e4 :: e5 :: rest, i, j, e, h => by
    simp only [firstFault] at h
    split at h
    · simp at h; omega
    · have := firstFault_ge rest (i + 1) j e h; omega
  | [], _, _, _, h | [_], _, _, _, h | [_, _], _, _, _, h | [_, _, _], _, _, _, h
  | [_, _, _, _], _, _, _, h | [_, _, _, _, _], _, _, _, h => by simp [firstFault] at h

theorem feed_settings (c : Cfg) (hs : c.state = .Body) (ho : c.out = none) (hk : c.seen.kind.val = 4)
    (h0 : c.settingRead = 0) (hz : c.setting = 0) (hp : c.pad = 0) :
    ∀ (m : Nat) (xs : List U8) (i : Nat), xs.length = 6 * (m + 1) → c.left = 6 * (m + 1) →
      c.read + xs.length ≤ Usize.max →
      feedC c xs = (match firstFault xs i with
        | some (j, e) => (refusal c.mx e, xs.drop (6 * (j - i + 1)))
        | none => (tailC { c with read := c.read + xs.length, left := 0 }, [])) := by
  intro m
  induction m generalizing c with
  | zero =>
    intro xs i hl hleft hr
    match xs, hl with
    | [e0, e1, e2, e3, e4, e5], _ =>
      have he := feed_entry c hs ho hk h0 hz (by omega) (by simpa using hr) [e0, e1, e2, e3, e4, e5] rfl
      rw [he]
      simp only [firstFault, List.take, List.drop]
      cases faultOf (Wire.beNat [e0, e1]) (Wire.beNat [e2, e3, e4, e5]) with
      | some er => simp
      | none => simp [hleft]
  | succ m ih =>
    intro xs i hl hleft hr
    match xs, hl with
    | e0 :: e1 :: e2 :: e3 :: e4 :: e5 :: rest, hl =>
      have hrl : rest.length = 6 * (m + 1) := by simp at hl; omega
      have he := feed_entry c hs ho hk h0 hz (by omega) (by simp at hr; omega) [e0, e1, e2, e3, e4, e5] rfl
      simp only [firstFault]
      rw [show e0 :: e1 :: e2 :: e3 :: e4 :: e5 :: rest = [e0, e1, e2, e3, e4, e5] ++ rest from rfl]
      cases hf : faultOf (Wire.beNat [e0, e1]) (Wire.beNat [e2, e3, e4, e5]) with
      | some er =>
        simp only [hf, List.take, List.drop] at he
        rw [feedC_append _ _ _ _ he, feedC_full _ _ (fullC_refusal _ er)]
        simp
      | none =>
        simp only [hf, List.take, List.drop] at he
        rw [tailC_body_open _ (by simp [hs]) (by simp; omega)] at he
        rw [feedC_append _ _ _ _ he]
        have := ih { c with read := c.read + 6, left := c.left - 6 } (by simp [hs]) (by simp [ho])
          (by simp [hk]) (by simp [h0]) (by simp [hz]) (by simp [hp]) rest (i + 1) hrl
          (by simp; omega) (by simp at hr ⊢; omega)
        rw [this]
        cases hr2 : firstFault rest (i + 1) with
        | some p =>
          obtain ⟨j, e⟩ := p
          simp only
          have hj : i + 1 ≤ j := firstFault_ge rest (i + 1) j e hr2
          rw [show 6 * (j - i + 1) = 6 * (j - (i + 1) + 1) + 1 + 1 + 1 + 1 + 1 + 1 by omega]
          simp
        | none =>
          simp only [List.length_append, List.length_cons, List.length_nil]
          congr 3
          omega

end ProtoHttp2
